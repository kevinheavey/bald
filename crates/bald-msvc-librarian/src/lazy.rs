//! Keep LINK in charge of archive search order. During discovery each
//! indexed member advertises its real symbols and asks for a unique
//! unresolved symbol. Replace requested slots and repeat for dependencies.
//! The actual link must never see a discovery object.
use super::{Work, probe};
use anyhow::{Context, Result};
use bald_coff_archive::{Archive, Member};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub fn machine(data: &[u8]) -> Option<u16> {
    bald_coff_archive::is_msvc_gl(data).then(|| u16::from_le_bytes([data[6], data[7]]))
}

struct Input {
    slot: usize,
    staged: PathBuf,
    index: Vec<(Vec<u8>, usize)>,
    names: Vec<(usize, String)>,
    paths: Vec<PathBuf>,
    members: Vec<Vec<u8>>,
    loaded: Vec<bool>,
}

impl Input {
    fn image(&self) -> Result<Vec<u8>> {
        bald_pe_implib_archive::write_named(b"thin.obj", &self.members, &self.names, &self.index)
    }
}

// Absolute symbols satisfy references during the search only. The one
// .drectve section makes LINK report the member even for an /include.
fn stub(machine: u16, marker: &str, symbols: &[&[u8]]) -> Result<Vec<u8>> {
    let directive = format!(" /include:{marker} ");
    let mut bytes = vec![0; 60];
    bytes[..2].copy_from_slice(&machine.to_le_bytes());
    bytes[2] = 1;
    bytes[8..12].copy_from_slice(&u32::try_from(60 + directive.len())?.to_le_bytes());
    bytes[12..16].copy_from_slice(&u32::try_from(symbols.len())?.to_le_bytes());
    bytes[20..28].copy_from_slice(b".drectve");
    bytes[36..40].copy_from_slice(&u32::try_from(directive.len())?.to_le_bytes());
    bytes[40] = 60;
    bytes[56..60].copy_from_slice(&0x00100a00u32.to_le_bytes());
    bytes.extend_from_slice(directive.as_bytes());
    let mut strings = vec![0; 4];
    for &name in symbols {
        let mut symbol = [0; 18];
        if name.len() <= 8 {
            symbol[..name.len()].copy_from_slice(name);
        } else {
            symbol[4..8].copy_from_slice(&u32::try_from(strings.len())?.to_le_bytes());
            strings.extend_from_slice(name);
            strings.push(0);
        }
        symbol[12..14].copy_from_slice(&(-1i16).to_le_bytes());
        symbol[16] = 2;
        bytes.extend_from_slice(&symbol);
    }
    let len = u32::try_from(strings.len())?;
    strings[..4].copy_from_slice(&len.to_le_bytes());
    bytes.extend(strings);
    Ok(bytes)
}

#[derive(Default)]
pub struct Batch {
    inputs: Vec<Input>,
    prefix: String,
}

impl Batch {
    pub fn is_empty(&self) -> bool {
        self.inputs.is_empty()
    }

    pub fn prepare(
        &mut self,
        machine: u16,
        slot: usize,
        path: &Path,
        staged: PathBuf,
        data: &[u8],
    ) -> Result<Option<Vec<u8>>> {
        let archive = Archive::parse_serial(data)?;
        let mut offsets = BTreeMap::new();
        let mut names = Vec::new();
        let mut paths = Vec::new();
        for (offset, member) in archive.members {
            if let Member::Thin(name) = member {
                offsets.insert(offset, paths.len());
                names.push((paths.len(), name.to_string_lossy().into_owned()));
                paths.push(path.parent().unwrap_or(Path::new("")).join(name));
            }
        }
        let mut symbols = vec![Vec::new(); paths.len()];
        let mut index = Vec::new();
        for (name, offset) in archive.index {
            let &i = offsets.get(&offset).context("invalid thin index")?;
            symbols[i].push(name);
            index.push((name.to_vec(), i));
        }
        if symbols.len() < 2 || symbols.iter().any(Vec::is_empty) {
            return Ok(None);
        }
        if self.inputs.is_empty() {
            self.prefix =
                format!("__bald_slot_{}_", std::hash::BuildHasher::hash_one(&std::hash::RandomState::new(), &staged));
        }
        let members = symbols
            .iter()
            .enumerate()
            .map(|(i, names)| stub(machine, &format!("{}{slot}_{i}", self.prefix), names))
            .collect::<Result<_>>()?;
        let input = Input { slot, staged, index, names, paths, members, loaded: vec![false; symbols.len()] };
        let bytes = input.image()?;
        self.inputs.push(input);
        Ok(Some(bytes))
    }

    pub fn resolve(
        &mut self,
        cmd: &mut Command,
        dir: &Path,
        stats: &mut Work,
        mut load: impl FnMut(&Path) -> Result<Vec<u8>>,
        mut save: impl FnMut(usize, Vec<u8>) -> Result<()>,
        discovery: (bool, impl FnMut(&mut Command, &[u8]) -> Result<bool>),
    ) -> Result<()> {
        let (search, mut extend) = discovery;
        if self.is_empty() && !search {
            return Ok(());
        }
        // Bound repeated archive construction on long dependency chains.
        let mut depth = 0;
        loop {
            let log = probe::search(cmd, dir, stats)?;
            let added = extend(cmd, &log)?;
            let mut needed = BTreeSet::new();
            if !self.is_empty() {
                let text = String::from_utf8_lossy(&log);
                for line in text.lines() {
                    let Some((_, tail)) = line.split_once(&self.prefix) else { continue };
                    let Some((slot, member)) = tail.trim().split_once('_') else { continue };
                    if let (Ok(slot), Ok(member)) = (slot.parse::<usize>(), member.parse::<usize>()) {
                        needed.insert((slot, member));
                    }
                }
                if !needed.is_empty() {
                    depth += 1;
                }
            }
            let mut changed = false;
            for input in &mut self.inputs {
                let mut dirty = false;
                for (i, path) in input.paths.iter().enumerate() {
                    let selected = needed.contains(&(input.slot, i));
                    if input.loaded[i] || depth != 4 && !selected {
                        continue;
                    }
                    let bytes = match load(path) {
                        Ok(bytes) => bytes,
                        Err(_) if !selected => continue,
                        Err(error) => return Err(error.context(format!("thin archive member {}", path.display()))),
                    };
                    stats.copies += 1;
                    stats.bytes += bytes.len();
                    input.members[i] = bytes;
                    input.loaded[i] = true;
                    dirty = true;
                }
                if dirty {
                    fs::write(&input.staged, input.image()?)?;
                    changed = true;
                }
            }
            if !added && (!changed || (!search && self.inputs.iter().all(|a| a.loaded.iter().all(|&v| v)))) {
                break;
            }
        }
        for mut input in self.inputs.drain(..) {
            let mut payload = 0;
            for (i, &loaded) in input.loaded.iter().enumerate() {
                if loaded {
                    payload += input.members[i].len();
                } else {
                    stats.skipped += 1;
                    // Preserve duplicate-provider order. A divergence must
                    // fail on extraction, never silently bind to a stub.
                    input.members[i] =
                        format!("Unselected thin archive member {}", input.paths[i].display()).into_bytes();
                }
            }
            stats.largest = stats.largest.max(payload);
            let archive = input.image()?;
            fs::write(input.staged, &archive)?;
            save(input.slot, archive)?;
        }
        Ok(())
    }
}
