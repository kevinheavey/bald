//! Keep LINK in charge of archive search order. During discovery each
//! indexed member advertises its real symbols and asks for a unique
//! unresolved symbol. Replace requested slots and repeat for dependencies.
//! The actual link must never see a discovery object.
use super::{Work, probe};
use anyhow::{Context, Result, ensure};
use bald_coff_archive::{Archive, Member};
use std::collections::BTreeMap;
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
    dirty: bool,
    providers: std::cell::OnceCell<std::collections::HashMap<Vec<u8>, Option<usize>>>,
}

impl Input {
    fn image(&self) -> Result<Vec<u8>> {
        bald_pe_implib_archive::write_named(b"thin.obj", &self.members, &self.names, &self.index)
    }
}

// Follow only ordinary undefined externals within the same archive.
// A staged body still participates in LINK's normal library selection.
// Weak externals, new defaults and other directives need a fresh probe.
fn dependencies<'a>(data: &'a [u8], log: &[u8]) -> Option<Vec<&'a [u8]>> {
    use bald_coff_types::{IMAGE_SYM_CLASS_EXTERNAL, IMAGE_SYM_CLASS_WEAK_EXTERNAL};
    if !bald_coff::is_coff(data) {
        return None;
    }
    let obj = bald_coff::CoffObject::parse("thin member", data).ok()?;
    let mut names = Vec::new();
    for s in obj.symbols.iter() {
        if s.storage_class == IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            return None;
        }
        if s.storage_class == IMAGE_SYM_CLASS_EXTERNAL && s.section_number == 0 {
            if s.value != 0 {
                return None;
            }
            names.push(obj.symbol_name(&s));
        }
    }
    obj.directives()
        .all(|(key, value)| {
            let Some(value) = value else { return false };
            if !key.eq_ignore_ascii_case(b"defaultlib") {
                return false;
            }
            let lib = |n: &[u8]| n.last_chunk::<4>().is_some_and(|x| x.eq_ignore_ascii_case(b".lib"));
            log.split(|&b| b == b'\n').any(|line| {
                let Some(file) = line.trim_ascii().strip_prefix(b"Searching ").and_then(|s| s.strip_suffix(b":"))
                else {
                    return false;
                };
                let name = file.rsplit(|&c| matches!(c, b'/' | b'\\')).next().unwrap_or_default();
                name.eq_ignore_ascii_case(value) || lib(name) && name[..name.len() - 4].eq_ignore_ascii_case(value)
            })
        })
        .then_some(names)
}

impl Input {
    // Build the reverse index only if a selected native object requests
    // another member. Never use a duplicate index key to choose a provider.
    fn expand(
        &mut self,
        root: usize,
        log: &[u8],
        stats: &mut Work,
        load: &mut impl FnMut(&Path) -> Result<Vec<u8>>,
    ) -> Result<bool> {
        let mut pending = vec![root];
        let mut again = false;
        while let Some(i) = pending.pop() {
            if self.loaded[i] {
                continue;
            }
            let path = &self.paths[i];
            // An earlier object could already define this name. Don't turn
            // an unavailable speculative dependency into a hard failure.
            let bytes = if i == root {
                load(path).with_context(|| format!("thin archive member {}", path.display()))?
            } else {
                if !path.is_file() {
                    return Ok(true);
                }
                let Ok(bytes) = load(path) else { return Ok(true) };
                bytes
            };
            stats.copies += 1;
            stats.bytes += bytes.len();
            self.loaded[i] = true;
            self.dirty = true;
            if let Some(names) = dependencies(&bytes, log) {
                for name in names {
                    let index = self.providers.get_or_init(|| {
                        let mut map = std::collections::HashMap::with_capacity(self.index.len());
                        for (key, slot) in &self.index {
                            map.entry(key.clone()).and_modify(|entry| *entry = None).or_insert(Some(*slot));
                        }
                        map
                    });
                    match index.get(name) {
                        Some(Some(next)) if !self.loaded[*next] => pending.push(*next),
                        Some(Some(_)) => {}
                        _ => again = true,
                    }
                }
            } else {
                again = true;
            }
            self.members[i] = bytes;
        }
        Ok(again)
    }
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
            .map(|(i, names)| {
                bald_pe_implib_archive::search_member(machine, &format!("{}{slot}_{i}", self.prefix), names)
            })
            .collect::<Result<_>>()?;
        let input = Input {
            providers: Default::default(),
            dirty: false,
            slot,
            staged,
            index,
            names,
            paths,
            members,
            loaded: vec![false; symbols.len()],
        };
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
        // Only another selected member or a new root can extend the
        // frontier. Never open the rest of an archive to cap the depth.
        loop {
            let log = probe::search(cmd, dir, stats)?;
            let added = extend(cmd, &log)?;
            let mut again = added;
            if !self.is_empty() {
                let text = String::from_utf8_lossy(&log);
                for line in text.lines() {
                    let Some((_, tail)) = line.split_once(&self.prefix) else { continue };
                    let Some((slot, member)) = tail.trim().split_once('_') else { continue };
                    let (Ok(slot), Ok(i)) = (slot.parse::<usize>(), member.parse::<usize>()) else { continue };
                    let input = self.inputs.iter_mut().find(|input| input.slot == slot).context("invalid thin slot")?;
                    ensure!(i < input.paths.len(), "invalid thin member");
                    again |= input.expand(i, &log, stats, &mut load)?;
                }
            }
            if !again || (!added && !search && self.inputs.iter().all(|a| a.loaded.iter().all(|&v| v))) {
                break;
            }
            for input in &mut self.inputs {
                if std::mem::take(&mut input.dirty) {
                    fs::write(&input.staged, input.image()?)?;
                }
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
