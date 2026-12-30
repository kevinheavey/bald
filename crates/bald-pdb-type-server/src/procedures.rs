//! Resolve CodeView procedure IDs when C2 omitted a static code owner.
//! IDs in an LF_TYPESERVER2 module live in the compiler PDB's IPI stream.
//! The same ID in two modules is not proof of ownership, even if those
//! modules happen to share a compiler PDB.
use crate::type_server::{Dependency, Records};
use anyhow::{Context, Result, ensure};
use bald_codeview_types::{FIRST, cstring_end, record_iter, u16_at, u32_at};
use bald_file_ranges::{FileRanges, Ranges};
use bald_pdb_msf::msf;
use rustc_hash::FxHashMap;

#[derive(Default)]
pub struct Procedures<'a> {
    embedded: FxHashMap<(u32, &'a [u8]), Option<usize>>,
    servers: FxHashMap<[u8; 16], Server>,
}

struct Server {
    modules: Vec<usize>,
    age: u32,
    ids: Records,
}

fn load(dependency: &Dependency<'_>, module: usize) -> Result<Server> {
    let file = FileRanges::open(std::path::Path::new(dependency.name))?;
    let reader = msf::Reader::from_ranges(&file)?;
    let stream = |number| -> Result<Vec<u8>> {
        let runs = reader.stream_runs(number).context("missing compiler PDB stream")?;
        let mut data = Vec::new();
        for (offset, len) in runs {
            let bytes = file.range(offset, len).context("truncated compiler PDB stream")?;
            if data.is_empty() {
                data = bytes.into_owned();
            } else {
                data.extend_from_slice(&bytes);
            }
        }
        Ok(data)
    };
    let info = stream(1)?;
    let age = u32_at(&info, 8)?;
    dependency.validate(info.get(12..28).context("truncated compiler PDB GUID")?.try_into()?, age)?;
    let ids = Records::new(stream(4)?)?;
    Ok(Server { modules: vec![module], age, ids })
}

fn function(record: &[u8]) -> Result<Option<&[u8]>> {
    if matches!(u16_at(record, 2)?, 0x1601 | 0x1602) {
        return Ok(Some(&record[12..cstring_end(record, 12)? - 1]));
    }
    Ok(None)
}

impl<'a> Procedures<'a> {
    pub fn add(&mut self, index: usize, types: &'a [u8], strict: bool) -> Result<()> {
        ensure!(u32_at(types, 0)? == 4, "expected C13 types in MSVC LTCG object");
        if strict && let Some(dependency) = Dependency::parse(types)? {
            if let Some(server) = self.servers.get_mut(&dependency.guid) {
                dependency.validate(dependency.guid, server.age)?;
                server.modules.push(index);
            } else {
                self.servers.insert(dependency.guid, load(&dependency, index)?);
            }
            return Ok(());
        }
        let mut id = FIRST;
        for (slot, record) in record_iter(&types[4..]).enumerate() {
            let record = record?;
            let leaf = u16_at(record, 2)?;
            ensure!(!strict || !matches!(leaf, 0x1509 | 0x1515 | 0x1501 | 0x0016), "external CodeView types");
            if let Some(name) = function(record)? {
                self.embedded.entry((id, name)).and_modify(|v| *v = None).or_insert(Some(index));
            }
            // Legacy helpers may have an imported prefix.
            let step = if slot == 0 && leaf == 0x1509 { u32_at(record, 8)? } else { 1 };
            id = id.checked_add(step).context("too many LTCG CodeView types")?;
        }
        Ok(())
    }
    pub fn owner(&self, id: u32, name: &[u8]) -> Result<usize> {
        self.owner_in(id, name, None)
    }
    pub fn owner_in(&self, id: u32, name: &[u8], bracket: Option<usize>) -> Result<usize> {
        let mut owner = self.embedded.get(&(id, name)).copied();
        let slot = id.checked_sub(FIRST).context("invalid procedure ID")? as usize;
        for server in self.servers.values() {
            if slot < server.ids.len() && function(server.ids.get(slot))? == Some(name) {
                ensure!(owner.is_none(), "multiple LTCG procedure owners");
                owner = Some(match &server.modules[..] {
                    [only] => Some(*only),
                    shared => bracket.filter(|unit| shared.contains(unit)),
                });
            }
        }
        owner.flatten().context("ambiguous LTCG procedure without IPDB")
    }
}

/// Direct C2 module assignments for executable sections, in COFF order.
/// Use a run only when the known owners are in compiland order throughout.
/// Neither the inferred owners nor data sections can extend a run.
#[derive(Default)]
pub struct CodeRuns(Vec<(usize, usize)>);

impl CodeRuns {
    pub fn new(map: &[u8], units: usize, executable: impl Fn(usize) -> bool) -> Self {
        if units == 0 || map.len() < 4 || !map.len().is_multiple_of(4) {
            return Self::default();
        }
        // In an ordered stream nothing can precede module 1 or follow
        // the final module. These bounds help only when the nearest
        // actual assignment is already the first or last module.
        let mut anchors = vec![(0, 0)];
        let mut last = 0;
        for (index, bytes) in map.as_chunks::<4>().0.iter().skip(1).enumerate() {
            let module = u32::from_le_bytes(*bytes) as usize;
            if module == 0 || !executable(index) {
                continue;
            }
            if module < last || module > units {
                return Self::default();
            }
            anchors.push((index + 1, module - 1));
            last = module;
        }
        if last == 0 {
            return Self::default();
        }
        anchors.push((map.len() / 4, units - 1));
        Self(anchors)
    }

    /// One-based COFF section to zero-based input module.
    pub fn between(&self, target: usize) -> Option<usize> {
        let i = self.0.partition_point(|&(section, _)| section < target);
        let &(_, before) = self.0.get(i.checked_sub(1)?)?;
        let &(section, after) = self.0.get(i)?;
        (section > target && before == after).then_some(before)
    }
}
