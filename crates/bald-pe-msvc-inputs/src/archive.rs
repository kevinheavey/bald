//! Partition staged libraries for Bald's final native archive walk.
use crate::manifest::gl;
use anyhow::{Context, Result, ensure};
use bald_coff_archive::{Archive, Member, is_archive};
use rayon::iter::ParallelIterator;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::BTreeMap;

/// Keep only the native members of mixed archives in the final link.
/// Retaining the original index would let an early reference pull /GL
/// bytes before the generated definitions enter Bald's symbol table.
pub enum Kind {
    Native,
    Mixed(Vec<u8>),
    Omit,
}

pub fn classify(data: &[u8], machine: &mut Option<u16>) -> Result<Kind> {
    if !is_archive(data) {
        return Ok(if gl(data, machine)? { Kind::Omit } else { Kind::Native });
    }
    Ok(partition(data, machine, &mut FxHashSet::default())?.0)
}

#[derive(Default)]
pub struct Selection {
    pub conversions: Vec<(usize, std::ops::Range<usize>)>,
    pub converted: Vec<(usize, Vec<u8>)>,
    pub members: Vec<(usize, Vec<u8>)>,
    pub objects: Vec<usize>,
    pub thin: Vec<(usize, FxHashSet<usize>)>,
    pub required: Vec<Vec<u8>>,
    pub import_roots: Vec<String>,
    pub optional: Vec<Vec<u8>>,
}

impl Selection {
    /// Preserve standalone input positions and archive member names. Only
    /// chosen IR goes through the per-file compiler. An unused member can
    /// be incompatible with the selected toolset.
    pub fn convert(
        &mut self,
        par: &bald_par::Par,
        inputs: &[&[u8]],
        lower: impl Fn(&[(usize, &[u8])]) -> Result<Vec<Vec<u8>>> + Sync,
    ) -> Result<()> {
        // C2 starts its own compiler threads. Use the link pool, but cap
        // the number of live compiler processes on high-core-count hosts.
        // Collect in input order so completion order never decides a COMDAT.
        let requests = std::mem::take(&mut self.conversions);
        let batch = requests.len().div_ceil(4).max(1);
        let results: Vec<_> = par
            .chunks(&requests, batch)
            .map(|group| {
                let mut converted = Vec::with_capacity(group.len());
                for chunk in group.chunks(bald_c2_inputs::CONVERSION_BATCH) {
                    let modules = chunk
                        .iter()
                        .map(|(slot, range)| {
                            let input = inputs.get(*slot).context("invalid /GL object number")?;
                            ensure!(range.start != 0 || range.end == input.len(), "incomplete /GL object");
                            let bytes = input.get(range.clone()).context("missing /GL conversion input")?;
                            Ok((*slot, bytes))
                        })
                        .collect::<Result<Vec<_>>>()?;
                    let objects = lower(&modules)?;
                    ensure!(chunk.len() == objects.len(), "missing /GL conversion result");
                    converted.extend(
                        chunk.iter().zip(objects).map(|((slot, range), object)| (*slot, range.clone(), object)),
                    );
                }
                Ok::<_, anyhow::Error>(converted)
            })
            .collect();
        let mut archives = BTreeMap::<usize, FxHashMap<usize, (usize, Vec<u8>)>>::new();
        for result in results {
            for (slot, range, object) in result? {
                if range.start == 0 {
                    self.converted.push((slot, object));
                } else {
                    let old = archives.entry(slot).or_default().insert(range.start, (range.len(), object));
                    ensure!(old.is_none(), "duplicate /GL conversion");
                }
            }
        }
        for (slot, mut offsets) in archives {
            let data = inputs[slot];
            let archive = Archive::parse_serial(data)?;
            let mut converted = Vec::with_capacity(offsets.len());
            for ((header, member), name) in archive.members.into_iter().zip(archive.names) {
                if let Member::Coff(bytes) = member
                    && let Some((len, object)) = offsets.remove(&(bytes.as_ptr() as usize - data.as_ptr() as usize))
                {
                    ensure!(bytes.len() == len && gl(bytes, &mut None)?, "invalid /GL member");
                    converted.push((header, name, object));
                }
            }
            ensure!(offsets.is_empty(), "missing selected /GL member");
            let members = converted.iter().map(|(i, n, b)| (*i, n.clone(), b.as_slice())).collect();
            self.members.push((slot, rebuild(members, &archive.index)?));
        }
        Ok(())
    }
}

/// The helper reports (input number, payload offset) pairs, never file paths.
/// Split out just these native members as whole archives. Check offsets
/// against the original archive before remapping either symbol index.
pub fn promote(mut records: &[u8], inputs: &[&[u8]], kinds: &mut [Kind]) -> Result<Selection> {
    ensure!(inputs.len() == kinds.len(), "inconsistent C2 input count");
    let mut files = BTreeMap::<usize, FxHashSet<usize>>::new();
    let mut out = Selection::default();
    while !records.is_empty() {
        let row = records.split_off(..8).context("truncated C2 archive selection")?;
        let i = u32::from_le_bytes(row[..4].try_into()?) as usize;
        let offset = u32::from_le_bytes(row[4..].try_into()?) as usize;
        // Per-file code generation requests are ranges in the original
        // snapshot, including direct inputs and selected archive members.
        if i == (u32::MAX - 3) as usize {
            let range = records.split_off(..8).context("truncated /GL conversion range")?;
            let start = u32::from_le_bytes(range[..4].try_into()?) as usize;
            let size = u32::from_le_bytes(range[4..].try_into()?) as usize;
            let end = start.checked_add(size).context("invalid /GL range")?;
            let bytes = inputs.get(offset).and_then(|b| b.get(start..end)).context("invalid /GL conversion range")?;
            ensure!(gl(bytes, &mut None)?, "expected /GL conversion input");
            out.conversions.push((offset, start..end));
            continue;
        }
        // Reserved input numbers carry names. An anti-dependency can
        // require an IAT slot. An optional root must stay optional after
        // the C2-generated object replaces its original archive member.
        if i >= (u32::MAX - 2) as usize {
            let name = records.split_off(..offset).context("truncated C2 required name")?;
            ensure!(!name.is_empty() && !name.contains(&0), "invalid C2 required name");
            if i == (u32::MAX - 2) as usize {
                out.optional.push(name.to_vec());
                continue;
            }
            if i == (u32::MAX - 1) as usize {
                let name = std::str::from_utf8(name).context("non-UTF8 C2 import name")?;
                ensure!(!name.contains(['"', '\r', '\n']), "invalid C2 import name");
                out.import_roots.push(format!("/include:__imp_{name}"));
            }
            out.required.push(name.to_vec());
            continue;
        }
        if offset == 0 {
            ensure!(inputs.get(i).is_some_and(|data| bald_coff::is_coff(data)), "invalid C2 object selection");
            out.objects.push(i);
            continue;
        }
        ensure!(files.entry(i).or_default().insert(offset), "duplicate C2 archive selection");
    }
    for (i, mut offsets) in files {
        let data = inputs.get(i).context("invalid C2 input number")?;
        if crate::thin::is_thin(data) {
            out.thin.push((i, offsets));
            continue;
        }
        let (rest, forced) = partition(data, &mut None, &mut offsets)?;
        ensure!(offsets.is_empty(), "C2 selected a missing or non-native member");
        kinds[i] = rest;
        out.members.push((i, forced.context("empty C2 archive selection")?));
    }
    Ok(out)
}

type Stored<'a> = (u64, std::borrow::Cow<'a, str>, &'a [u8]);

fn partition(
    data: &[u8],
    machine: &mut Option<u16>,
    offsets: &mut FxHashSet<usize>,
) -> Result<(Kind, Option<Vec<u8>>)> {
    let archive = Archive::parse_serial(data)?;
    let mut changed = false;
    let mut keep = Vec::new();
    let mut forced = Vec::new();
    for ((offset, member), name) in archive.members.into_iter().zip(archive.names) {
        match member {
            Member::Coff(bytes) if gl(bytes, machine)? => changed = true,
            Member::Coff(bytes) | Member::Import(bytes) => {
                if offsets.remove(&(bytes.as_ptr() as usize - data.as_ptr() as usize)) {
                    changed = true;
                    forced.push((offset, name, bytes));
                } else {
                    keep.push((offset, name, bytes));
                }
            }
            Member::Meta | Member::Thin(_) => {}
        }
    }
    let rest = if !changed {
        Kind::Native
    } else if keep.is_empty() {
        Kind::Omit
    } else {
        Kind::Mixed(rebuild(keep, &archive.index)?)
    };
    let selected = (!forced.is_empty()).then(|| rebuild(forced, &archive.index)).transpose()?;
    Ok((rest, selected))
}

pub(super) fn rebuild(keep: Vec<Stored<'_>>, definitions: &[(&[u8], u64)]) -> Result<Vec<u8>> {
    let mut slots = rustc_hash::FxHashMap::default();
    let mut names = Vec::new();
    let mut members = Vec::new();
    for (slot, (offset, name, data)) in keep.into_iter().enumerate() {
        slots.insert(offset, slot);
        if !name.is_empty() {
            names.push((slot, name.into_owned()));
        }
        members.push(data.to_vec());
    }
    let index = definitions
        .iter()
        .copied()
        .filter_map(|(name, offset)| Some((name.to_vec(), *slots.get(&offset)?)))
        .collect::<Vec<_>>();
    bald_pe_implib_archive::write_named(b"native.obj", &members, &names, &index)
}

#[cfg(test)]
mod tests {
    use super::{Archive, Kind, Member, promote};

    #[test]
    fn required_names_are_length_checked() {
        let mut record = [u8::MAX; 8].to_vec();
        record[4..].copy_from_slice(&4u32.to_le_bytes());
        record.extend_from_slice(b"hook");
        let selection = promote(&record, &[], &mut []).unwrap();
        assert_eq!(selection.required, [b"hook"]);
        assert!(selection.members.is_empty());
        record.pop();
        assert!(promote(&record, &[], &mut []).is_err());
        record.push(0);
        assert!(promote(&record, &[], &mut []).is_err());
    }

    #[test]
    fn optional_code_generation_roots_do_not_create_hard_references() {
        let mut record = (u32::MAX - 2).to_le_bytes().to_vec();
        record.extend_from_slice(&4u32.to_le_bytes());
        record.extend_from_slice(b"sym\xff");
        let selection = promote(&record, &[], &mut []).unwrap();
        assert_eq!(selection.optional, [b"sym\xff"]);
        assert!(selection.import_roots.is_empty() && selection.required.is_empty());
    }

    #[test]
    fn default_thunks_request_the_address_slot_and_check_the_function() {
        let mut record = (u32::MAX - 1).to_le_bytes().to_vec();
        record.extend_from_slice(&4u32.to_le_bytes());
        record.extend_from_slice(b"hook");
        let selection = promote(&record, &[], &mut []).unwrap();
        assert_eq!(selection.required, [b"hook"]);
        assert_eq!(selection.import_roots, ["/include:__imp_hook"]);
        record[8] = b'"';
        assert!(promote(&record, &[], &mut []).is_err());
    }

    #[test]
    fn only_the_selected_native_payload_becomes_eager() {
        let index = [(b"first".to_vec(), 0), (b"other".to_vec(), 1)];
        let input = bald_pe_implib_archive::write(b"x.obj", &[vec![1; 20], vec![2; 20]], &index).unwrap();
        let archive = Archive::parse_serial(&input).unwrap();
        let offset = archive
            .members
            .iter()
            .find_map(|(_, member)| match member {
                Member::Coff(bytes) if bytes[0] == 1 => Some(bytes.as_ptr() as usize - input.as_ptr() as usize),
                Member::Coff(_) | Member::Thin(_) | Member::Import(_) | Member::Meta => None,
            })
            .unwrap();
        let mut record = [0u8; 8];
        record[4..].copy_from_slice(&u32::try_from(offset).unwrap().to_le_bytes());
        let mut kinds = [Kind::Native];
        let files = promote(&record, &[&input], &mut kinds).unwrap();
        let Kind::Mixed(rest) = &kinds[0] else { panic!("missing lazy archive") };
        let lazy = Archive::parse_serial(rest).unwrap();
        let eager = Archive::parse_serial(&files.members[0].1).unwrap();
        assert_eq!((lazy.index.len(), eager.index.len()), (1, 1));
        assert_eq!(lazy.index[0].0, b"other");
        assert_eq!(eager.index[0].0, b"first");
        assert!(promote(&record[..7], &[&input], &mut kinds).is_err());
        assert!(promote(&record.repeat(2), &[&input], &mut kinds).is_err());
        record[4] ^= 1;
        assert!(promote(&record, &[&input], &mut kinds).is_err());
    }
}
