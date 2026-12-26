//! The private IOBJ is input to C2's incremental copier. C2 rebases
//! S_CALLERS and S_CALLEES but overlooks S_INLINEES. Consequently a copied
//! inlinee can point to the wrong function, or a discarded import table.
//! All three records have the same counted type-index layout. Ask C2 to
//! rebase inlinees as callers, then restore their kind before publication.
//! Never change the size, payload or relocation offsets of a debug stream.
use super::{SYMBOLS, scopes};
use anyhow::{Context, Result, ensure};
use bald_codeview_types::{cstring_end, record_iter, u16_at, u32_at};
use bald_coff::CoffObject;
use rustc_hash::FxHashSet;

/// C2 sometimes leaves the IPDB untouched after copying all functions.
/// It can compact CodeView and reorder symbols and their relocations even
/// if every instruction and data byte is identical. Never attach the old
/// IPDB to a reordered symbol table.
#[derive(Debug, PartialEq, Eq)]
pub enum Reuse {
    KeepPair,
    UpdateObject,
    Invalidate,
}

type Identity<'a> = (&'a [u8], u32, i32, u16, u8, u8);
pub(super) fn symbol<'a>(object: &'a CoffObject<'_>, slot: usize) -> Option<Identity<'a>> {
    let s = object.symbols.get(slot)?;
    Some((object.symbol_name(&s), s.value, s.section_number, s.sym_type, s.storage_class, s.aux_count))
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Auxiliary<'a> {
    None,
    Section(&'a [u8]),
    Weak(Identity<'a>, u32),
}

fn binding<'a>(obj: &'a CoffObject<'_>, i: usize) -> Option<(Identity<'a>, Auxiliary<'a>)> {
    use bald_coff_types::{IMAGE_SYM_CLASS_STATIC, IMAGE_SYM_CLASS_WEAK_EXTERNAL, SymbolId};
    let id = symbol(obj, i)?;
    let record = match (obj.symbols.at(i).aux_count, obj.symbols.at(i).storage_class) {
        (0, _) => Auxiliary::None,
        // Sizes and relocation counts are checked on the section itself.
        (1, IMAGE_SYM_CLASS_STATIC) => Auxiliary::Section(obj.first_aux_record(i)?.get(12..)?),
        (1, IMAGE_SYM_CLASS_WEAK_EXTERNAL) => {
            let (target, search) = obj.weak_external(SymbolId::from_usize_unchecked(i))?;
            Auxiliary::Weak(symbol(obj, target.index())?, search)
        }
        _ => return None,
    };
    Some((id, record))
}

// Cross-module import and export tables can shrink when copying. Check
// file names, checksums and line records before retaining a debug object.
fn sources(data: &[u8]) -> Result<Vec<(u32, &[u8])>> {
    let mut parts = Vec::new();
    scopes::subsections(data, |kind, base, part| {
        let mut body = &data[base..base + part.len()];
        if kind == 0xf4 {
            // C2 may reorder headers imported for inlinees along with
            // their inlinee references. Compare complete checksum records,
            // including their offsets into the unchanged string table.
            let first = parts.len();
            while !body.is_empty() {
                let size = 6 + usize::from(*body.get(4).context("short CodeView checksum")?);
                let (record, rest) = body.split_at_checked(size.next_multiple_of(4)).context("truncated checksum")?;
                parts.push((kind, record));
                body = rest;
            }
            parts[first..].sort_unstable();
        } else if matches!(kind, 0xf2 | 0xf3) || (kind == 0xf1 && u16_at(part, 2)? == 0x1101) {
            parts.push((kind, body));
        }
        Ok(())
    })?;
    Ok(parts)
}

pub fn compare(previous: &[u8], next: &[u8], release: bool) -> Reuse {
    use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE};
    let (Ok(old), Ok(new)) = (CoffObject::parse("previous.iobj", previous), CoffObject::parse("generated.iobj", next))
    else {
        return Reuse::Invalidate;
    };
    if old.header.machine != new.header.machine
        || old.sections.len() != new.sections.len()
        || old.symbols.len() != new.symbols.len()
    {
        return Reuse::Invalidate;
    }
    let mut reordered = false;
    let mut changed = false;
    for (i, (a, b)) in old.sections.iter().zip(&new.sections).enumerate() {
        let name = old.section_name_at(i);
        if name != new.section_name_at(i) || a.characteristics != b.characteristics {
            return Reuse::Invalidate;
        }
        if name == SYMBOLS || super::is_types(name) {
            if !release && !changed {
                let (left, right) = (old.section_data(a), new.section_data(b));
                if left != right {
                    changed = name != SYMBOLS || !matches!((sources(left), sources(right)), (Ok(x), Ok(y)) if x == y);
                }
            }
            continue;
        }
        if a.contribution_size() != b.contribution_size() || old.relocs(i).len() != new.relocs(i).len() {
            return Reuse::Invalidate;
        }
        if !(name == b".chks64" && a.characteristics == 0xa00) && old.section_data(a) != new.section_data(b) {
            if a.characteristics & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) != 0 {
                return Reuse::Invalidate;
            }
            changed = true;
        }
        for (x, y) in old.relocs(i).zip(new.relocs(i)) {
            if x.virtual_address != y.virtual_address || x.rtype != y.rtype {
                return Reuse::Invalidate;
            }
            // Equal slot numbers can still reference different symbols
            // after a permutation. Check the target in both cases.
            let Some(target) = symbol(&old, x.symbol.index()) else { return Reuse::Invalidate };
            if Some(target) != symbol(&new, y.symbol.index()) {
                return Reuse::Invalidate;
            }
            reordered |= x.symbol != y.symbol;
        }
    }
    // Most slots are unchanged. Compare just the displaced records,
    // including unreferenced external definitions and their binding.
    let (mut before, mut after) = (Vec::new(), Vec::new());
    for i in 0..old.symbols.len() {
        let (Some(a), Some(b)) = (binding(&old, i), binding(&new, i)) else { return Reuse::Invalidate };
        if a != b {
            if changed {
                return Reuse::Invalidate;
            }
            before.push(a);
            after.push(b);
        }
    }
    if !before.is_empty() {
        before.sort_unstable();
        after.sort_unstable();
        if before != after {
            return Reuse::Invalidate;
        }
    }
    if !changed {
        Reuse::KeepPair
    } else if reordered {
        Reuse::Invalidate
    } else {
        Reuse::UpdateObject
    }
}

const CALLERS: u16 = 0x115b;
const INLINEES: u16 = 0x1168;

#[derive(PartialEq, Eq, Hash)]
struct Site {
    procedure: Vec<u8>,
    code_size: u32,
    offset: usize,
    size: usize,
}

fn sites(bytes: &[u8], mut visit: impl FnMut(usize, u16, Site)) -> Result<()> {
    let obj = CoffObject::parse("incremental.iobj", bytes).map_err(|e| e.into_anyhow())?;
    for (i, section) in obj.sections.iter().enumerate() {
        if obj.section_name_at(i) != SYMBOLS {
            continue;
        }
        scopes::subsections(obj.section_data(section), |kind, base, body| {
            if kind != 0xf1 {
                return Ok(());
            }
            let mut pos = 0;
            let mut proc = None;
            for record in record_iter(body) {
                let record = record?;
                let tag = u16_at(record, 2)?;
                match tag {
                    0x110f | 0x1110 | 0x1146 | 0x1147 => {
                        proc = Some((pos, u32_at(record, 16)?, &record[39..cstring_end(record, 39)?]));
                    }
                    CALLERS | INLINEES => {
                        let count = u32_at(record, 4)? as usize;
                        ensure!(count <= (record.len() - 8) / 4, "truncated inlinee list");
                        let (start, code_size, name) = proc.context("unowned incremental inlinee list")?;
                        let site =
                            Site { procedure: name.to_vec(), code_size, offset: pos - start, size: record.len() };
                        let at = section.pointer_to_raw_data as usize + base + pos + 2;
                        visit(at, tag, site);
                    }
                    _ => {}
                }
                pos += record.len();
            }
            Ok(())
        })?;
    }
    Ok(())
}

pub struct Inlinees(FxHashSet<Site>);

impl Inlinees {
    /// Decline reuse if the original already uses the temporary record kind.
    /// An unrecognized layout is a cache miss, never a reason to fail a link.
    pub fn prepare(previous: &mut [u8]) -> Option<Self> {
        let mut saved = FxHashSet::default();
        let mut offsets = Vec::new();
        let mut conflict = false;
        sites(previous, |at, tag, site| {
            conflict |= tag == CALLERS;
            offsets.push(at);
            saved.insert(site);
        })
        .ok()?;
        if conflict {
            return None;
        }
        for at in offsets {
            previous[at..at + 2].copy_from_slice(&CALLERS.to_le_bytes());
        }
        Some(Self(saved))
    }

    pub fn restore(self, generated: &mut [u8]) -> Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        let mut offsets = Vec::new();
        sites(generated, |at, tag, site| {
            if tag == CALLERS && self.0.contains(&site) {
                offsets.push(at);
            }
        })?;
        for at in offsets {
            generated[at..at + 2].copy_from_slice(&INLINEES.to_le_bytes());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{CALLERS, INLINEES, Inlinees};
    use crate::{SYMBOLS, put};

    fn object(tag: u16, name: u8) -> Vec<u8> {
        let mut obj = vec![0; 128];
        obj[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
        obj[20..28].copy_from_slice(SYMBOLS);
        put(&mut obj, 36, 68);
        put(&mut obj, 40, 60);
        put(&mut obj, 60, 4);
        put(&mut obj, 64, 0xf1);
        put(&mut obj, 68, 56);
        obj[72..76].copy_from_slice(&[42, 0, 0x47, 0x11]);
        obj[111] = name;
        obj[116..118].copy_from_slice(&10u16.to_le_bytes());
        obj[118..120].copy_from_slice(&tag.to_le_bytes());
        put(&mut obj, 120, 1);
        put(&mut obj, 124, 0x80000003);
        obj
    }

    #[test]
    fn rebase_only_previously_tagged_procedures() {
        let mut previous = object(INLINEES, b'f');
        let map = Inlinees::prepare(&mut previous).unwrap();
        assert_eq!(previous, object(CALLERS, b'f'));
        let mut output = previous.clone();
        put(&mut output, 124, 0x80100006);
        map.restore(&mut output).unwrap();
        let mut expected = object(INLINEES, b'f');
        put(&mut expected, 124, 0x80100006);
        assert_eq!(output, expected);
        let map = Inlinees::prepare(&mut expected).unwrap();
        let mut new = object(CALLERS, b'g');
        map.restore(&mut new).unwrap();
        assert_eq!(new, object(CALLERS, b'g'));
        assert!(Inlinees::prepare(&mut new).is_none());
        assert!(Inlinees::prepare(&mut previous[..125]).is_none());
    }
}
