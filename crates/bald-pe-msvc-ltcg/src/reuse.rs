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

/// A data-only edit can change the IOBJ while C2 keeps the previous IPDB.
/// Check the section and symbol slots that database can refer to before
/// associating it with a new object. C2 can compact debug streams when
/// copying functions, so raw file offsets and debug lengths may differ.
pub fn compatible(previous: &[u8], next: &[u8]) -> bool {
    use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_MEM_EXECUTE, Reloc};
    let (Ok(old), Ok(new)) = (CoffObject::parse("previous.iobj", previous), CoffObject::parse("generated.iobj", next))
    else {
        return false;
    };
    if old.header.machine != new.header.machine
        || old.sections.len() != new.sections.len()
        || old.symbols.len() != new.symbols.len()
    {
        return false;
    }
    let reloc = |r: Reloc| (r.virtual_address, r.symbol, r.rtype);
    for (i, (a, b)) in old.sections.iter().zip(&new.sections).enumerate() {
        let name = old.section_name_at(i);
        if name != new.section_name_at(i) || a.characteristics != b.characteristics {
            return false;
        }
        if name == SYMBOLS || name == super::TYPES {
            continue;
        }
        if a.contribution_size() != b.contribution_size()
            || !old.relocs(i).map(reloc).eq(new.relocs(i).map(reloc))
            || (a.characteristics & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_MEM_EXECUTE) != 0
                && old.section_data(a) != new.section_data(b))
        {
            return false;
        }
    }
    old.symbols.iter().zip(&new.symbols).all(|(a, b)| {
        a.value == b.value
            && a.section_number == b.section_number
            && a.storage_class == b.storage_class
            && a.aux_count == b.aux_count
            && a.sym_type == b.sym_type
            && old.symbol_name(a) == new.symbol_name(b)
    })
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
    fn data_only_edits_can_share_an_ipdb_but_new_slots_or_code_cannot() {
        // One section, one ADDR32 relocation, one external symbol.
        let mut old = vec![0u8; 96];
        old[..4].copy_from_slice(&[0x64, 0x86, 1, 0]);
        put(&mut old, 8, 74);
        put(&mut old, 12, 1);
        old[20..25].copy_from_slice(b".data");
        put(&mut old, 36, 4);
        put(&mut old, 40, 60);
        put(&mut old, 44, 64);
        old[52] = 1;
        put(&mut old, 56, 0xc0000040);
        old[72] = 2;
        old[74] = b'a';
        old[86] = 1;
        old[90] = 2;
        put(&mut old, 92, 4);
        let mut edited = old.clone();
        put(&mut edited, 60, 42);
        assert!(super::compatible(&old, &edited));
        for offset in [0, 20, 56, 64, 72, 74, 82, 90] {
            let mut changed = edited.clone();
            changed[offset] ^= 1;
            assert!(!super::compatible(&old, &changed), "offset {offset}");
        }
        assert!(!super::compatible(&old, &edited[..74]));
        for bytes in [&mut old, &mut edited] {
            bytes[20..25].copy_from_slice(b".text");
            put(bytes, 56, 0x60000020);
        }
        assert!(!super::compatible(&old, &edited));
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
