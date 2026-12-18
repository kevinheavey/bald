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
