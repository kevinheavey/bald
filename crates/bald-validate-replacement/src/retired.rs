//! A replacement can leave its original strings and fixed-width constants in the pool.
//! Account for them from a checked initial link of the same shape. Never use
//! old bytes to discharge a live reference in the current link.
use bald_validate_capture::Replay;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, parse, parse_pie};
use bald_validate_invocation::{Driver, Invocation, select_dynamic};
use bald_validate_merge::is_merge;
use std::collections::BTreeMap;

use super::{Id, output};

fn same_boundaries(a: Section<'_>, b: Section<'_>) -> bool {
    a.name == b.name
        && a.kind == b.kind
        && a.align == b.align
        && a.size == b.size
        && a.flags == b.flags
        && a.entsize == b.entsize
        && a.data.len() == b.data.len()
        && if a.flags & 32 != 0 {
            a.entsize == 1 && a.data.iter().zip(b.data).all(|(&x, &y)| (x == 0) == (y == 0))
        } else {
            // Fixed-width constants keep the same element boundaries.
            a.name.starts_with(b".rodata.cst") && matches!(a.entsize, 4 | 8 | 16 | 32)
        }
}

pub fn compatible(initial: &Invocation, current: &Invocation) -> bool {
    [initial, current]
        .into_iter()
        .all(|c| c.incremental && c.driver == Driver::Gnu && c.uses_dsos() && c.eh_frame_hdr && c.pie && !c.shared)
        && initial.gc_sections == current.gc_sections
}

/// Retain the checked pool and command, allowing the rest of the initial
/// image to be released before parsing the replacement. Input bytes are
/// shared through the invocation's immutable reference-counted buffers.
pub struct Baseline {
    invocation: Invocation,
    addr: u64,
    data: Box<[u8]>,
}

pub fn retain(initial: &Replay) -> Result<Baseline, ReadError> {
    let cold = parse_pie(&initial.image)?;
    if cold.sections.iter().any(|s| s.name.starts_with(b".bald.")) {
        return Err(Unsupported("expected initial and re-placed hosted captures".into()));
    }
    let old = output(&cold, b".rodata")?.1;
    if old.size != old.data.len() as u64 {
        return Err(Unsupported("expected file-backed initial pool".into()));
    }
    Ok(Baseline { invocation: initial.invocation.clone(), addr: old.addr, data: old.data.into() })
}

/// The outer entry point validates the initial capture first. Re-select
/// its archives from that invocation, independent of the current output.
pub fn strings<'a>(
    initial: Option<&'a Baseline>,
    current: &[&[u8]],
    objects: &[Elf<'_>],
    image: &Elf<'_>,
    moved: bool,
    plain: u64,
) -> Result<BTreeMap<Id, &'a [u8]>, ReadError> {
    let mut retired = BTreeMap::new();
    let Some(initial) = initial else { return Ok(retired) };
    if !moved {
        return Err(Unsupported("expected initial and re-placed hosted captures".into()));
    }
    let new = output(image, b".rodata")?.1;
    if initial.addr != new.addr
        || initial.data.len() as u64 != new.size
        || new.data.len() != initial.data.len()
        || plain > new.size
    {
        return Err(Unsupported("changed extent of initial pool".into()));
    }
    if initial.data[plain as usize..] != new.data[plain as usize..] {
        return Err("retained pool differs from the checked initial link".into());
    }
    let selected = select_dynamic(&initial.invocation).map_err(|why| Unsupported(format!("{why:?}")))?;
    if selected.objects.len() != objects.len() || objects.len() != current.len() {
        return Err(Unsupported("different object count in initial link".into()));
    }
    for (file, bytes) in selected.objects.into_iter().enumerate() {
        if current[file] == bytes {
            continue;
        }
        let prior = parse(bytes)?;
        let obj = &objects[file];
        if prior.sections.len() != obj.sections.len() {
            return Err(Unsupported("edited object changed section count".into()));
        }
        for (i, (&a, &b)) in prior.sections.iter().zip(&obj.sections).enumerate() {
            if !is_merge(&a) && !is_merge(&b) || is_merge(&a) && is_merge(&b) && a.data == b.data {
                continue;
            }
            if !same_boundaries(a, b) {
                return Err(Unsupported("edited atom changed shape or alignment".into()));
            }
            retired.insert((file, i), a.data);
        }
    }
    Ok(retired)
}
