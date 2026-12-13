//! A replacement can leave its original strings and fixed-width constants in the pool.
//! Account for them from a checked initial link of the same shape. Never use
//! old bytes to discharge a live reference in the current link.
use bald_validate_capture::Replay;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, parse, parse_pie};
use bald_validate_invocation::{Driver, Invocation, select_dynamic};
use bald_validate_merge::is_merge;
use bald_validate_merge::prior::{self, Span};
use bald_validate_placement::ordinary::Prior;
use std::collections::BTreeMap;

use super::{Id, output};

fn compatible_pool(a: Section<'_>, b: Section<'_>) -> bool {
    a.name == b.name
        && a.kind == b.kind
        && a.align == b.align
        && a.flags == b.flags
        && a.entsize == b.entsize
        && if a.flags & 32 != 0 {
            a.entsize == 1 && a.size != 0 && b.size != 0
        } else {
            // Fixed-width constants keep the same element boundaries.
            a.size == b.size && a.name.starts_with(b".rodata.cst") && matches!(a.entsize, 4 | 8 | 16 | 32)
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
    copies: Copies,
    pub tables: Option<bald_validate_reserve::tables::Initial>,
    invocation: Invocation,
    addr: u64,
    data: Box<[u8]>,
}

// Key by absolute address, retaining the original input position and
// complete bytes of a contribution. No old output file is retained.
type Copies = BTreeMap<u64, (Id, Box<[u8]>)>;

pub struct Step<'a> {
    pub initial: &'a Baseline,
    next: &'a mut Copies,
    current: &'a Invocation,
    reset: &'a mut Option<Baseline>,
}

impl Baseline {
    pub fn accepts(&self, edit: &Invocation) -> bool {
        compatible(&self.invocation, edit)
    }

    pub fn advance<T, E>(
        &mut self,
        current: &Invocation,
        verify: impl FnOnce(Step<'_>) -> Result<T, E>,
    ) -> Result<T, E> {
        let mut next = Copies::new();
        let mut reset = None;
        let checked = verify(Step { initial: self, current, next: &mut next, reset: &mut reset })?;
        if let Some(new) = reset {
            *self = new;
        } else {
            self.copies = next;
        }
        Ok(checked)
    }
}

impl Step<'_> {
    /// An ordinary publication (including patch and restart) must pass
    /// independently. It can replace the baseline only after that verdict.
    pub fn prepare(self, out: &Elf<'_>, image: &[u8]) -> Result<Option<Self>, ReadError> {
        if out.sections.iter().any(|s| s.name.starts_with(b".bald.")) {
            return Ok(Some(self));
        }
        *self.reset = Some(snapshot(self.current, out, image)?);
        Ok(None)
    }
}

pub fn retain(initial: &Replay) -> Result<Baseline, ReadError> {
    let cold = parse_pie(&initial.image)?;
    if cold.sections.iter().any(|s| s.name.starts_with(b".bald.")) {
        return Err(Unsupported("expected initial and re-placed hosted captures".into()));
    }
    if !compatible(&initial.invocation, &initial.invocation) {
        return Err(Unsupported("expected initial hosted incremental GNU PIE".into()));
    }
    snapshot(&initial.invocation, &cold, &initial.image)
}

fn snapshot(cmd: &Invocation, cold: &Elf<'_>, image: &[u8]) -> Result<Baseline, ReadError> {
    let old = output(cold, b".rodata")?.1;
    if old.size != old.data.len() as u64 {
        return Err(Unsupported("expected file-backed initial pool".into()));
    }
    let tables = bald_validate_reserve::tables::retain(cold, image)?;
    Ok(Baseline { copies: Copies::new(), tables, invocation: cmd.clone(), addr: old.addr, data: old.data.into() })
}

pub fn check(initial: Option<&Baseline>, image: &Elf<'_>, moved: bool, plain: u64) -> Result<(), ReadError> {
    let Some(initial) = initial else { return Ok(()) };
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
    Ok(())
}

#[derive(Default)]
pub struct Inputs<'a> {
    step: Option<Step<'a>>,
    pub(crate) main: Option<Id>,
    pub prior: Prior,
    pub atoms: BTreeMap<Id, &'a [u8]>,
}

fn definitions<'a>(obj: &Elf<'a>) -> Vec<&'a [u8]> {
    let mut names: Vec<_> =
        obj.symbols.iter().filter(|s| s.bind == 1 && s.section != 0 && !s.name.is_empty()).map(|s| s.name).collect();
    names.sort_unstable();
    names
}

// A new reference can extract the same archive members in a different
// order. Match only uniquely identified sets of strong definitions. This
// order describes physical slots; binding, GC, references and symbol checks
// all keep the newly selected input indices.
fn permutation(old: &[&[u8]], current: &[&[u8]], objects: &[Elf<'_>]) -> Result<Vec<usize>, ReadError> {
    let mut remaining = BTreeMap::new();
    let mut order: Vec<_> = (0..objects.len()).collect();
    for (i, obj) in objects.iter().enumerate() {
        if current[i] == old[i] {
            continue;
        }
        let names = definitions(obj);
        if names.is_empty() || remaining.insert(names, i).is_some() {
            return Err(Unsupported("ambiguous changed object identities".into()));
        }
    }
    for (i, &bytes) in old.iter().enumerate() {
        if current[i] == bytes {
            continue;
        }
        let names = definitions(&parse(bytes)?);
        order[i] = remaining.remove(&names).ok_or_else(|| Unsupported("changed object definition set".into()))?;
    }
    if order.iter().copied().eq(0..objects.len()) {
        order.clear()
    }
    Ok(order)
}

/// The outer entry point validates the initial capture first. Re-select
/// its archives from that invocation, independent of the current output.
pub fn inputs<'a>(step: Option<Step<'a>>, current: &[&[u8]], objects: &[Elf<'_>]) -> Result<Inputs<'a>, ReadError> {
    let mut retired = Inputs::default();
    let Some(step) = step else { return Ok(retired) };
    let initial = step.initial;
    retired.step = Some(step);
    let selected = select_dynamic(&initial.invocation).map_err(|why| Unsupported(format!("{why:?}")))?;
    if selected.objects.len() != objects.len() || objects.len() != current.len() {
        return Err(Unsupported("different object count in initial link".into()));
    }
    if !initial.invocation.gc_sections {
        retired.prior.order = permutation(&selected.objects, current, objects)?;
    }
    for (pos, bytes) in selected.objects.into_iter().enumerate() {
        let file = retired.prior.order.get(pos).copied().unwrap_or(pos);
        if current[file] == bytes {
            continue;
        }
        let prior = parse(bytes)?;
        let obj = &objects[file];
        if prior.sections.len() != obj.sections.len() {
            return Err(Unsupported("edited object changed section count".into()));
        }
        for (i, (&a, &b)) in prior.sections.iter().zip(&obj.sections).enumerate() {
            if (a.name == b".text" || a.name.starts_with(b".text.")) && a.size != b.size {
                if initial.invocation.gc_sections
                    || a.name != b.name
                    || (a.kind, b.kind) != (1, 1)
                    || (a.flags, b.flags) != (6, 6)
                    || a.align != b.align
                    || a.size == 0
                    || b.size == 0
                {
                    return Err(Unsupported("changed code section shape or alignment".into()));
                }
                let main = |input: &Elf<'_>| {
                    input
                        .symbols
                        .iter()
                        .any(|sym| sym.name == b"main" && (sym.section, sym.value, sym.bind, sym.kind) == (i, 0, 1, 2))
                };
                if main(&prior) && main(obj) && retired.main.replace((file, i)).is_some() {
                    return Err(Unsupported("ambiguous changed main function".into()));
                }
                retired.prior.text.insert((file, i), a.size);
            }
            if !is_merge(&a) && !is_merge(&b) || is_merge(&a) && is_merge(&b) && a.data == b.data {
                continue;
            }
            if !compatible_pool(a, b) {
                return Err(Unsupported("edited atom changed shape or alignment".into()));
            }
            retired.atoms.insert((file, i), a.data);
        }
    }
    Ok(retired)
}

impl Inputs<'_> {
    pub(super) fn original_rodata(&self) -> Option<(u64, &[u8])> {
        self.step.as_ref().map(|s| (s.initial.addr, s.initial.data.as_ref()))
    }

    // When a growing section moves past a previous replacement, the old
    // slot may remain intact. Accept only the entire recorded contribution
    // at its previous address. It supplies no live anchor or field value.
    pub(super) fn inactive(
        &mut self,
        objects: &[Elf<'_>],
        address: u64,
        bytes: &[u8],
    ) -> Result<Option<usize>, ReadError> {
        let Some(step) = &mut self.step else { return Ok(None) };
        let Some(&((pos, section), ref old)) = step.initial.copies.get(&address) else { return Ok(None) };
        let file = self.prior.order.get(pos).copied().unwrap_or(pos);
        if !self.atoms.contains_key(&(file, section)) {
            return Ok(None);
        }
        let current = objects[file].sections[section];
        if current.flags & 32 == 0 {
            return Ok(None);
        }
        let length = match prior::classify(old, current.data, bytes) {
            Span::CheckLive => return Ok(None),
            Span::Corrupt => return Err(format!("changed inactive extension at {address:#x}").into()),
            Span::Inactive(length) => length,
        };
        step.next.insert(address, ((pos, section), old.clone()));
        Ok(Some(length))
    }

    pub(super) fn record(&mut self, objects: &[Elf<'_>], extra: usize, copies: &BTreeMap<Id, (usize, u64)>) {
        let Some(step) = &mut self.step else { return };
        for (&(file, section), &(output, address)) in copies {
            let input = objects[file].sections[section];
            if output == extra && input.flags & 32 != 0 {
                let pos = self.prior.order.iter().position(|&i| i == file).unwrap_or(file);
                step.next.insert(address, ((pos, section), input.data.into()));
            }
        }
    }
}
