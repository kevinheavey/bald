//! A replacement can leave its original strings and fixed-width constants in the pool.
//! Account for them from a checked initial link of the same shape. Never use
//! old bytes to discharge a live reference in the current link.
#![forbid(unsafe_code)]
pub mod image;
use bald_validate_capture::Replay;
use bald_validate_capture::members::Members;
use bald_validate_elf::ReadError::Unsupported;
use bald_validate_elf::{Elf, ReadError, Section, parse};
use bald_validate_invocation::{Invocation, Origin, select_dynamic};
use bald_validate_merge::is_merge;
use bald_validate_merge::prior::{self, Span};
use bald_validate_placement::ordinary::{Entries, Prior, Released};
use bald_validate_placement::{Location, Locations};
use std::collections::{BTreeMap, BTreeSet};

type Id = (usize, usize);

pub fn output<'a>(image: &Elf<'a>, name: &[u8]) -> Result<(usize, Section<'a>), ReadError> {
    let mut list = image.sections.iter().copied().enumerate().filter(|(_, s)| s.name == name);
    let Some((i, s)) = list.next() else { return Err("missing patch load".into()) };
    if list.next().is_some() || s.data.len() as u64 != s.size || s.addr.checked_add(s.size).is_none() {
        return Err("invalid patch load".into());
    }
    Ok((i, s))
}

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

/// Retain only the checked pool, members and layout evidence needed for
/// later publications. Unselected input buffers can be released.
pub struct Baseline {
    /// Original .eh_frame address, file offset and size for packed static CRT.
    pub crt_frame: Option<(u64, u64, u64)>,
    copies: Copies,
    // Address and length of the last checked code extension. No
    // retired instruction can supply a byte of the next live image.
    text: Option<(u64, u64)>,
    pub strings: Box<[u8]>,
    pub tables: Option<bald_validate_reserve::tables::Initial>,
    gc_sections: bool,
    soname: Option<String>,
    script: Option<std::sync::Arc<[u8]>>,
    dead: BTreeSet<Id>,
    members: Members,
    owners: Vec<Origin>,
    pool: Option<(u64, Box<[u8]>)>,
    exceptions: Option<(u64, Box<[u8]>)>,
}

// Key by absolute address, retaining the original input position and
// complete bytes of a contribution. No old output file is retained.
type Copies = BTreeMap<u64, (Id, Box<[u8]>)>;

#[derive(Default)]
struct Pending {
    copies: Copies,
    text: Option<(u64, u64)>,
    strings: Box<[u8]>,
    tables: Option<bald_validate_reserve::tables::Initial>,
    tls: Option<bald_validate_reserve::tls::Template>,
}

pub struct Step<'a> {
    owners: Vec<Origin>,
    pub initial: &'a Baseline,
    next: &'a mut Pending,
    current: &'a Invocation,
    reset: &'a mut Option<Baseline>,
}

impl Baseline {
    pub fn accepts(&self, edit: &Invocation) -> bool {
        edit.incremental_client()
            && self.gc_sections == edit.gc_sections
            && self.soname == edit.soname
            && self.script.as_ref() == edit.version_script.as_ref().map(|(_, bytes)| bytes)
    }

    pub fn advance<T, E>(
        &mut self,
        current: &Invocation,
        verify: impl FnOnce(Step<'_>) -> Result<T, E>,
    ) -> Result<T, E> {
        publish(
            self,
            |initial, next, reset| verify(Step { initial, current, owners: Vec::new(), next, reset }),
            Self::apply,
        )
    }

    fn apply(&mut self, next: Pending) {
        self.copies = next.copies;
        self.strings = next.strings;
        self.text = next.text;
        if next.tables.is_some() {
            self.tables = next.tables;
        }
        if let Some(tables) = &mut self.tables {
            tables.tls = next.tls;
        }
    }
}

// Verification sees the predecessor only through a shared reference. It
// can stage a patch or a new baseline. Only one is published on success.
fn publish<S, P: Default, T, E>(
    state: &mut S,
    verify: impl FnOnce(&S, &mut P, &mut Option<S>) -> Result<T, E>,
    apply: impl FnOnce(&mut S, P),
) -> Result<T, E> {
    let mut patch = P::default();
    let mut reset = None;
    let checked = verify(state, &mut patch, &mut reset)?;
    if let Some(new) = reset {
        *state = new;
    } else {
        apply(state, patch);
    }
    Ok(checked)
}

pub type Selected<'a> = (Pass<'a>, Vec<Origin>);

pub enum Pass<'a> {
    Start(&'a Invocation, &'a mut Option<Baseline>),
    Edit(Step<'a>),
}

impl<'a> Pass<'a> {
    /// Record the initial or replacement baseline during the ordinary
    /// output check. The caller publishes this state only on success.
    pub fn prepare(
        self,
        out: &Elf<'_>,
        image: &[u8],
        inputs: &[&[u8]],
        owners: Vec<Origin>,
        dead: &BTreeSet<Id>,
    ) -> Result<Option<Step<'a>>, ReadError> {
        let moved = out.sections.iter().any(|s| s.name.starts_with(b".bald."));
        let (cmd, saved) = match self {
            Self::Start(..) if moved => {
                return Err(Unsupported("expected initial capture before replacement".into()));
            }
            Self::Start(cmd, _) if !cmd.incremental_client() && !cmd.incremental_crt() => {
                return Err(Unsupported("expected initial hosted incremental GNU link".into()));
            }
            Self::Start(cmd, saved) => (cmd, saved),
            Self::Edit(step) if moved && step.current.stripped => {
                return Err(Unsupported("packed replacements require a named image".into()));
            }
            Self::Edit(mut step) if moved => {
                step.owners = owners;
                if let Some(tls) = step.initial.tables.as_ref().and_then(|tables| tables.tls.as_ref()) {
                    step.next.tls = tls.next(out, image)?;
                }
                if step.initial.soname.is_some() {
                    step.next.tables = step.initial.tables.as_ref().map(|t| t.next_shared(out, image)).transpose()?;
                    step.next.strings = output(out, b".dynstr")?.1.data.into();
                }
                if step.initial.soname.is_some() || step.initial.crt_frame.is_some() {
                    let (_, extension) = output(out, b".bald.text")?;
                    step.next.text = Some((extension.addr, extension.size));
                }
                return Ok(Some(step));
            }
            Self::Edit(step) => (step.current, step.reset),
        };
        *saved = Some(snapshot(cmd, out, image, inputs, owners, dead)?);
        Ok(None)
    }
}

/// Without a verified GC result the helper may only retain an
/// uncollected link. Collected links require Pass::prepare.
pub fn retain(initial: &Replay) -> Result<Baseline, ReadError> {
    if initial.invocation.gc_sections {
        return Err(Unsupported("missing live set for initial collected link".into()));
    }
    let cold = bald_validate_elf::parse_dynamic_debug(&initial.image, true)?;
    let mut saved = None;
    let selected = select_dynamic(&initial.invocation).map_err(|why| Unsupported(format!("{why:?}")))?;
    Pass::Start(&initial.invocation, &mut saved).prepare(
        &cold,
        &initial.image,
        &selected.objects,
        selected.owners,
        &BTreeSet::new(),
    )?;
    saved.ok_or_else(|| Unsupported("expected initial hosted incremental GNU link".into()))
}

// A shared object can have neither plain constants nor mergeable data.
// Preserve absence separately from a present zero-length section.
fn rodata<'a>(image: &Elf<'a>) -> Result<Option<Section<'a>>, ReadError> {
    if image.sections.iter().any(|s| s.name == b".rodata") {
        return output(image, b".rodata").map(|(_, section)| Some(section));
    }
    Ok(None)
}

fn snapshot(
    cmd: &Invocation,
    cold: &Elf<'_>,
    image: &[u8],
    inputs: &[&[u8]],
    owners: Vec<Origin>,
    dead: &BTreeSet<Id>,
) -> Result<Baseline, ReadError> {
    let pool = rodata(cold)?.map(|old| (old.addr, old.data.into()));
    let tables = bald_validate_reserve::tables::retain(cold, image)?;
    let members = Members::record(&cmd.inputs, inputs).ok_or("selection outside captured inputs")?;
    Ok(Baseline {
        crt_frame: if cmd.incremental_crt() {
            let (_, f) = output(cold, b".eh_frame")?;
            Some((f.addr, f.offset, f.size))
        } else {
            None
        },
        copies: Copies::new(),
        text: None,
        strings: if cmd.soname.is_some() { output(cold, b".dynstr")?.1.data.into() } else { Box::default() },
        tables,
        gc_sections: cmd.gc_sections,
        soname: cmd.soname.clone(),
        script: cmd.version_script.as_ref().map(|(_, bytes)| bytes.clone()),
        dead: if cmd.gc_sections { dead.clone() } else { BTreeSet::new() },
        members,
        owners,
        pool,
        exceptions: if cold.sections.iter().any(|s| s.name == b".gcc_except_table") {
            let (_, s) = output(cold, b".gcc_except_table")?;
            Some((s.addr, s.data.into()))
        } else {
            None
        },
    })
}

pub fn check(initial: Option<&Baseline>, image: &Elf<'_>, moved: bool, plain: u64) -> Result<(), ReadError> {
    let Some(initial) = initial else { return Ok(()) };
    if !moved {
        return Err(Unsupported("expected initial capture before replacement".into()));
    }
    let (data, new) = match (&initial.pool, rodata(image)?) {
        (None, None) if plain == 0 => return Ok(()),
        (Some((addr, data)), Some(new)) if *addr == new.addr && data.len() == new.data.len() && plain <= new.size => {
            (data, new)
        }
        _ => return Err(Unsupported("changed extent of initial pool".into())),
    };
    if data[plain as usize..] != new.data[plain as usize..] {
        return Err("retained pool differs from the checked initial link".into());
    }
    Ok(())
}

#[derive(Default)]
pub struct Inputs<'a> {
    step: Option<Step<'a>>,
    pub main: Option<Id>,
    /// Stable, unambiguous function identities at released shared-library entries.
    pub entries: BTreeMap<Id, Entries>,
    pub prior: Prior,
    pub released: BTreeMap<usize, Released>,
    /// Old payloads for plain, relocation-free read-only sections that
    /// grew. Only these sizes describe the slots in the original file.
    pub grown: BTreeMap<Id, &'a [u8]>,
    pub atoms: BTreeMap<Id, &'a [u8]>,
}

fn strong_functions<'a>(obj: &Elf<'a>) -> BTreeSet<&'a [u8]> {
    obj.symbols
        .iter()
        .filter(|s| {
            (s.bind, s.kind, s.vis, s.value) == (1, 2, 0, 0)
                && !s.name.is_empty()
                && s.size > 0
                && obj.sections.get(s.section).is_some_and(|sec| sec.flags == 6 && sec.kind == 1 && sec.size == s.size)
        })
        .map(|s| s.name)
        .collect()
}

fn provider_owners(
    step: &Step<'_>,
    selected: &[&[u8]],
    current: &[&[u8]],
    objects: &[Elf<'_>],
) -> Result<bool, ReadError> {
    let old = &step.initial.owners;
    let now = &step.owners;
    if selected.len() != current.len() || old.len() != selected.len() || now.len() != current.len() {
        return Ok(false);
    }
    for i in 0..selected.len() {
        if selected[i] == current[i] {
            continue;
        }
        if old[i] != now[i] {
            return Ok(false);
        }
        if old[i].member.is_some() {
            // Even an equal ordinal and name can designate a different
            // member after a reorder. Require a surviving strong definition.
            let prior = parse(selected[i])?;
            // COMDAT providers can legally recur in several members.
            let names = strong_functions(&prior);
            if names.is_disjoint(&strong_functions(&objects[i])) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// The previous member order comes from the independently checked prior
/// link. The current link must resolve its own archive selection.
pub fn inputs<'a>(
    step: Option<Step<'a>>,
    current: &[&[u8]],
    objects: &[Elf<'_>],
    dead: &BTreeSet<Id>,
) -> Result<Inputs<'a>, ReadError> {
    let mut retired = Inputs::default();
    let Some(step) = step else { return Ok(retired) };
    let initial = step.initial;
    let selected = initial.members.views();
    // Matching inputs never establishes a live target. It identifies the
    // prior slot to check when exports have appeared or disappeared.
    let provider_edit = initial.soname.is_some() && provider_owners(&step, &selected, current, objects)?;
    let packed_gc = initial.gc_sections && initial.crt_frame.is_some();
    if packed_gc && !provider_owners(&step, &selected, current, objects)? {
        return Err(Unsupported("changed collected CRT input ownership".into()));
    }
    retired.step = Some(step);
    if !provider_edit {
        retired.prior = Prior::from_captures(&selected, current, objects, initial.gc_sections)?;
    }
    for (pos, bytes) in selected.into_iter().enumerate() {
        let file = retired.prior.order.get(pos).copied().unwrap_or(pos);
        if current[file] == bytes {
            continue;
        }
        let prior = parse(bytes)?;
        let obj = &objects[file];
        if (initial.gc_sections || provider_edit) && prior.sections.len() != obj.sections.len() {
            retired.structural(file, &prior, obj, &initial.dead, dead)?;
            continue;
        }
        if prior.sections.len() != obj.sections.len() {
            return Err(Unsupported("edited object changed section count".into()));
        }
        if initial.soname.is_some() || initial.crt_frame.is_some() {
            for (sym, identity) in bald_validate_history::forward::candidates(file, &prior) {
                if sym.vis == 0 {
                    retired.entries.entry((file, sym.section)).or_default().push((sym.value, identity));
                }
            }
        }
        for (i, (&a, &b)) in prior.sections.iter().zip(&obj.sections).enumerate() {
            if (a.name == b".text" || a.name.starts_with(b".text.")) && a.size != b.size {
                if packed_gc && initial.dead.contains(&(file, i)) && dead.contains(&(file, i)) {
                    continue;
                }
                if initial.gc_sections && (!packed_gc || initial.dead.contains(&(file, i)))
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
                if initial.soname.is_none() && main(&prior) && main(obj) && retired.main.replace((file, i)).is_some() {
                    return Err(Unsupported("ambiguous changed main function".into()));
                }
                retired.prior.text.insert((file, i), a.size);
            }
            if provider_edit && !initial.gc_sections && a.name == b".data" && a.size != b.size {
                if (a.kind, a.flags, b.kind, b.flags, b.name, b.align) != (1, 3, 1, 3, a.name, a.align)
                    || !(1..b.size).contains(&a.size)
                    || prior.relas.iter().chain(&obj.relas).any(|r| r.section == i)
                    || retired.prior.data.is_some()
                {
                    return Err(Unsupported("expected one growing plain data slot".into()));
                }
                retired.prior.data = Some(((file, i), a.data.into()));
            }
            if initial.gc_sections && a.name.starts_with(b".rodata.") && a.flags == 2 && a.size != b.size {
                if (a.kind, b.kind, b.name, b.flags, b.align) != (1, 1, a.name, a.flags, a.align)
                    || !(1..b.size).contains(&a.size)
                    || prior.relas.iter().chain(&obj.relas).any(|r| r.section == i)
                {
                    return Err(Unsupported("changed read-only section shape".into()));
                }
                retired.grown.insert((file, i), a.data);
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
    /// Whole protected tables may move into the spare between the active GOT
    /// words and the TLS allocation. An object symbol proposes a placement.
    /// The caller checks every live symbol, byte and loader write there.
    pub fn protected(
        &self,
        objects: &[Elf<'_>],
        image: &Elf<'_>,
        locations: &mut Locations,
        spare: u64,
    ) -> Result<(), ReadError> {
        let Some(step) = &self.step else { return Ok(()) };
        let Some(template) = step.initial.tables.as_ref().and_then(|t| t.tls.as_ref()) else { return Ok(()) };
        let (index, got) = output(image, b".got")?;
        let anchors = image.symbols.iter().filter(|s| s.section == index && s.kind == 1 && s.bind == 1);
        if anchors.clone().next().is_none() {
            return Ok(());
        }
        let (original, old) = output(image, b".data.rel.ro")?;
        if !template.retired_pointers(&old) {
            return Err("changed retired protected pointers".into());
        }
        // Every retired table must be independently located. Input sizes
        // (including any unlabelled words) determine the occupied ranges.
        let tables: BTreeSet<_> =
            locations.iter().filter_map(|(&id, loc)| (loc.output == original).then_some(id)).collect();
        let mut span: Vec<_> =
            tables.iter().map(|&id| (locations[&id].address, objects[id.0].sections[id.1].size)).collect();
        span.sort_unstable();
        let mut cursor = old.addr;
        for (address, size) in span {
            if address != cursor {
                return Err(Unsupported("expected contiguous protected inputs".into()));
            }
            cursor = cursor.checked_add(size).ok_or("protected input overflow")?;
        }
        if cursor.checked_sub(old.addr) != Some(old.size) {
            return Err(Unsupported("expected complete protected inputs".into()));
        }
        let mut symbols = BTreeMap::new();
        for (file, obj) in objects.iter().enumerate() {
            for sym in &obj.symbols {
                let id = (file, sym.section);
                if sym.kind == 1
                    && sym.bind == 1
                    && tables.contains(&id)
                    && !sym.name.is_empty()
                    && symbols.insert(sym.name, (id, sym.value)).is_some()
                {
                    return Err(Unsupported("ambiguous protected object anchor".into()));
                }
            }
        }
        let end = got.addr.checked_add(got.size).ok_or("GOT extent overflow")?;
        let begin = end.checked_sub(spare).filter(|&start| start >= got.addr).ok_or("bad GOT spare")?;
        let mut proposed = BTreeMap::new();
        for anchor in anchors {
            let &(id, offset) = symbols.get(anchor.name).ok_or("missing protected object anchor")?;
            let address = anchor.value.checked_sub(offset).ok_or("protected anchor underflow")?;
            let input = objects[id.0].sections[id.1];
            if input.size == 0
                || address < begin
                || address.checked_add(input.size).is_none_or(|e| e > end)
                || !address.is_multiple_of(input.align.max(1))
            {
                return Err("protected table outside GOT spare".into());
            }
            if proposed.insert(id, address).is_some_and(|old| old != address) {
                return Err("conflicting protected object anchors".into());
            }
        }
        if proposed.len() != tables.len() {
            return Err(Unsupported("expected a moved anchor for each protected input".into()));
        }
        let mut ranges: Vec<_> = proposed
            .iter()
            .map(|(&(file, section), &start)| (start, start + objects[file].sections[section].size))
            .collect();
        ranges.sort_unstable();
        if ranges.windows(2).any(|pair| pair[0].1 > pair[1].0) {
            return Err("overlapping protected tables".into());
        }
        for (id, address) in proposed {
            locations.insert(id, Location { output: index, address });
        }
        Ok(())
    }

    pub fn original(&self, output: &[u8]) -> Option<(u64, &[u8])> {
        let initial = self.step.as_ref()?.initial;
        let saved = match output {
            b".rodata" => &initial.pool,
            b".gcc_except_table" => &initial.exceptions,
            _ => return None,
        };
        saved.as_ref().map(|(addr, data)| (*addr, data.as_ref()))
    }

    // When a growing section moves past a previous replacement, the old
    // slot may remain intact. Accept only the entire recorded contribution
    // at its previous address. It supplies no live anchor or field value.
    pub fn inactive(&mut self, objects: &[Elf<'_>], address: u64, bytes: &[u8]) -> Result<Option<usize>, ReadError> {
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
        step.next.copies.insert(address, ((pos, section), old.clone()));
        Ok(Some(length))
    }

    pub fn record(&mut self, objects: &[Elf<'_>], extra: usize, copies: &BTreeMap<Id, (usize, u64)>) {
        let Some(step) = &mut self.step else { return };
        for (&(file, section), &(output, address)) in copies {
            let input = objects[file].sections[section];
            if output == extra && input.flags & 32 != 0 {
                let pos = self.prior.order.iter().position(|&i| i == file).unwrap_or(file);
                step.next.copies.insert(address, ((pos, section), input.data.into()));
            }
        }
    }
}

impl<'a> Inputs<'a> {
    pub fn packed_crt(&self) -> bool {
        self.step.as_ref().is_some_and(|step| step.initial.crt_frame.is_some())
    }

    pub fn prior_text(&self) -> Option<(u64, u64)> {
        self.step.as_ref()?.initial.text
    }

    // Independently enumerate the two live sets. Only the earlier set
    // supplies slot lengths. A function name or section number is never
    // used to claim that a new function owns the corresponding old slot.
    fn structural(
        &mut self,
        file: usize,
        prior: &Elf<'a>,
        current: &Elf<'_>,
        old_dead: &BTreeSet<Id>,
        dead: &BTreeSet<Id>,
    ) -> Result<(), ReadError> {
        let split = |obj: &Elf<'_>, discarded: &BTreeSet<Id>| {
            let mut code = Vec::new();
            let mut others = Vec::new();
            for (i, s) in obj.sections.iter().enumerate() {
                if discarded.contains(&(file, i)) || s.flags & 2 == 0 || s.name == b".eh_frame" {
                    continue;
                }
                if s.flags & 4 != 0 {
                    if s.flags != 6
                        || s.kind != 1
                        || bald_validate_placement::ordinary::family(s.name) != Some(b".text")
                    {
                        return Err(Unsupported("special code class in collected edit".into()));
                    }
                    code.push(i);
                } else {
                    others.push(i);
                }
            }
            others.sort_by_key(|&i| {
                (bald_validate_placement::ordinary::family(obj.sections[i].name), is_merge(&obj.sections[i]))
            });
            Ok((code, others))
        };
        let (cold, old) = split(prior, old_dead)?;
        let (_, new) = split(current, dead)?;
        if old.len() != new.len() {
            return Err(Unsupported(format!(
                "changed non-code contribution count in input {file}: {} to {}",
                old.len(),
                new.len()
            )));
        }
        let mut functions = BTreeMap::<usize, Entries>::new();
        for (sym, identity) in bald_validate_history::forward::candidates(file, prior) {
            if let Ok(slot) = cold.binary_search(&sym.section) {
                functions.entry(slot).or_default().push((sym.value, identity));
            }
        }
        let cold = cold
            .into_iter()
            .map(|i| {
                let s = prior.sections[i];
                (s.size, s.align.max(1))
            })
            .collect();
        self.released.insert(file, Released { cold, functions, ..Released::default() });
        for (j, i) in old.into_iter().zip(new) {
            let a = prior.sections[j];
            let b = current.sections[i];
            if is_merge(&a) || is_merge(&b) {
                if !compatible_pool(a, b) {
                    return Err(Unsupported("changed merged contribution shape".into()));
                }
                if a.data != b.data {
                    self.atoms.insert((file, i), a.data);
                }
                continue;
            }
            if (a.flags, a.align, a.kind) != (b.flags, b.align, b.kind)
                || bald_validate_placement::ordinary::family(a.name)
                    != bald_validate_placement::ordinary::family(b.name)
            {
                return Err(Unsupported(format!("changed ordinary contribution shape {file}:{j} -> {i}")));
            }
            if a.size != b.size {
                if a.flags != 2
                    || a.kind != 1
                    || !a.name.starts_with(b".rodata.")
                    || a.size == 0
                    || b.size == 0
                    || prior.relas.iter().any(|r| r.section == j)
                    || current.relas.iter().any(|r| r.section == i)
                {
                    return Err(Unsupported(format!("changed non-plain contribution size {file}:{j} -> {i}")));
                }
                self.grown.insert((file, i), a.data);
            }
        }
        Ok(())
    }
}

#[cfg(all(test, not(kani)))]
mod tests;

#[cfg(kani)]
mod publication;
