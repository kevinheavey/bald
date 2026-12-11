//! Copy each live section of the changed objects to its new address and
//! relocate it; write the stubs, slots and thunks the plan needs.

use crate::Changed;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::Rela;
use bald_elf_replace_elf::Writes;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Areas, Old, Plan, Slot};
use bald_elf_replace_reloc::{Context, Dynamic};
use bald_elf_replace_state::{Area, Name, State};
use bald_elf_types::{SHF_ALLOC, SHF_EXECINSTR, SHF_TLS, SHF_WRITE, SHT_NOBITS};

pub struct Applied {
    /// The dynamic relocations the re-placed sections and slots need.
    pub dynamic: Vec<Rela>,
    /// The sections taken to be what the image has at an address folding
    /// made other sections' too, that are not: by object and section.
    pub unfolded: Vec<(usize, usize)>,
}

/// The bytes a patch adds to one segment: `[start, start + len)`.
struct Span {
    area: Area,
    start: u64,
    bytes: Vec<u8>,
}

impl Span {
    fn new(area: Area, end: u64, fill: u8) -> Self {
        let start = area.vaddr + area.used;
        Self { area, start, bytes: vec![fill; usize::try_from(end - start).unwrap_or(0)] }
    }
    fn holds(&self, address: u64) -> bool {
        self.start <= address && address < self.start + self.bytes.len() as u64
    }
}

pub fn dynamic(machine: Machine, address: u64, value: Dynamic) -> Rela {
    let kinds = machine.kinds();
    match value {
        Dynamic::Relative(addend) => Rela { offset: address, sym: 0, kind: kinds.relative, addend },
        Dynamic::Symbolic(sym, addend) => Rela { offset: address, sym, kind: kinds.symbolic, addend },
    }
}

#[allow(clippy::too_many_arguments)]
pub fn apply(
    image: &Image<'_>,
    state: &State,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    areas: &Areas,
    options: &bald_elf_replace_plan::Options,
    writes: &mut Writes,
) -> Result<Applied, String> {
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let context = Context {
        pie: options.pie,
        shared: options.shared.is_some(),
        relax: options.relax,
        lld: options.lld,
        thread_pointer: bald_elf_replace_tls::thread_pointer(
            image,
            plan.template,
            options.lld,
            options.shared.is_some(),
        ),
    };
    let mut spans = [
        Span::new(state.code, areas.code.next(), machine.trap()),
        Span::new(state.rodata, areas.rodata.next(), 0),
        Span::new(state.data, areas.data.next(), 0),
    ];
    // What the patch writes (start, size), which `pads` leaves alone.
    let mut written: Vec<(u64, u64)> = spans.iter().map(|span| (span.start, span.bytes.len() as u64)).collect();
    written.extend(plan.freed.iter().map(|&(start, size, _)| (start, size)));
    written.extend(plan.thunks.iter().map(|&(at, _)| (at, 1)));
    let offset_of = |address: u64| {
        image
            .elf
            .offset_of(address)
            .ok_or_else(|| format!("a re-placed address, {address:#x}, is not in the image's file"))
    };
    let mut put = |writes: &mut Writes, address: u64, bytes: &[u8]| -> Result<(), String> {
        if bytes.is_empty() {
            return Ok(());
        }
        if let Some(span) = spans.iter_mut().find(|s| s.holds(address)) {
            let at = usize::try_from(address - span.start).map_err(|_| "bad address")?;
            span.bytes.get_mut(at..at + bytes.len()).ok_or("a section overruns its segment")?.copy_from_slice(bytes);
        } else {
            writes.put(offset_of(address)?, bytes.to_vec());
        }
        Ok(())
    };
    // Code nothing runs any more traps, as the full link's padding does.
    for &(start, size, executable) in &plan.freed {
        if executable {
            put(writes, start, &vec![machine.trap(); usize::try_from(size).unwrap_or(0)])?;
        }
    }
    let mut dynamics = Vec::new();
    let mut unfolded = Vec::new();
    // Functions whose addresses the laid-out code takes (`pads`).
    let mut taken = Vec::new();
    for (k, (object, _)) in objects.iter().enumerate() {
        let laid = &plan.objects[k];
        for (i, &live) in laid.live.iter().enumerate() {
            let Some(address) = laid.address[i].filter(|_| live) else {
                continue;
            };
            let section = object.elf.sections[i];
            if section.flags & SHF_ALLOC == 0 {
                continue;
            }
            // Thread-local zero-filled data is in no file: each thread's
            // block starts zeroed past the template.
            if section.kind == SHT_NOBITS && section.flags & SHF_TLS != 0 {
                continue;
            }
            // Zero-filled data is zero where it goes: an image's own or a
            // patch segment's space no patch used before.
            if section.kind == SHT_NOBITS {
                if !object.relocations_of(i).is_empty() {
                    return Err("zero-filled data has relocations".into());
                }
                // Fresh patch storage and the image's memory-only BSS are
                // already zero. Only a reused file-backed prefix can be stale.
                let backed = image
                    .elf
                    .segments
                    .iter()
                    .find(|s| {
                        s.kind == bald_elf_types::PT_LOAD
                            && s.vaddr <= address
                            && address < s.vaddr.saturating_add(s.filesz)
                    })
                    .map_or(0, |s| (s.vaddr + s.filesz - address).min(section.size));
                let size = usize::try_from(backed).map_err(|_| "zero-filled section is too large")?;
                put(writes, address, &vec![0; size])?;
                continue;
            }
            let mut bytes = (object.elf.bytes(i)).ok_or("a section is malformed")?.to_vec();
            let executable = section.flags & SHF_EXECINSTR != 0;
            written.push((address, section.size));
            let relocated = dynamics.len();
            let relocations = object.applied_relocations_of(i);
            let resolve = |rela: &Rela| {
                rela.resolve(&laid.targets).ok_or_else(|| "a relocation's symbol was not resolved".to_owned())
            };
            let paired = machine.paired(address, &mut relocations.iter().map(resolve), &context)?;
            for rela in &relocations {
                let (fields, target) = resolve(rela)?;
                if image.ibt && !(executable && branch(machine, &bytes, fields)) {
                    taken.push(target.address);
                }
                let applied = machine.apply(&mut bytes, address, executable, fields, &target, &context, &paired)?;
                if let Some(value) = applied {
                    if section.flags & SHF_WRITE == 0 {
                        return Err("a read-only section would need a dynamic relocation".into());
                    }
                    dynamics.push(dynamic(machine, address + rela.offset, value));
                }
            }
            // Nothing is written where other sections' bytes are: the
            // section stays folded if it is still what is there.
            if laid.verify.contains(&i) {
                dynamics.truncate(relocated);
                let at = |address: u64, length: usize| {
                    let offset = image.elf.offset_of(address)?;
                    bald_elf_replace_elf::span(image.elf.data, offset, length as u64)
                };
                let folded = at(address, bytes.len())
                    .is_some_and(|there| object.still_folded(i, (&bytes, there), &|home| laid.address[home], &at));
                if !folded {
                    unfolded.push((k, i));
                }
                continue;
            }
            if executable {
                machine.check_code(&bytes, address)?;
            }
            put(writes, address, &bytes)?;
        }
    }
    for &(at, slot) in &plan.slots {
        match slot {
            Slot::Address(value) => {
                put(writes, at, &value.to_le_bytes())?;
                if options.pie {
                    dynamics.push(dynamic(machine, at, Dynamic::Relative(value as i64)));
                }
            }
            Slot::Absolute(value) => put(writes, at, &value.to_le_bytes())?,
            Slot::Import(sym) | Slot::ThreadImport(sym) => {
                put(writes, at, &[0; 8])?;
                let kinds = machine.kinds();
                let kind = if slot == Slot::Import(sym) { kinds.glob_dat } else { kinds.thread_offset };
                dynamics.push(Rela { offset: at, sym, kind, addend: 0 });
            }
        }
    }
    for &own in &plan.thread_own {
        let word = bald_elf_replace_tls::refill(machine, own).1;
        if own.made {
            put(writes, own.slot, &[0; 16][..if word.is_some() || !own.pair { 8 } else { 16 }])?;
        }
        if let Some((at, word)) = word {
            put(writes, at, &word.to_le_bytes())?;
        }
    }
    for &(at, slot) in &plan.stubs {
        put(writes, at, &machine.stub(at, slot)?)?;
    }
    for &(at, to) in &plan.thunks {
        put(writes, at, &machine.thunk(image.ibt, at, to)?)?;
    }
    for at in pads(image, machine, taken, &written) {
        put(writes, at, &kind(machine).pad())?;
    }
    for span in spans {
        let offset = span.area.offset + (span.start - span.area.vaddr);
        writes.put(offset, span.bytes);
    }
    Ok(Applied { dynamic: dynamics, unfolded })
}

/// A direct branch, which needs no landing pad where it goes.
fn branch(machine: Machine, bytes: &[u8], (kind, offset, _): (u32, u64, i64)) -> bool {
    let at = usize::try_from(offset).unwrap_or(usize::MAX);
    match machine {
        Machine::X86_64 => {
            let before = |back: usize| at.checked_sub(back).and_then(|at| bytes.get(at)).copied();
            kind == bald_elf_types::R_X86_64_PLT32
                || kind == bald_elf_types::R_X86_64_PC32
                    && (matches!(before(1), Some(0xe8 | 0xe9))
                        || before(2) == Some(0x0f) && before(1).is_some_and(|op| op & 0xf0 == 0x80))
        }
        Machine::Aarch64 => matches!(
            kind,
            bald_elf_types::R_AARCH64_CALL26
                | bald_elf_types::R_AARCH64_JUMP26
                | bald_elf_types::R_AARCH64_CONDBR19
                | bald_elf_types::R_AARCH64_TSTBR14
        ),
        Machine::Riscv64 => true,
    }
}

fn kind(machine: Machine) -> bald_code_rewrite::Kind {
    if machine == Machine::Aarch64 { bald_code_rewrite::Kind::Arm64 } else { bald_code_rewrite::Kind::X64 }
}

/// A link that rewrites landing pads (`-z rewrite-endbr`) leaves a no-op
/// where a function's address was not taken. Code a patch lays out may
/// take it now: the function's pad, where the image has the no-op in its
/// place, is written again. Both run as no-ops, so a function that began
/// with that no-op of its own loses nothing.
fn pads(image: &Image<'_>, machine: Machine, mut taken: Vec<u64>, written: &[(u64, u64)]) -> Vec<u64> {
    if taken.is_empty() || machine == Machine::Riscv64 {
        return Vec::new();
    }
    taken.sort_unstable();
    taken.dedup();
    let nop = kind(machine).nop();
    let code = |at: u64| {
        image.elf.segments.iter().any(|s| {
            s.kind == bald_elf_types::PT_LOAD
                && s.flags & bald_elf_types::PF_X != 0
                && s.vaddr <= at
                && at.saturating_add(4) <= s.vaddr.saturating_add(s.filesz)
        })
    };
    let holds_nop = |at: u64| {
        let offset = image.elf.offset_of(at);
        offset.and_then(|offset| bald_elf_replace_elf::span(image.elf.data, offset, 4)) == Some(&nop[..])
    };
    // (Code the patch lays out is its objects' own, pads and all.)
    let laid = |at: u64| written.iter().any(|&(start, size)| start <= at && at - start < size.max(1));
    taken.into_iter().filter(|&at| !laid(at) && code(at) && holds_nop(at)).collect()
}

/// The state record of changed object `k` as the plan placed it.
pub fn record(
    changed: &Changed<'_>,
    plan: &Plan,
    k: usize,
    debug: Vec<(Vec<u8>, u64, u64)>,
    stub_size: u64,
) -> bald_elf_replace_state::Object {
    let laid = &plan.objects[k];
    let object = &changed.object;
    // Thread-local zero-filled data is the template's, not the image's:
    // its addresses are other sections' too.
    let template = |i: usize| {
        let section = object.elf.sections[i];
        section.kind == SHT_NOBITS && section.flags & SHF_TLS != 0
    };
    let tls: Vec<(u64, u64)> = (0..object.elf.sections.len())
        .filter(|&i| template(i))
        .filter_map(|i| Some((laid.address[i]?, object.elf.sections[i].size)))
        .collect();
    let mut ranges: Vec<(u64, u64, bool)> = (0..object.elf.sections.len())
        .filter_map(|i| {
            let address = laid.address[i].filter(|_| laid.live[i])?;
            let section = object.elf.sections[i];
            // What other sections were folded into stayed, and is theirs:
            // the next patch would clear it as this object's.
            let held = changed.old.held.iter().any(|&(at, size)| at <= address && address - at < size.max(1));
            (section.flags & SHF_ALLOC != 0 && !template(i) && !held).then_some((
                address,
                section.size,
                section.flags & SHF_EXECINSTR != 0,
            ))
        })
        .collect();
    // An unchanged object keeps what it had, and has what the patch added.
    let present = changed.old.present.as_ref().map(|present| {
        ranges.extend_from_slice(&changed.old.ranges);
        let mut entries: Vec<(u64, u64)> = (present.iter())
            .map(|(&i, &address)| (i as u64, address))
            .chain((0..laid.live.len()).filter_map(|i| laid.address[i].filter(|_| laid.live[i]).map(|a| (i as u64, a))))
            .collect();
        entries.sort_unstable();
        entries
    });
    // A moved function's old slot holds its thunk: the object still owns it.
    // A name at an address folding made other sections' too owns nothing
    // there.
    // (An object of thousands of sections has as many names: the ranges
    // are not looked through for each.)
    let mut taken = bald_elf_replace_spans::Taken::default();
    ranges.iter().for_each(|&(start, size, _)| taken.push((start, size.max(1))));
    for pinned in plan.defined[k].values().filter(|pinned| !pinned.shared) {
        let thread_local = (tls.iter()).any(|&(at, size)| at <= pinned.address && pinned.address < at + size.max(1));
        if !taken.meets(pinned.address, 1) && !thread_local {
            ranges.push((pinned.address, pinned.room, pinned.function));
            taken.push((pinned.address, pinned.room.max(1)));
        }
    }
    // So are the stubs and slots the patch made for it.
    let (from, to) = (k.checked_sub(1).map_or((0, 0), |before| plan.owned[before]), plan.owned[k]);
    ranges.extend(plan.stubs[from.0..to.0].iter().map(|&(at, _)| (at, stub_size, true)));
    ranges.extend(plan.slots[from.1..to.1].iter().map(|&(at, _)| (at, 8, false)));
    let names = plan.defined[k]
        .iter()
        .map(|(name, pinned)| Name {
            name: name.clone(),
            address: pinned.address,
            room: pinned.room,
            function: pinned.function,
            weak: pinned.weak,
            shared: pinned.shared,
            visibility: pinned.visibility.unwrap_or(0),
            body: plan.thunks.iter().find(|&&(at, _)| at == pinned.address).map_or(pinned.address, |&(_, to)| to),
        })
        .collect();
    let (undefined, weak_undefined) = bald_elf_replace_state::undefined_names(
        object
            .symbols
            .iter()
            .enumerate()
            .filter(|(_, s)| {
                s.binding() != bald_elf_types::STB_LOCAL && s.shndx == u32::from(bald_elf_types::SHN_UNDEF)
            })
            .map(|(i, s)| (object.symbol_name(i), s.binding() == bald_elf_types::STB_WEAK)),
    );
    bald_elf_replace_state::Object {
        tls_shape: bald_elf_replace_tls::shape(object),
        tls_uses: plan.thread_uses.get(k).map_or_else(|| bald_elf_replace_tls::uses(Vec::new()), |uses| uses.0),
        tls_read: plan.thread_uses.get(k).map(|uses| uses.1.clone()).unwrap_or_default(),
        quiet: bald_elf_replace_quiet::signature(object.elf.data).map_or(0, |signature| signature.hash),
        placed: (laid.address.iter().enumerate())
            .filter_map(|(index, address)| Some((u32::try_from(index).ok()?, (*address)?)))
            .collect(),
        notes: bald_elf_replace_image::notes(&object.elf),
        key: changed.key.clone(),
        hash: changed.hash,
        ranges,
        tls,
        locals: object
            .symbols
            .iter()
            .enumerate()
            .filter_map(|(i, symbol)| {
                if !symbol.in_section() {
                    return None;
                }
                let base = laid.address.get(symbol.shndx as usize).copied().flatten()?;
                let name = object.symbol_name(i);
                (symbol.binding() == bald_elf_types::STB_LOCAL
                    || plan.defined[k].get(name).is_some_and(|p| p.address != base + symbol.value))
                .then(|| name.to_vec())
            })
            .collect(),
        names,
        undefined,
        weak_undefined,
        debug: if present.is_some() { changed.old.debug.clone() } else { debug },
        present,
        used: Vec::new(),
        spare: (object.symbols.iter().enumerate())
            .filter(|(_, s)| s.binding() != bald_elf_types::STB_LOCAL && s.in_section())
            .map(|(i, _)| object.symbol_name(i))
            .filter(|name| !plan.defined[k].contains_key(*name))
            .map(<[u8]>::to_vec)
            .collect(),
        gnu_calls: (!plan.gnu_calls[k].is_empty()).then(|| Box::new(plan.gnu_calls[k].clone())),
        owner: u32::MAX,
    }
}
