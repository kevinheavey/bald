mod bounds;
mod slots;
use bald_elf_replace_arch::Machine;
use bald_elf_replace_elf::Symbol;
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Areas, Old, Options, Plan, Slot};
use bald_elf_replace_reloc::{Context, Target, ThreadUse};
use bald_elf_types::{
    SHF_EXECINSTR, SHN_ABS, SHN_COMMON, SHN_UNDEF, STB_LOCAL, STB_WEAK, STT_FUNC, STT_GNU_IFUNC, STT_NOTYPE,
    STT_SECTION, STT_TLS,
};
use rustc_hash::{FxHashMap, FxHashSet};
use slots::{ImportNames as _, LinkedImports, LinkedSlot, UnverifiedSlot, slot_for, slots_held};
/// A successful resolution proposes call changes. Only the completed patch
/// accepts them, so every later refusal leaves the same session reusable.
pub fn resolve<'a>(
    par: &bald_par::Par,
    image: &Image<'_>,
    objects: &[(&Object<'_>, &Old)],
    areas: &mut Areas,
    options: &Options<'a>,
    pointed: &FxHashMap<Vec<u8>, u64>,
    plan: &mut Plan,
) -> Result<(Option<bald_elf_replace_state::calls::Changes<'a>>, Context), String> {
    let machine = image.machine.ok_or("the image's machine is not re-placed")?;
    let image_globals = std::mem::take(&mut plan.globals);
    let linked = slots::linked(image, areas);
    let (imports, validate) = LinkedImports::take(plan, objects, &linked);
    // Lazy slots hold the PLT entry until first call and cannot supply a function address.
    let now = |dynamic: &bald_elf_replace_image::Dynamic| {
        let flag = |tag: i64, bit: u64| dynamic.get(tag as u64).is_some_and(|(_, flags)| flags & bit != 0);
        dynamic.get(bald_elf_types::DT_BIND_NOW as u64).is_some()
            || flag(bald_elf_types::DT_FLAGS, bald_elf_types::DF_BIND_NOW)
            || flag(bald_elf_types::DT_FLAGS_1, bald_elf_types::DF_1_NOW)
    };
    let lazy: FxHashSet<u64> =
        imports.plt_slots().filter(|_| !image.dynamic.as_ref().is_some_and(now)).map(LinkedSlot::address).collect();
    // Existing protected exports and those added by this edit.
    let mut guarded: FxHashSet<&[u8]> = (image.dynsym.into_iter())
        .flat_map(|table| {
            image.elf.symbols(par, table).unwrap_or_default().into_iter().map(move |symbol| (table, symbol))
        })
        .filter(|(_, symbol)| symbol.shndx != u32::from(SHN_UNDEF) && symbol.visibility() == 3)
        .filter_map(|(table, symbol)| image.elf.symbol_name(table, symbol))
        .collect();
    // Other objects cannot infer protection from an undefined reference.
    for (object, _) in objects {
        let defines =
            |symbol: &Symbol| symbol.binding() != STB_LOCAL && symbol.in_section() && symbol.visibility() == 3;
        let added = (0..object.symbols.len()).filter(|&index| defines(&object.symbols[index]));
        guarded.extend(added.map(|index| object.symbol_name(index)));
    }
    let protected = |name: &[u8], symbol: Symbol| symbol.visibility() == 3 || guarded.contains(name);
    let image_globals = &image_globals;
    let context = Context {
        pie: image.pie,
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
    let (escaped_code, escaped_data) = (std::cell::OnceCell::new(), std::cell::OnceCell::new());
    let escapes = (&escaped_code, &escaped_data);
    if let Some(name) = bounds::exported_escape(options.exported_bounds, escapes, image, objects, plan) {
        let name = String::from_utf8_lossy(name);
        return Err(format!("the image exports {name}, which moved code or data would escape"));
    }
    let held = std::cell::OnceCell::new();
    // Index the first changed definition of each name once.
    let mut defined: FxHashMap<Vec<u8>, bald_elf_replace_plan::Pinned> = FxHashMap::default();
    for (name, pinned) in plan.defined.iter().flatten() {
        defined.entry(name.clone()).or_insert(*pinned);
    }
    let thread_local: FxHashSet<&[u8]> = (objects.iter())
        .flat_map(|(object, _)| (0..object.symbols.len()).map(move |i| (object, i)))
        .filter(|(object, i)| object.symbols[*i].kind() == STT_TLS && object.symbols[*i].in_section())
        .map(|(object, i)| object.symbol_name(i))
        .collect();
    // Where the jump at a moved function's old address goes.
    let bodies: FxHashMap<u64, u64> =
        if machine.calls_bodies() { plan.thunks.iter().copied().collect() } else { FxHashMap::default() };
    // GNU uses loader-filled slots for exported TLS wherever possible.
    let call_metadata =
        !options.lld && image.pie && options.shared.is_none() && image.symtab.is_some() && !options.call_all_fixed;
    let mut calls_changed = false;
    let mut call_deltas = Vec::new();
    // Track first calls that require localization.
    let mut called: FxHashMap<(u32, u64, u64), Vec<u8>> = FxHashMap::default();
    let identity = |name: &[u8]| {
        (
            name.len() as u32,
            bald_input_name::name_bytes_hash(name),
            bald_input_name::name_confirm(options.name_keys, name),
        )
    };
    let exported = if options.lld || !machine.exported_thread_slots() || !loaded(image, options) {
        FxHashMap::default()
    } else {
        exported_thread_locals(par, image, objects, machine)
    };
    // Older GNU links delegated protected addresses to the loader (PR 33260).
    // If a changed object drops the last use or adds a new one, relink in full.
    let mut loader_given = false;
    if let (false, Some(_), Some(table)) = (options.lld, &options.shared, image.dynsym) {
        let strings = image.elf.bytes(image.elf.sections[table].link as usize).unwrap_or_default();
        let symbols = image.elf.bytes(table).unwrap_or_default();
        // (Each bound entry's symbol alone is read: a library has a hundred thousand.)
        let given = |rela: &bald_elf_replace_elf::Rela| {
            let symbol = Symbol::read(symbols, rela.sym as usize * bald_elf_replace_elf::SYMBOL_SIZE)?;
            let protected = rela.sym != 0 && symbol.in_section() && symbol.visibility() == 3;
            bald_elf_replace_elf::string(strings, symbol.name).filter(|_| protected).map(identity)
        };
        let kinds = machine.kinds();
        let bound = (image.dynamic_relocations(par).iter())
            .filter(|rela| [kinds.symbolic, kinds.glob_dat].contains(&rela.kind));
        let given: FxHashSet<(u32, u64, u64)> = bound.filter_map(given).collect();
        loader_given = !given.is_empty();
        let took = |old: &Old| old.present.is_none() && old.addressed.iter().any(|name| given.contains(name));
        if !given.is_empty() && objects.iter().any(|(_, old)| took(old)) {
            return Err("an edited object took the address of a protected export, which the loader gave".into());
        }
    }
    // The slots a shared library's link made for its thread-local accesses.
    let thread_slots = std::cell::OnceCell::new();
    let mut refills = bald_elf_replace_tls::Refills::default();
    let named = std::cell::OnceCell::new();
    plan.thread_uses.clear();
    for (k, (object, old)) in objects.iter().enumerate() {
        let mut thread_uses = Vec::new();
        let mut calls = if old.present.is_some() { old.gnu_calls.clone() } else { Vec::new() };
        // Patch slots and stubs expire with their owning object.
        let mut stubs: FxHashMap<Vec<u8>, u64> = FxHashMap::default();
        let mut slots = FxHashMap::default();
        let mut targets: Vec<Option<Target>> = vec![None; object.symbols.len()];
        // The slots of the image's indirect functions it names.
        let mut indirect: FxHashMap<usize, u64> = FxHashMap::default();
        let laid = &plan.objects[k];
        let mut used: Vec<(usize, Vec<bald_elf_replace_elf::Rela>)> = (0..object.elf.sections.len())
            .filter(|&i| laid.live[i])
            .map(|i| (i, object.applied_relocations_of(par, i, image.tls_calls)))
            .collect();
        if let Some(section) = &laid.eh
            && let Some(eh) = &section.selected
        {
            used.push((section.index, eh.relocations.clone()));
        }
        for (_, relocations) in &used {
            for rela in relocations {
                let index = rela.sym as usize;
                if targets.get(index).is_some_and(Option::is_some) {
                    continue;
                }
                // RISC-V padding relocations have no symbol.
                if index == 0 && machine.marks_padding() {
                    targets[0] = Some(Target { absolute: true, ..Target::default() });
                    continue;
                }
                let symbol = *object.symbols.get(index).ok_or("a relocation names no symbol")?;
                let names = Bindings { changed: &defined, globals: image_globals, imports: &imports };
                let name = object.symbol_name(index);
                // A full link reports a thread-local name used as an ordinary
                // one, or an ordinary one used as thread-local.
                let provider = match defined.contains_key(name) {
                    true => Some(thread_local.contains(name)),
                    false => (image_globals.get(name).copied())
                        .or_else(|| imports.get(name).and_then(|import| dynamic_symbol(image, import.index())))
                        .map(|provider| provider.kind() == STT_TLS),
                };
                if symbol.binding() != STB_LOCAL
                    && provider.is_some_and(|thread_local| thread_local != (symbol.kind() == STT_TLS))
                {
                    let name = String::from_utf8_lossy(name);
                    return Err(format!("{name} is thread-local in its definition or its use, not in both"));
                }
                // The object's own definition of the name is no bound.
                if bald_elf_reserved_symbols::TEXT_ENDS.contains(&name)
                    && !defined.contains_key(name)
                    && image_globals.get(name).is_some_and(|global| global.kind() == STT_NOTYPE)
                    && *escaped_code.get_or_init(|| bounds::escaped_code(image, objects, plan))
                {
                    let name = String::from_utf8_lossy(name);
                    return Err(format!("{name} cannot describe re-placed code outside the original text range"));
                }
                let resolver = (image_globals.get(name))
                    .filter(|global| global.kind() == STT_GNU_IFUNC && symbol.shndx == u32::from(SHN_UNDEF))
                    .filter(|_| !defined.contains_key(name) && imports.preemptible(name).is_none());
                if let Some(slot) = resolver.and_then(|global| indirect_slot(par, image, global.value)) {
                    indirect.insert(index, slot);
                    targets[index] = Some(Target::default());
                    continue;
                }
                let mut target = names
                    .target(symbol, name, &laid.address, &|| {
                        *escaped_data.get_or_init(|| bounds::escaped(image, objects, plan))
                    })
                    .map_err(|error| error.describe(name))?;
                target.got = target.got.filter(|slot| !lazy.contains(slot));
                // Bind local calls to the moved body.
                let own = || plan.defined[k].get(object.symbol_name(index));
                if !bodies.is_empty() && target.import.is_none() && object.symbols[index].binding() != STB_LOCAL {
                    target.body = own().and_then(|pinned| bodies.get(&pinned.address)).copied();
                }
                if target.function && target.import.is_none() && !pointed.is_empty() {
                    target.pointer = pointed.get(name).copied();
                }
                *targets.get_mut(index).ok_or("a relocation names no symbol")? = Some(target);
            }
        }
        // Direct calls use stubs. Unrelaxable GOT loads need slots.
        for (section, relocations) in &used {
            let bytes = object.elf.bytes(*section).ok_or("a section is malformed")?;
            let executable = object.elf.sections[*section].flags & SHF_EXECINSTR != 0;
            for rela in relocations {
                let index = rela.sym as usize;
                let name = object.symbol_name(index).to_vec();
                let Some(target) = targets[index].as_mut() else {
                    continue;
                };
                let thread_local = object.symbols[index].kind() == STT_TLS;
                if options.lld && thread_local && !machine.is_thread_local(rela.kind) && object.allocated(*section) {
                    let name = String::from_utf8_lossy(&name);
                    return Err(format!("an ordinary reference to the thread-local {name} holds its offset"));
                }
                // Shared TLS accesses reuse loader-filled slots from the full link.
                // Missing slots indicate new access patterns.
                if let (Some(kind), true) = (machine.thread_use(rela.kind), options.shared.is_some()) {
                    let made = thread_slots.get_or_init(|| bald_elf_replace_tls::slots(par, image, &linked));
                    let global = object.symbols[index].binding() != STB_LOCAL;
                    // Locate the variable in the original or newly laid out TLS block.
                    let own = context.thread_pointer.filter(|_| target.import.is_none() && !target.weak_undefined);
                    let at = own.and_then(|start| target.address.checked_sub(start));
                    let bound = global && made.named.contains(name.as_slice()) && kind != ThreadUse::LocalDynamic;
                    let slot = if plan.template.is_none() || bound || kind == ThreadUse::LocalExec {
                        made.of(kind, global.then_some(name.as_slice()), at)
                    } else {
                        // (Room for one the link made none for is the patch's.)
                        let area = if areas.relro.end() != 0 { &mut areas.relro } else { &mut areas.data };
                        bald_elf_replace_tls::Refill::for_access(kind, at)
                            .map(|request| refills.take(made, request, |bytes| area.take(bytes, 8)))
                            .transpose()?
                    };
                    // (One name read two ways has a slot of each kind.)
                    let Some(slot) = slot.filter(|&slot| target.got.is_none_or(|got| got == slot)) else {
                        let name = String::from_utf8_lossy(&name);
                        return Err(format!("the link made no slot for this access to the thread-local {name}"));
                    };
                    target.got = Some(slot);
                    plan.thread_slots.insert(slot);
                    thread_uses.push(bald_elf_replace_tls::used(kind, global.then(|| identity(&name)), rela.sym));
                    continue;
                }
                if call_metadata
                    && object.allocated(*section)
                    && object.symbols[index].binding() != STB_LOCAL
                    && machine.gnu_localizing_call(rela.kind)
                    && (target.gnu_hidden
                        || target.gnu_localized && options.hidden_call_targets.proof().contains(&identity(&name)))
                    && !options.fixed_local.contains(name.as_slice())
                {
                    calls.push(identity(&name));
                    called.entry(identity(&name)).or_insert_with(|| name.clone());
                }
                // A new protected address requires a full link under the older loader policy.
                let guarded = loader_given && target.import.is_none();
                if guarded && machine.takes_address(rela.kind) && protected(&name, object.symbols[index]) {
                    let name = String::from_utf8_lossy(&name);
                    return Err(format!("a full link has the loader give the address of {name}, a protected export"));
                }
                // A call goes through the slot startup fills. An address must
                // be the one all other code has for the function.
                if let Some(&slot) = indirect.get(&index) {
                    if !machine.calls(rela.kind, executable, bytes, rela.offset)? {
                        return Err("the address of an image indirect function needs a full link".into());
                    }
                    target.address = match stubs.get(&name) {
                        Some(&stub) => stub,
                        None => {
                            let at = areas.code.take(machine.stub_size(), 8)?;
                            plan.stubs.push((at, slot));
                            stubs.insert(name, at);
                            at
                        }
                    };
                    continue;
                }
                let import = target.import.and_then(|_| imports.get(&name).or_else(|| imports.preemptible(&name)));
                if import.is_some() && options.shared.is_some() && machine.binds_directly(rela.kind) {
                    return Err("a direct call of a function the loader binds is one a full link refuses".into());
                }
                if let Some(import) = import
                    && machine.calls(rela.kind, executable, bytes, rela.offset)?
                {
                    if let Some(address) = import.plt() {
                        target.address = address;
                        continue;
                    }
                    let stub = match stubs.get(&name) {
                        Some(&stub) => stub,
                        None if machine.publishes_entries(options.lld, image.pie) && options.shared.is_none() => {
                            return Err("a call to an import without a procedure linkage entry needs the one a \
                                    full link publishes"
                                .into());
                        }
                        None => {
                            let slot = match import.call_slot() {
                                Some(slot) => slot.address(),
                                None => {
                                    slot_for(&mut slots, &name, areas, plan, Slot::Import(import.index()))?.address()
                                }
                            };
                            let at = areas.code.take(machine.stub_size(), 8)?;
                            plan.stubs.push((at, slot));
                            stubs.insert(name.clone(), at);
                            at
                        }
                    };
                    target.address = stub;
                    continue;
                }
                // The loader fills the imported TLS offset.
                if let Some(import) = import
                    && machine.initial_exec(rela.kind)
                {
                    let key = [name.as_slice(), b"@tpoff"].concat();
                    target.got = Some(match import.thread_slot() {
                        Some(slot) => slot.address(),
                        None => slot_for(&mut slots, &key, areas, plan, Slot::ThreadImport(import.index()))?.address(),
                    });
                    continue;
                }
                if import.is_none()
                    && machine.exported_thread_slots()
                    && object.symbols[index].binding() != STB_LOCAL
                    && (machine.initial_exec(rela.kind) || machine.general_dynamic(rela.kind))
                {
                    let added = options.exports.is_some_and(|added| added.contains(&name));
                    let known = exported.get(&name).copied();
                    if (added || known.is_some()) && !machine.initial_exec(rela.kind) {
                        return Err("a general-dynamic access to an exported thread-local needs a full link".into());
                    }
                    if added && known.is_none() {
                        return Err("a new exported thread-local read through the GOT needs a full link".into());
                    }
                    if let Some((sym, slot)) = known {
                        let key = [name.as_slice(), b"@tpoff"].concat();
                        target.got = Some(match slot.and_then(&validate) {
                            Some(slot) => {
                                plan.thread_slots.insert(slot.address());
                                slot.address()
                            }
                            _ => slot_for(&mut slots, &key, areas, plan, Slot::ThreadImport(sym))?.address(),
                        });
                        continue;
                    }
                }
                // Unrelaxed initial-exec accesses need a slot even for local TLS.
                if import.is_none() && machine.initial_exec_slots() && machine.initial_exec(rela.kind) {
                    if target.weak_undefined {
                        return Err("a thread-local access to an undefined weak name needs a full link".into());
                    }
                    let pointer = context.thread_pointer.ok_or("a thread-local access in an image without TLS")?;
                    let key = format!("{k}:{index}@tpoff").into_bytes();
                    let offset = Slot::Absolute(target.address.wrapping_sub(pointer));
                    target.got = Some(slot_for(&mut slots, &key, areas, plan, offset)?.address());
                    continue;
                }
                if target.got.is_none()
                    && machine.needs_got(
                        rela.kind,
                        bytes,
                        rela.offset,
                        rela.addend,
                        &target.referred(|| machine.only_calls(rela.kind, executable, bytes, rela.offset)),
                        executable,
                        &context,
                    )
                {
                    let value = match import {
                        Some(import) => Slot::Import(import.index()),
                        None if target.weak_undefined => Slot::Absolute(0),
                        None if target.absolute => Slot::Absolute(target.address),
                        None => Slot::Address(target.pointer.unwrap_or(target.address)),
                    };
                    let key = if object.symbols[index].binding() == STB_LOCAL {
                        format!("{k}:{index}").into_bytes()
                    } else {
                        name.clone()
                    };
                    // The image's own slot for the address serves as well.
                    let own = match value {
                        Slot::Address(address) => {
                            let held: &Vec<(u64, LinkedSlot)> = held.get_or_init(|| slots_held(par, image, areas.room));
                            let first = held.partition_point(|&(held, _)| held < address);
                            held.get(first).filter(|&&(held, _)| held == address).map(|(_, slot)| slot)
                        }
                        Slot::Absolute(_) | Slot::Import(_) | Slot::ThreadImport(_) => None,
                    };
                    target.got = Some(match own {
                        Some(&slot) => slot.address(),
                        None => slot_for(&mut slots, &key, areas, plan, value)?.address(),
                    });
                }
            }
        }
        // A different set of TLS slots requires a full link.
        let none = || bald_elf_replace_tls::uses(Vec::new());
        let now = bald_elf_replace_tls::uses(thread_uses.clone());
        let was = old.tls_uses.unwrap_or_else(none);
        // An object may add reads but cannot drop the last use of a slot (see kept).
        let kept = |read: &Vec<bald_elf_replace_tls::Used>| {
            let made = thread_slots.get_or_init(|| bald_elf_replace_tls::slots(par, image, &linked));
            let named = named.get_or_init(|| made.named.iter().map(|name| identity(name)).collect());
            bald_elf_replace_tls::kept(read, &thread_uses, plan.template.map(|_| named))
        };
        if options.shared.is_some() && was != now && !old.tls_read.as_ref().is_some_and(kept) {
            return Err("an edit changes which thread-locals a shared library's code reads through the loader".into());
        }
        plan.thread_uses.push((if options.shared.is_some() { now } else { was }, thread_uses));
        calls.sort_unstable();
        calls.dedup();
        if call_metadata && old.gnu_calls != calls {
            calls_changed = true;
            call_deltas
                .extend(old.gnu_calls.iter().filter(|key| calls.binary_search(key).is_err()).map(|&key| (key, -1)));
            call_deltas
                .extend(calls.iter().filter(|key| old.gnu_calls.binary_search(key).is_err()).map(|&key| (key, 1)));
        }
        plan.gnu_calls.push(calls);
        plan.objects[k].targets = targets;
        plan.owned.push((plan.stubs.len(), plan.slots.len()));
    }
    imports.restore_preemptible(plan);
    let (deltas, turned) = options.hidden_call_targets.changes(&call_deltas)?;
    // Localize new hidden calls only when this patch also rewrites the definition.
    for first in deltas.first_calls() {
        let Some(name) = called.get(&first) else { continue };
        if !plan.defined.iter().any(|defined| defined.contains_key(name)) {
            return Err("a first call to a hidden GNU PIE target needs a full link".into());
        }
        plan.gnu_called.push((name.clone(), true));
    }
    // Restore global hidden visibility when the last caller disappears.
    if !turned.is_empty() {
        let mut named: FxHashMap<(u32, u64, u64), Vec<u8>> = FxHashMap::default();
        if turned.iter().any(|(source, _)| !called.contains_key(source)) {
            let wanted: FxHashSet<(u32, u64, u64)> = turned.iter().map(|&(source, _)| source).collect();
            let table = image.symtab.ok_or("the image has no symbol table")?;
            // Match on the full key only at lengths that can occur. Keep the
            // first symbol for each key in the original table order.
            use rayon::iter::ParallelIterator as _;
            let lengths: FxHashSet<_> = wanted.iter().map(|k| k.0).collect();
            let matches = |symbol: &Symbol| {
                if !symbol.in_section() {
                    return None;
                }
                let name = image.elf.symbol_name(table, *symbol).unwrap_or_default();
                if !lengths.contains(&(name.len() as u32)) {
                    return None;
                }
                let key = identity(name);
                wanted.contains(&key).then_some((key, name))
            };
            let symbols = image.symbols(par).ok_or("the image's symbols are malformed")?;
            let found: Vec<_> = if symbols.len() < 1 << 16 {
                symbols.iter().filter_map(matches).collect()
            } else {
                par.iter(symbols).filter_map(matches).collect()
            };
            for (key, name) in found {
                named.entry(key).or_insert_with(|| name.to_vec());
            }
        }
        for (source, now) in turned {
            let name = called.get(&source).or_else(|| named.get(&source));
            let name = name.ok_or("changed calls to a hidden GNU PIE target need a full link")?;
            plan.gnu_called.push((name.clone(), now));
        }
    }
    if options.shared.is_some() && plan.template.is_some() {
        plan.thread_own = refills.done(thread_slots.get_or_init(|| bald_elf_replace_tls::slots(par, image, &linked)));
    }
    Ok((calls_changed.then_some(deltas), context))
}
/// The slot startup fills with what the indirect function whose resolver is
/// at `resolver` turns out to be.
fn indirect_slot(par: &bald_par::Par, image: &Image<'_>, resolver: u64) -> Option<u64> {
    let slots = image.indirect(par);
    let at = slots.partition_point(|&(address, _)| address < resolver);
    slots.get(at).filter(|&&(address, _)| address == resolver).map(|&(_, slot)| slot)
}
/// Whether a loader binds the image. A static PIE that exports names relocates
/// itself, before it has thread-locals: its link reads them by constants.
fn loaded(image: &Image<'_>, options: &Options<'_>) -> bool {
    options.shared.is_some()
        || image.elf.segments.iter().any(|segment| segment.kind == bald_elf_types::PT_INTERP)
        || image.dynamic.as_ref().is_some_and(|dynamic| dynamic.get(bald_elf_types::DT_NEEDED as u64).is_some())
}
/// Exported TLS names with their dynamic symbol index and possible offset slot.
fn exported_thread_locals(
    par: &bald_par::Par,
    image: &Image<'_>,
    objects: &[(&Object<'_>, &Old)],
    machine: Machine,
) -> FxHashMap<Vec<u8>, (u32, Option<UnverifiedSlot>)> {
    let mut found = FxHashMap::default();
    let Some(symbols) = image.dynsym.and_then(|table| Some((table, image.elf.symbols(par, table)?))) else {
        return found;
    };
    // Classify TLS by the edit's accesses, regardless of the previous image.
    let mut named: rustc_hash::FxHashSet<&[u8]> = rustc_hash::FxHashSet::default();
    for (object, _) in objects {
        for i in 0..object.elf.sections.len() {
            for rela in object.relocations_of(par, i) {
                if machine.initial_exec(rela.kind) || machine.general_dynamic(rela.kind) {
                    named.insert(object.symbol_name(rela.sym as usize));
                }
            }
        }
    }
    let mut by_index = FxHashMap::default();
    for (index, symbol) in symbols.1.iter().enumerate().filter(|_| !named.is_empty()) {
        if symbol.shndx != u32::from(SHN_UNDEF) {
            let name = image.elf.symbol_name(symbols.0, *symbol).unwrap_or_default();
            if named.contains(name) {
                by_index.insert(index as u32, name.to_vec());
                found.insert(name.to_vec(), (index as u32, None));
            }
        }
    }
    for rela in image.dynamic_relocations(par).iter().filter(|r| r.kind == machine.kinds().thread_offset) {
        if let Some(entry) = by_index.get(&rela.sym).and_then(|name| found.get_mut(name)) {
            entry.1 = Some(UnverifiedSlot(rela.offset));
        }
    }
    found
}
/// The `.dynsym` entry at `index`.
fn dynamic_symbol(image: &Image<'_>, index: u32) -> Option<Symbol> {
    Symbol::read(image.elf.bytes(image.dynsym?)?, index as usize * bald_elf_replace_elf::SYMBOL_SIZE)
}
#[derive(Debug)]
enum TargetError {
    Unsupported(&'static str),
    Dropped,
    Bounds,
    Missing,
}
impl TargetError {
    #[cold]
    fn describe(self, name: &[u8]) -> String {
        let name = || String::from_utf8_lossy(name);
        match self {
            Self::Unsupported(reason) => reason.into(),
            Self::Dropped => format!("a live reference to {} is to a section the patch drops", name()),
            Self::Bounds => format!("{} cannot describe re-placed data outside the original data/BSS ranges", name()),
            Self::Missing => format!("{} would need a new definition or import", name()),
        }
    }
}
/// Name lookup used by the relocation resolver. The Lean proof of
/// `Bindings::target` holds for every table, so it needs no hash table.
trait Names<T> {
    fn named(&self, name: &[u8]) -> Option<&T>;
}
impl<T> Names<T> for FxHashMap<Vec<u8>, T> {
    #[inline]
    fn named(&self, name: &[u8]) -> Option<&T> {
        self.get(name)
    }
}
/// Link-time bindings visible to one object's relocation.
struct Bindings<'a, C, G, I> {
    changed: &'a C,
    globals: &'a G,
    imports: &'a I,
}
impl<C: Names<bald_elf_replace_plan::Pinned>, G: Names<Symbol>, I: slots::ImportNames> Bindings<'_, C, G, I> {
    fn target(
        &self,
        symbol: Symbol,
        name: &[u8],
        addresses: &[Option<u64>],
        escaped_data: &impl Fn() -> bool,
    ) -> Result<Target, TargetError> {
        let defined = |address: u64, size: u64| Target {
            address,
            size,
            relaxable: symbol.kind() != STT_GNU_IFUNC,
            gnu_hidden: matches!(symbol.visibility(), 1 | 2),
            ..Target::default()
        };
        if symbol.shndx == u32::from(SHN_ABS) {
            return Ok(Target { absolute: true, ..defined(symbol.value, symbol.size) });
        }
        if symbol.shndx == u32::from(SHN_COMMON) {
            return Err(TargetError::Unsupported("a changed object has common symbols"));
        }
        if symbol.kind() == STT_GNU_IFUNC {
            return Err(TargetError::Unsupported("a changed object uses an indirect function"));
        }
        if symbol.binding() == STB_LOCAL || symbol.kind() == STT_SECTION {
            let section = symbol.shndx as usize;
            let address = addresses.get(section).copied().flatten().ok_or(TargetError::Dropped)?;
            return Ok(defined(address + symbol.value, symbol.size));
        }
        // The loader binds shared exports. Their own addresses describe the definitions.
        if let Some(import) = self.imports.preemptible(name) {
            let own = self.changed.named(name).map(|pinned| pinned.address);
            return Ok(Target {
                address: own.unwrap_or(import.address()),
                got: import.address_slot().map(LinkedSlot::address),
                import: Some(import.index()),
                ..Target::default()
            });
        }
        // A global: the changed objects' own definitions first, then the image's.
        if let Some(pinned) = self.changed.named(name) {
            return Ok(Target {
                gnu_hidden: matches!(pinned.visibility, Some(1 | 2))
                    || self.globals.named(name).is_some_and(|symbol| matches!(symbol.visibility(), 1 | 2)),
                gnu_localized: self.globals.named(name).is_some_and(|symbol| symbol.binding() == STB_LOCAL),
                function: pinned.function,
                ..defined(pinned.address, pinned.size)
            });
        }
        if let Some(global) = self.globals.named(name) {
            if bounds::data_bound(name) && escaped_data() {
                return Err(TargetError::Bounds);
            }
            if global.kind() == STT_GNU_IFUNC {
                return Err(TargetError::Unsupported("an image indirect function needs a full link"));
            }
            return Ok(Target {
                absolute: global.shndx == u32::from(SHN_ABS),
                gnu_hidden: matches!(global.visibility(), 1 | 2),
                gnu_localized: global.binding() == STB_LOCAL,
                function: global.kind() == STT_FUNC,
                ..defined(global.value, global.size)
            });
        }
        if let Some(import) = self.imports.get(name) {
            return Ok(Target {
                address: import.address(),
                got: import.address_slot().map(LinkedSlot::address),
                import: Some(import.index()),
                canonical: Some(import.address()).filter(|&address| address != 0),
                ..Target::default()
            });
        }
        if symbol.binding() == STB_WEAK
            && symbol.shndx == u32::from(SHN_UNDEF)
            && !bald_elf_reserved_symbols::may_define(name)
        {
            return Ok(Target { weak_undefined: true, ..Target::default() });
        }
        Err(TargetError::Missing)
    }
}
