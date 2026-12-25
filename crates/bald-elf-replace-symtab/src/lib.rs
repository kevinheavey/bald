#![forbid(unsafe_code)]

//! `.symtab` after a re-placing patch: the changed objects' old entries
//! replaced by their current ones, locals before globals.

mod definition;
mod jumps;
mod locals;
mod retained;

use bald_elf_replace_elf::{STV_DEFAULT, Symbol, string};
use bald_elf_replace_filter::Filter;
use bald_elf_replace_headers::{self as headers, Symbols};
use bald_elf_replace_image::Image;
use bald_elf_replace_object::Object;
use bald_elf_replace_plan::{Old, Plan, replaced};
use bald_elf_replace_state::State;
use bald_elf_types::{STB_LOCAL, STT_FILE, STT_FUNC, STT_SECTION, STT_TLS};
use rayon::prelude::{IndexedParallelIterator as _, ParallelIterator as _};

/// What a patch changes in how the image binds names beyond its objects'
/// own definitions, which `.symtab` shows as a full link does.
pub struct Bindings<'a> {
    /// Weak bindings whose readers were adopted, and whether the new
    /// selection supplies their provider. Their undefined declaration has
    /// default visibility, zero size and type NOTYPE.
    pub rebound: Option<&'a rustc_hash::FxHashMap<&'a [u8], bald_elf_replace_plan::WeakBinding>>,
    pub hidden: Hidden,
    /// `--discard-all`: the link lists no input's locals, and nor does
    /// the patch.
    pub discard_locals: bool,
    /// Hidden names whose callers the patch has come from none (`true`):
    /// a GNU link writes them local, with their visibility cleared as it
    /// writes a local's; or to none, global and hidden again.
    pub called: &'a [(Vec<u8>, bool)],
    /// Hidden names a dynamic list asks for, which GNU links make local.
    pub localized: &'a rustc_hash::FxHashSet<Vec<u8>>,
    /// Names a version script makes local, whatever their visibility.
    pub scripted: &'a rustc_hash::FxHashSet<Vec<u8>>,
    pub imports: &'a [bald_elf_replace_dynsym::imports::NewImport],
    pub unimported: &'a [Vec<u8>],
}

/// How the image's link writes a hidden global definition in `.symtab`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Hidden {
    /// Global, as GNU links leave it.
    #[default]
    Global,
    /// Local and still hidden, as LLD writes it.
    Local,
    /// Local with its visibility cleared, as GNU links that export
    /// dynamically write it.
    LocalDefault,
}

/// A hidden GNU PIE definition moves between the local and global
/// parts of the table when it gains its first call or loses its last.
/// Remove matching rows together and append in the order of the calls.
fn rebind(
    strings: &[u8],
    locals: &mut Vec<Symbol>,
    globals: &mut Vec<Symbol>,
    mut changes: &[(Vec<u8>, bool)],
) -> Result<(), String> {
    while !changes.is_empty() {
        let mut wanted = rustc_hash::FxHashMap::default();
        for (i, (name, _)) in changes.iter().enumerate() {
            // A second change of the same name needs to see the result
            // of the first. Distinct names commute until the append.
            let std::collections::hash_map::Entry::Vacant(slot) = wanted.entry(name.as_slice()) else { break };
            slot.insert(i);
        }
        let (batch, rest) = changes.split_at(wanted.len());
        let longest = batch.iter().map(|(name, _)| name.len()).max().unwrap_or_default();
        let mut moved = vec![None; batch.len()];
        let mut ambiguous = batch.len();
        for (now, rows) in [(false, &mut *locals), (true, &mut *globals)] {
            if !batch.iter().any(|&(_, to_local)| to_local == now) {
                continue;
            }
            rows.retain(|symbol| {
                if !symbol.in_section() {
                    return true;
                }
                let name = string(strings, symbol.name).filter(|n| n.len() <= longest);
                let Some(&i) = name.and_then(|n| wanted.get(n)) else { return true };
                if batch[i].1 != now {
                    return true;
                }
                if moved[i].replace(*symbol).is_some() {
                    ambiguous = ambiguous.min(i);
                }
                false
            });
        }
        if let Some((name, _)) = batch.get(ambiguous) {
            return Err(format!("{} has several entries to bind anew", String::from_utf8_lossy(name)));
        }
        for ((_, now), entry) in batch.iter().zip(moved) {
            let Some(mut entry) = entry else { continue };
            let binding = if *now { STB_LOCAL } else { bald_elf_types::STB_GLOBAL };
            entry.info = (binding << 4) | entry.kind();
            entry.other = if *now { entry.other & !3 } else { (entry.other & !3) | 2 };
            let to = if *now { &mut *locals } else { &mut *globals };
            to.push(entry);
        }
        changes = rest;
    }
    Ok(())
}

/// Drop the changed objects' names for constants merged with other objects'
/// and for empty sections: no range tells whose they are. Another object can
/// name the same address alike, so each name goes once for each object that
/// had it. In a section that stays folded into another's it keeps its entry,
/// as the patch lays nothing out there.
fn retire_outside(strings: &[u8], locals: &mut Vec<Symbol>, objects: &[(&Object<'_>, &Old)], plan: &Plan) {
    let mut outside: rustc_hash::FxHashMap<u64, Vec<&[u8]>> = rustc_hash::FxHashMap::default();
    for (name, address) in objects.iter().flat_map(|(_, old)| &old.outside) {
        outside.entry(*address).or_default().push(name);
    }
    for ((object, _), laid) in objects.iter().zip(&plan.objects).filter(|(_, laid)| !laid.verify.is_empty()) {
        for (i, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| symbol.binding() == STB_LOCAL) {
            let section = symbol.shndx as usize;
            let base = laid.address.get(section).copied().flatten().filter(|_| laid.verify.contains(&section));
            if let Some(names) = base.and_then(|base| outside.get_mut(&(base + symbol.value)))
                && let Some(at) = names.iter().position(|name| *name == object.symbol_name(i))
            {
                names.swap_remove(at);
            }
        }
    }
    if outside.is_empty() {
        return;
    }
    // Every local of the image is asked about, and few are at such a place.
    let addresses = Filter::new(outside.keys().copied());
    locals.retain(|symbol| {
        if !addresses.may_hold(symbol.value)
            || !symbol.in_section()
            || matches!(symbol.kind(), STT_FILE | STT_SECTION | STT_TLS)
        {
            return true;
        }
        let Some(names) = outside.get_mut(&symbol.value) else { return true };
        let name = string(strings, symbol.name).unwrap_or_default();
        let Some(at) = names.iter().position(|outside| *outside == name) else { return true };
        names.swap_remove(at);
        false
    });
}

pub fn rewrite(
    par: &bald_par::Par,
    image: &Image<'_>,
    state: &State,
    objects: &[(&Object<'_>, &Old)],
    plan: &Plan,
    bindings: &Bindings<'_>,
) -> Result<Symbols, String> {
    let table = image.symtab.ok_or("the image has no symbol table")?;
    let section = image.elf.sections[table];
    let old = image.symbols(par).ok_or("the image's symbols are malformed")?;
    let strings = image
        .elf
        .bytes(usize::try_from(section.link).map_err(|_| "bad .strtab")?)
        .ok_or("the image's .strtab is malformed")?;
    // The image's names stay where they are, in memory and (while the
    // table has room) in the file: a debug image has hundreds of MB of them.
    // Only the changed objects' are added.
    let mut added: Vec<u8> = Vec::new();
    let first_global = usize::try_from(section.info).map_err(|_| "bad .symtab")?;
    let replaced_spans = replaced::<false>(objects);
    let in_old = |address: u64| replaced_spans.contains(address);
    // What an empty section names has an address in no range.
    let empty: rustc_hash::FxHashSet<(&[u8], u64)> = (objects.iter())
        .filter(|(_, old)| old.present.is_none())
        .flat_map(|(_, old)| old.globals.iter().filter(|(_, pin)| !pin.shared && !in_old(pin.address)))
        .map(|(name, pin)| (name.as_slice(), pin.address))
        .collect();
    // What other sections were folded into stays where it is, and is no
    // range of its object's. An unchanged object laid out again names it
    // there once more, and the name it had would be a second: that one
    // goes. (Not the name of a changed object's, which the patch lays out
    // elsewhere or not at all: its entry there is the only one. Nor a
    // local's, which other objects can have there too: `retire_outside`.)
    let mut again: rustc_hash::FxHashSet<(&[u8], u64)> = rustc_hash::FxHashSet::default();
    for (k, (object, old)) in objects.iter().enumerate().filter(|(_, (_, old))| !old.held.is_empty()) {
        let laid = &plan.objects[k];
        let held = |at: u64| old.held.iter().any(|&(start, size)| start <= at && at - start < size.max(1));
        let global = |symbol: &Symbol| symbol.in_section() && symbol.binding() != STB_LOCAL;
        for (i, symbol) in object.symbols.iter().enumerate().filter(|(_, symbol)| global(symbol)) {
            let section = symbol.shndx as usize;
            let base = laid.address.get(section).copied().flatten().filter(|_| laid.live[section]);
            if let Some(at) = base.map(|base| base + symbol.value).filter(|&at| held(at)) {
                again.insert((object.symbol_name(i), at));
            }
        }
    }
    let globals: rustc_hash::FxHashSet<&[u8]> =
        objects.iter().flat_map(|(_, old)| old.globals.keys().map(Vec::as_slice)).collect();
    let locals: rustc_hash::FxHashSet<&[u8]> =
        objects.iter().flat_map(|(_, old)| old.locals.iter().map(Vec::as_slice)).collect();
    // A definition at an address folding made other sections' too: its
    // entry there goes when the patch lays it out elsewhere, or drops it.
    let shared: rustc_hash::FxHashMap<&[u8], u64> = (objects.iter())
        .flat_map(|(_, old)| old.globals.iter().filter(|(_, pin)| pin.shared))
        .map(|(name, pin)| (name.as_slice(), pin.address))
        .collect();
    let left = |symbol: &Symbol| {
        let name = string(strings, symbol.name).unwrap_or_default();
        shared.get(name) == Some(&symbol.value)
            && !plan.defined.iter().any(|names| names.get(name).is_some_and(|now| now.address == symbol.value))
    };
    let replaced = |symbol: &Symbol, touched: bool| {
        symbol.in_section()
            && !matches!(symbol.kind(), STT_FILE | STT_SECTION)
            && if !shared.is_empty() && symbol.kind() != STT_TLS && left(symbol) {
                true
            } else if symbol.kind() == STT_TLS && plan.template.is_some() {
                // Every object with thread-local data is laid out again.
                true
            } else if symbol.kind() == STT_TLS {
                let address = image.addressed(*symbol).value;
                (image.tls.is_some_and(|tls| address < tls.initialized) && in_old(address))
                    || objects.iter().enumerate().any(|(k, (object, old))| {
                        old.present.is_none()
                            && object.symbols.iter().enumerate().any(|(i, new)| {
                                new.kind() == STT_TLS
                                    && new.in_section()
                                    && object.symbol_name(i) == string(strings, symbol.name).unwrap_or_default()
                                    && plan.objects[k]
                                        .address
                                        .get(new.shndx as usize)
                                        .copied()
                                        .flatten()
                                        .is_some_and(|base| base + new.value == address)
                            })
                    })
                    || objects.iter().any(|(_, old)| {
                        old.present.is_none()
                            && old.tls.iter().any(|&(at, size)| at <= address && address < at.saturating_add(size))
                    })
            } else if !touched && again.is_empty() {
                // In an ordinary edit only a handful of old ranges move.
                // No folded input can name the remaining entries again.
                false
            } else {
                let name = string(strings, symbol.name).unwrap_or_default();
                (touched || again.contains(&(name, symbol.value))) && {
                    if symbol.binding() == STB_LOCAL {
                        // Full links localize hidden globals. Retire their old
                        // entries too, rather than append a second definition.
                        // So does a jump's, which this patch names anew.
                        locals.contains(name) || globals.contains(name) || jumps::names(name)
                    } else {
                        globals.contains(name)
                    }
                }
            }
    };
    // A global the image holds as a local stays one, with the visibility
    // the link wrote: its script made it local, or another object's view
    // of the name hides it. It is the local of that name in the ranges of
    // the object that defines it: at its pinned address, or where a patch
    // moved its body.
    let pins: rustc_hash::FxHashMap<&[u8], usize> = (objects.iter().enumerate())
        .flat_map(|(k, (_, old))| old.globals.keys().map(move |name| (name.as_slice(), k)))
        .collect();
    let owns = |k: usize, at: u64| {
        let old = objects[k].1;
        let ranges = old.ranges.iter().map(|&(start, size, _)| (start, size)).chain(old.tls.iter().copied());
        ranges.into_iter().any(|(start, size)| start <= at && at - start < size.max(1))
    };
    // And one the image holds global but hidden, where the link leaves
    // hidden names global, stays hidden though its own object's view of
    // it is default: another object's view hid it.
    let was_hidden: rustc_hash::FxHashMap<&[u8], u8> = (old.iter().skip(first_global))
        .filter(|symbol| symbol.in_section() && matches!(symbol.visibility(), 1 | 2))
        .filter_map(|symbol| Some((string(strings, symbol.name)?, symbol.visibility())))
        .filter(|(name, _)| pins.contains_key(name))
        .collect();
    let mut was_local: rustc_hash::FxHashMap<&[u8], u8> = rustc_hash::FxHashMap::default();
    for symbol in old.iter().take(first_global).filter(|symbol| symbol.in_section()) {
        let at = image.addressed(*symbol).value;
        if symbol.kind() != STT_TLS && !in_old(at) {
            continue;
        }
        let name = string(strings, symbol.name).unwrap_or_default();
        if pins.get(name).is_some_and(|&k| owns(k, at)) {
            was_local.insert(name, symbol.other);
        }
    }
    // An image can have multiple unwind sections of this name. Classify
    // them once, preserving the old answer for an invalid section index.
    let frames: Vec<bool> =
        (0..image.elf.sections.len()).map(|i| image.elf.section_name(i) == Some(b".eh_frame".as_slice())).collect();
    let section_of = headers::section_of(image, state);
    let number = headers::numbers(image, state);
    let unimported: rustc_hash::FxHashSet<&[u8]> = bindings.unimported.iter().map(Vec::as_slice).collect();
    // Each of the image's symbols is kept, or goes, by itself: every core
    // reads its share of a table of a million.
    let keep = |symbol: &Symbol, global: bool| -> Result<Option<Symbol>, String> {
        let ordinary = symbol.in_section() && symbol.kind() != STT_TLS;
        let named = || empty.contains(&(string(strings, symbol.name).unwrap_or_default(), symbol.value));
        let touched = ordinary && (in_old(symbol.value) || !empty.is_empty() && named());
        if replaced(symbol, touched) {
            return Ok(None);
        }
        if symbol.shndx == 0
            && global
            && symbol.binding() == bald_elf_types::STB_WEAK
            && bindings
                .rebound
                .is_some_and(|names| string(strings, symbol.name).is_some_and(|name| names.contains_key(name)))
        {
            return Ok(None);
        }
        // An import the patch takes out is named with its version here.
        if symbol.shndx == 0 && !unimported.is_empty() {
            let name = string(strings, symbol.name).unwrap_or_default();
            let name = name.split(|&byte| byte == b'@').next().unwrap_or_default();
            if unimported.contains(name) {
                return Ok(None);
            }
        }
        let mut kept = *symbol;
        // A name another input gave data the patch moves (a script's or
        // `--defsym`'s alias) would be left behind.
        let left = |&(_, at, room): &(Vec<u8>, u64, u64)| at <= kept.value && kept.value - at < room;
        if global && ordinary && plan.moved.iter().any(left) {
            let name = string(strings, symbol.name).unwrap_or_default();
            // So are the bounds a RISC-V link defines, and the address its
            // global pointer holds.
            let riscv = image.elf.header.machine == bald_elf_types::EM_RISCV
                && matches!(name, b"__DATA_BEGIN__" | b"__SDATA_BEGIN__" | b"__BSS_END__" | b"__global_pointer$");
            if !bald_elf_reserved_symbols::is_linker_defined(name) && !riscv {
                return Err(format!("{} names data that moves", String::from_utf8_lossy(name)));
            }
        }
        // A thread-local symbol's value is an offset in the template.
        if ordinary && (touched || frames.get(kept.shndx as usize) == Some(&true)) {
            // Padding after an output section can legitimately own symbols.
            // Only changed ranges and rebuilt unwind data need a new owner.
            kept.shndx = section_of(kept.value);
        } else {
            kept.shndx = number(kept.shndx);
        }
        Ok(Some(kept))
    };
    let spare: usize = objects.iter().map(|(object, _)| object.symbols.len()).sum();
    let kept = |symbols: &[Symbol], global: bool| retained::retained(par, symbols, global, spare, &keep);
    let (were_local, were_global) = old.split_at(first_global.max(1).min(old.len()));
    let mut locals = kept(were_local.get(1..).unwrap_or_default(), false)?;
    retire_outside(strings, &mut locals, objects, plan);
    let mut globals = kept(were_global, true)?;
    rebind(strings, &mut locals, &mut globals, bindings.called)?;
    let (mut defined, mut jumps) = (Vec::new(), Vec::new());
    let thunk_size = definition::JumpSize::for_image(image);
    for (k, (object, _)) in objects.iter().enumerate() {
        let laid = &plan.objects[k];
        // STT_FILE has no placement of its own. Carry it with the first
        // surviving local from each source file, even when slots move.
        let mut output = locals::Input::new(&mut locals, strings, &mut added);
        for (i, symbol) in object.symbols.iter().enumerate().skip(1) {
            if symbol.kind() == STT_FILE {
                output.marker(i, *symbol);
                continue;
            }
            let pin = |name: &[u8]| plan.defined[k].get(name).map(|p| p.address);
            let Some(definition) =
                definition::locate(*symbol, &laid.address, &laid.live, || object.symbol_name(i), pin)?
            else {
                continue;
            };
            let name = definition.name;
            let tls_location = |value| {
                let start =
                    plan.template.map(|t| t.start).or(image.tls.map(|t| t.start)).ok_or("missing TLS template")?;
                let kind = object.elf.sections[symbol.shndx as usize].kind;
                // A template laid out afresh has its two sections anew.
                let within = |s: &bald_elf_replace_elf::Section| {
                    plan.template.is_some() || (s.addr <= value && value <= s.addr.saturating_add(s.size))
                };
                let section = image
                    .elf
                    .sections
                    .iter()
                    .position(|s| s.flags & bald_elf_types::SHF_TLS != 0 && s.kind == kind && within(s))
                    .ok_or("TLS symbol has no output section")?;
                Ok((value.wrapping_sub(start), section as u32))
            };
            if symbol.binding() == STB_LOCAL {
                if bindings.discard_locals {
                    continue;
                }
                output.local(
                    name,
                    |file| object.symbol_name(file),
                    |offset| definition.rows(offset, thunk_size, &section_of, tls_location).map(|(entry, _)| entry),
                )?;
                continue;
            }
            let offset = output.name(name)?;
            let (mut entry, mut exported) = definition.rows(offset, thunk_size, &section_of, tls_location)?;
            let jump = jumps::entry(&entry, &exported).filter(|_| !bindings.discard_locals);
            let (body, were) = (entry, globals.len());
            // What finds a moved function by its name may read its code: it
            // gets the function, as every pointer does, not the jump.
            if symbol.kind() == STT_FUNC {
                (exported.value, exported.size, exported.shndx) = (entry.value, entry.size, entry.shndx);
            }
            // A hidden global as the image's link writes one. A protected
            // one stays global, and exported where the link exports.
            let form = match () {
                () if bindings.localized.contains(name) => Hidden::LocalDefault,
                () if bindings.called.iter().any(|(called, now)| *now && called.as_slice() == name) => {
                    Hidden::LocalDefault
                }
                () if bindings.called.iter().any(|(called, now)| !*now && called.as_slice() == name) => Hidden::Global,
                () => bindings.hidden,
            };
            let uncalled = bindings.called.iter().any(|(called, now)| !*now && called.as_slice() == name);
            let kept = was_local.get(name).copied().filter(|_| !uncalled);
            if let Some(&hidden) = was_hidden.get(name).filter(|_| symbol.visibility() == 0) {
                entry.other = (entry.other & !3) | hidden;
            }
            if kept.is_some() || bindings.scripted.contains(name) {
                entry.info = (STB_LOCAL << 4) | symbol.kind();
                entry.other =
                    kept.unwrap_or(if bindings.hidden == Hidden::Local { entry.other } else { entry.other & !3 });
                output.localized(entry);
            } else if matches!(entry.visibility(), 1 | 2) && form == Hidden::Global {
                globals.push(entry);
            } else if matches!(symbol.visibility(), 1 | 2) {
                entry.info = (STB_LOCAL << 4) | symbol.kind();
                if form == Hidden::LocalDefault {
                    entry.other &= !3;
                }
                output.localized(entry);
            } else {
                defined.push((name.to_vec(), exported));
                globals.push(entry);
            }
            let local = globals.len() == were;
            jumps.extend(jump.map(|entry| jumps::Jump { entry, name, body, local }));
        }
    }
    jumps::append(par, &jumps, (&mut locals, &globals), strings, &mut added)?;
    if bindings.hidden == Hidden::Local
        && let Some(rebound) = bindings.rebound
    {
        let mut unbound: Vec<_> = rebound
            .iter()
            .filter_map(|(&name, &bound)| (bound == bald_elf_replace_plan::WeakBinding::Undefined).then_some(name))
            .collect();
        unbound.sort_unstable();
        for name in unbound {
            let offset = u32::try_from(strings.len() + added.len()).map_err(|_| ".strtab is too large")?;
            added.extend_from_slice(name);
            added.push(0);
            globals.push(Symbol { name: offset, info: bald_elf_types::STB_WEAK << 4, ..Symbol::default() });
        }
    }
    // An import the patch adds, as a full link names it: with its version
    // in a GNU link, and plainly in LLD's.
    for import in bindings.imports {
        let offset = u32::try_from(strings.len() + added.len()).map_err(|_| ".strtab is too large")?;
        added.extend_from_slice(&import.name);
        if let Some(version) = import.version.as_ref().filter(|_| bindings.hidden != Hidden::Local) {
            added.push(b'@');
            added.extend_from_slice(version);
        }
        added.push(0);
        let binding = if import.weak { bald_elf_types::STB_WEAK } else { bald_elf_types::STB_GLOBAL };
        let kind = if import.kind == bald_elf_types::STT_GNU_IFUNC { bald_elf_types::STT_FUNC } else { import.kind };
        globals.push(Symbol { name: offset, info: (binding << 4) | kind, ..Symbol::default() });
    }
    let gnu = |symbol: &Symbol| symbol.binding() == bald_elf_types::STB_GNU_UNIQUE || symbol.kind() == 10;
    // A GNU link marks the image by its table's symbols. LLD's marks it by
    // any loaded input's, kept or not: each changed object's count too, and
    // a symbol the table has came from an input that has it.
    let inputs = || {
        let input = |symbol: &bald_elf_replace_elf::Symbol| {
            symbol.binding() == bald_elf_types::STB_GNU_UNIQUE || symbol.kind() == bald_elf_types::STT_GNU_IFUNC
        };
        objects.iter().any(|(object, _)| object.symbols.iter().any(input))
    };
    let tabled = || par.iter(&locals).chain(&globals).any(gnu);
    let gnu_abi = Some(if bindings.hidden == Hidden::Local { inputs() || tabled() } else { tabled() });
    let first = u32::try_from(locals.len() + 1).map_err(|_| "too many symbols")?;
    // Encoded on every core too: a million entries took one 10 ms.
    let width = Symbol::default().encode().len();
    let mut symtab = vec![0u8; (1 + locals.len() + globals.len()) * width];
    let (null, rows) = symtab.split_at_mut(width);
    null.copy_from_slice(&Symbol::default().encode());
    par.chunks_mut(rows, width)
        .zip(par.iter(&locals).chain(&globals))
        .for_each(|(row, symbol)| row.copy_from_slice(&symbol.encode()));
    let _ = string;
    let (names_kept, names_added) = (strings.len() as u64, added);
    Ok(Symbols { symtab, names_kept, names_added, first_global: first, defined, gnu_abi })
}

#[test]
fn retained_rows_cross_an_empty_share_in_table_order() {
    const WIDTH: usize = 1 << 13;
    bald_test_support_par::par(|par| {
        let symbols: Vec<_> =
            (0..3 * WIDTH).map(|i| Symbol { name: i as u32 + 1, value: i as u64 * 8, ..Symbol::default() }).collect();
        for winner in [WIDTH - 1, 2 * WIDTH] {
            let keep = |symbol: &Symbol, global: bool| -> Result<Option<Symbol>, String> {
                assert!(global);
                let index = symbol.name as usize - 1;
                Ok((index == 0 || index == winner || index == 3 * WIDTH - 1).then_some(*symbol))
            };
            let rows = retained::retained(par, &symbols, true, 3, &keep).unwrap();
            assert_eq!(rows, [symbols[0], symbols[winner], symbols[3 * WIDTH - 1]]);
            assert!(rows.capacity() >= rows.len() + 3);
        }
    });
}

#[cfg(test)]
mod rebind_tests {
    use super::{STB_LOCAL, Symbol, rebind};
    use bald_elf_types::{STB_GLOBAL, STT_FUNC};

    const STRINGS: &[u8] = b"\0a\0b\0c\0d\0";
    type Rows = (Vec<Symbol>, Vec<Symbol>);

    fn row(name: u32, binding: u8) -> Symbol {
        let hidden = if binding == STB_GLOBAL { 2 } else { 0 };
        Symbol { name, info: binding << 4 | STT_FUNC, other: 0x80 | hidden, shndx: 1, value: name as u64, size: 8 }
    }

    fn result(mut rows: Rows, changes: &[(Vec<u8>, bool)]) -> Result<Rows, String> {
        rebind(STRINGS, &mut rows.0, &mut rows.1, changes)?;
        Ok(rows)
    }

    #[test]
    fn moves_in_both_directions_keep_table_and_request_order() {
        let a = row(1, STB_GLOBAL);
        let b = row(3, STB_GLOBAL);
        let c = row(5, STB_LOCAL);
        let d = row(7, STB_LOCAL);
        let undefined = Symbol { shndx: 0, ..a };
        let stale = Symbol { name: u32::MAX, ..d };
        let old = (vec![c, stale, d], vec![a, undefined, b]);
        let changes = [("b", true), ("d", false), ("absent", false), ("a", true), ("c", false), ("b", false)];
        let changes = changes.map(|(name, to_local)| (name.as_bytes().to_vec(), to_local));
        let expected = (vec![stale, row(1, STB_LOCAL)], vec![undefined, row(7, STB_GLOBAL), row(5, STB_GLOBAL), b]);
        assert_eq!(result(old, &changes).unwrap(), expected);
    }

    #[test]
    fn first_ambiguous_request_wins_even_if_its_table_is_read_second() {
        let a = row(1, STB_GLOBAL);
        let b = row(3, STB_LOCAL);
        let changes = [(b"a".to_vec(), true), (b"b".to_vec(), false)];
        let error = result((vec![b, b], vec![a, a]), &changes).unwrap_err();
        assert_eq!(error, "a has several entries to bind anew");
        // Entries in the destination become relevant only if a later
        // change moves the name back.
        let both = (vec![row(1, STB_LOCAL)], vec![a]);
        assert_eq!(result(both.clone(), &changes[..1]).unwrap().0.len(), 2);
        let twice = [(b"a".to_vec(), true), (b"a".to_vec(), false)];
        assert_eq!(result(both, &twice).unwrap_err(), error);
    }
}
