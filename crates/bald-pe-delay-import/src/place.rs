//! Where the tables, slots, names and code of delay imports go.

use crate::write::{Checked, Fault, sum, width};
use crate::{Dll, Import, Machine, Plan, resolver_size};
use bald_pe_import::Needed;
use bstr::{BStr, BString, ByteSlice};
use rustc_hash::FxHashMap;

fn product(a: u64, b: u64) -> Checked<u64> {
    match a.checked_mul(b) {
        Some(product) => Ok(product),
        None => Err(Fault::Address),
    }
}

/// The size of a table of `count` words, with eight zero bytes at its end.
fn table_size(count: usize, word: u64) -> Checked<u64> {
    sum(product(count as u64, word)?, 8)
}

fn tables_size(groups: &[(&BStr, Vec<&Needed>)], word: u64) -> Checked<u64> {
    let mut size = 0;
    for (_, imports) in groups {
        size = sum(size, table_size(imports.len(), word)?)?;
    }
    Ok(size)
}

/// A row for each DLL and an empty one, if there are any.
fn directory_size(count: u64) -> Checked<u64> {
    if count == 0 { Ok(0) } else { product(sum(count, 1)?, 32) }
}

/// What has been placed so far: names in the read-only data, code, and where the symbols are.
struct Placed {
    names: u64,
    code: u64,
    slots: FxHashMap<BString, u64>,
    load_thunks: FxHashMap<BString, u64>,
}

/// The place behind an import's hint and name, which is even. An ordinal has neither.
fn after_name(names: u64, needed: &Needed) -> Checked<u64> {
    if needed.by_ordinal {
        return Ok(names);
    }
    // The hint, the name, a zero and what makes the size even.
    sum(names, (needed.name.len() as u64 / 2 + 2) * 2)
}

/// CFG call targets, including load thunks, occupy 16-byte slots.
fn thunk_place(code: u64, guard_cf: bool) -> Checked<u64> {
    if !guard_cf {
        return Ok(code);
    }
    match bald_arithmetic::checked_align_up_pow2(code, 16) {
        Some(place) => Ok(place),
        None => Err(Fault::Address),
    }
}

/// Places the names, thunks and slots of one DLL. The slots start at `slot`.
fn place_imports(
    imports: &[&Needed],
    machine: Machine,
    guard_cf: bool,
    mut slot: u64,
    placed: &mut Placed,
) -> Checked<Vec<Import>> {
    let mut entries = Vec::with_capacity(imports.len());
    for needed in imports {
        placed.slots.insert(needed.symbol.clone(), slot);
        slot = sum(slot, width(machine))?;
        let hint_name_off = placed.names;
        placed.names = after_name(hint_name_off, needed)?;
        let thunk = thunk_place(placed.code, guard_cf)?;
        placed.load_thunks.insert(needed.symbol.clone(), thunk);
        placed.code = sum(thunk, thunk_size(machine))?;
        entries.push(Import {
            name: needed.name.clone(),
            hint: needed.hint,
            by_ordinal: needed.by_ordinal,
            hint_name_off,
            thunk,
        });
    }
    Ok(entries)
}

/// The DLLs' own names follow those of all imports.
fn place_dll_names(dlls: &mut [Dll], mut names: u64) -> Checked<u64> {
    for dll in dlls {
        dll.name_off = names;
        names = sum(names, dll.name.len() as u64 + 1)?;
    }
    Ok(names)
}

/// The read-only data has the directory, the lookup tables and the names. The writable data has a handle for
/// each DLL and then the slots, in tables as long as the lookup tables.
pub(crate) fn place(groups: &[(&BStr, Vec<&Needed>)], machine: Machine, guard_cf: bool) -> Checked<Plan> {
    let word = width(machine);
    let count = groups.len() as u64;
    let directory_size = directory_size(count)?;
    let modules = product(count, 8)?;
    let tables = tables_size(groups, word)?;
    let writable_size = sum(modules, tables)?;
    let mut placed = Placed {
        names: sum(directory_size, tables)?,
        code: 0,
        slots: FxHashMap::default(),
        load_thunks: FxHashMap::default(),
    };
    let mut dlls: Vec<Dll> = Vec::with_capacity(groups.len());
    let mut used = 0;
    for (name, imports) in groups {
        let index = dlls.len() as u64;
        let iat = sum(modules, used)?;
        let entries = place_imports(imports, machine, guard_cf, iat, &mut placed)?;
        let resolver = placed.code;
        placed.code = sum(resolver, resolver_size(machine))?;
        dlls.push(Dll {
            descriptor: product(index, 32)?,
            module: product(index, 8)?,
            iat,
            int: sum(directory_size, used)?,
            unload: None,
            resolver,
            name: BString::from(name.as_bytes()),
            name_off: 0,
            imports: entries,
        });
        used = sum(used, table_size(imports.len(), word)?)?;
    }
    let size = place_dll_names(&mut dlls, placed.names)?;
    if size > u32::MAX as u64 || writable_size > u32::MAX as u64 || placed.code > u32::MAX as u64 {
        return Err(Fault::Size);
    }
    Ok(Plan {
        machine,
        size,
        writable_size,
        directory_size,
        text_size: placed.code,
        slots: placed.slots,
        load_thunks: placed.load_thunks,
        dlls,
    })
}

fn thunk_size(machine: Machine) -> u64 {
    match machine {
        // `mov eax, slot; jmp`
        Machine::I386 => 10,
        Machine::Amd64 | Machine::Arm64 => 12,
    }
}
