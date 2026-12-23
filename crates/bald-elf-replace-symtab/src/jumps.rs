//! Names for the jumps that moved functions leave. Without one, tools take a
//! jump for part of the function before it.
use bald_elf_replace_elf::{Symbol, string};
use bald_elf_types::{STB_LOCAL, STT_FUNC};
use rayon::prelude::*;
use rustc_hash::FxHashMap;

/// The jump to `f` is named as a compiler names a thunk to a function
/// (`_ZThn0_1f`, "non-virtual thunk to f"), though of an offset, 0, that no
/// compiler gives one. GDB steps through a thunk into the function it finds
/// by the rest of the name.
const THUNK: &[u8] = b"_ZThn0_";
/// If GDB might find another function by that name, the jump is `f@plt`, as
/// binutils and debuggers name other stubs that only go on to `f`.
const STUB: &[u8] = b"@plt";

/// Whether `name`, of a local symbol in code a patch replaces, is a jump's.
pub(super) fn names(name: &[u8]) -> bool {
    name.starts_with(THUNK) || name.ends_with(STUB)
}

/// The local entry for the jump at `exported`, the function's own address, if
/// `entry` says the function's body is elsewhere.
pub(super) fn entry(entry: &Symbol, exported: &Symbol) -> Option<Symbol> {
    (entry.kind() == STT_FUNC && entry.value != exported.value).then_some(Symbol {
        info: (STB_LOCAL << 4) | STT_FUNC,
        other: 0,
        ..*exported
    })
}

/// A jump, and the function it goes to.
pub(super) struct Jump<'a> {
    pub entry: Symbol,
    pub name: &'a [u8],
    pub body: u64,
    /// The table has the function as a local, which GDB does not prefer to
    /// another local of its name.
    pub local: bool,
}

/// What GDB finds a symbol by when it looks for a C function: its name, or
/// that of a C++ function outside any scope, whatever its parameters.
fn sought(name: &[u8]) -> &[u8] {
    let Some(rest) = name.strip_prefix(b"_Z") else { return name };
    let rest = rest.strip_prefix(b"L").unwrap_or(rest);
    let digits = rest.iter().take_while(|byte| byte.is_ascii_digit()).count();
    let length = std::str::from_utf8(&rest[..digits]).ok().and_then(|digits| digits.parse().ok());
    length.and_then(|length: usize| rest[digits..].get(..length)).unwrap_or(name)
}

/// Add `jumps` to `locals`, and their names to `added`, which follows
/// `strings` in the string table.
pub(super) fn append(
    par: &bald_par::Par,
    jumps: &[Jump<'_>],
    (locals, globals): (&mut Vec<Symbol>, &[Symbol]),
    strings: &[u8],
    added: &mut Vec<u8>,
) -> Result<(), String> {
    // A mangled name is of one function, but another file can have a static
    // C function of a hidden one's name.
    let mangled = |name: &[u8]| name.starts_with(b"_Z") || name.starts_with(b"_R");
    let unsure: FxHashMap<&[u8], u64> =
        jumps.iter().filter(|jump| jump.local && !mangled(jump.name)).map(|jump| (jump.name, jump.body)).collect();
    let other = |symbol: &Symbol| {
        if !symbol.in_section() {
            return None;
        }
        let at = symbol.name as usize;
        let name = match at.checked_sub(strings.len()) {
            Some(at) => string(added, at as u32),
            None => string(strings, symbol.name),
        };
        unsure.get_key_value(sought(name?)).filter(|&(_, &body)| body != symbol.value).map(|(&name, _)| name)
    };
    // Only then is the table, of up to a million names, looked through.
    let taken: Vec<&[u8]> =
        if unsure.is_empty() { Vec::new() } else { par.iter(&**locals).chain(globals).filter_map(other).collect() };
    for jump in jumps {
        let offset = u32::try_from(strings.len() + added.len()).map_err(|_| ".strtab is too large")?;
        if jump.local && taken.contains(&jump.name) || jump.name.first().is_some_and(u8::is_ascii_digit) {
            added.extend_from_slice(jump.name);
            added.extend_from_slice(STUB);
        } else {
            added.extend_from_slice(THUNK);
            added.extend_from_slice(jump.name.len().to_string().as_bytes());
            added.extend_from_slice(jump.name);
        }
        added.push(0);
        locals.push(Symbol { name: offset, ..jump.entry });
    }
    Ok(())
}

#[test]
fn a_function_gdb_could_mistake_keeps_the_stub_name() {
    bald_test_support_par::par(|par| {
        let strings = b"\0f\0_Z1gi\0h\0";
        let row = |name, value| Symbol { name, value, shndx: 1, info: STT_FUNC, ..Symbol::default() };
        let jump = |name, local| Jump { entry: row(0, 1), name, body: 0x50, local };
        let mut locals = vec![row(1, 0x10), row(3, 0x20), row(9, 0x50)];
        let mut added = Vec::new();
        let jumps = [jump(b"f", true), jump(b"g", true), jump(b"h", true), jump(b"f", false), jump(b"_Z1gi", true)];
        append(par, &jumps, (&mut locals, &[]), strings, &mut added).unwrap();
        assert_eq!(added, b"f@plt\0g@plt\0_ZThn0_1h\0_ZThn0_1f\0_ZThn0_5_Z1gi\0");
        assert_eq!(string(&added, locals[4].name - strings.len() as u32), Some(b"g@plt".as_slice()));
        assert!(added.split(|&byte| byte == 0).filter(|name| !name.is_empty()).all(names));
    });
}
