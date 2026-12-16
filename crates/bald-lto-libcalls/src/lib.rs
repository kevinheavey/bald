//! Runtime library calls (`memcpy`, `__multi3`, ...) that LTO code
//! generation may add, and the lazy bitcode members that define them.

use bald_input_types::{LazySym, RawInput};
use bald_script_name::Name;
use rustc_hash::FxHashSet;

/// The target triple of the first live LLVM bitcode input; GCC LTO objects
/// carry none.
pub fn triple(raw: &[RawInput<'_>], live: impl IntoIterator<Item = bool>) -> Option<Vec<u8>> {
    raw.iter().zip(live).find_map(|(unit, live)| match unit {
        RawInput::Lto(input) if live => bald_llvm_irsymtab::target_triple(input.data)
            .map(<[u8]>::to_vec)
            .or_else(|| bald_llvm_irsymtab::bitstream::module_triple(input.data).ok().flatten()),
        RawInput::Object(_) | RawInput::Lto(_) | RawInput::Member(_) | RawInput::Dso(_) => None,
    })
}

/// The name a lazy symbol defines, if it defines one.
pub fn defined<'a>(symbol: &LazySym<'a>) -> Option<&'a [u8]> {
    match symbol {
        LazySym::Def(name) | LazySym::StrongDef(name) | LazySym::Common(name) => Some(name),
        LazySym::StrongUndef(_) | LazySym::WeakUndef(_) => None,
    }
}

/// Lazy bitcode members that define a runtime call nothing else defines, and
/// the archive members (native ones) that define any such call. With
/// `llvm_only`, members that are not LLVM bitcode are left alone.
pub fn ir_libcalls(
    raw: &[RawInput<'_>],
    live: &[bool],
    calls: &FxHashSet<Vec<u8>>,
    llvm_only: bool,
) -> (Vec<Name>, Vec<bool>) {
    let mut defined_names = FxHashSet::default();
    for (unit, live) in raw.iter().zip(live) {
        match unit {
            RawInput::Object(object) => defined_names.extend(
                object.symbols[object.first_global..]
                    .iter()
                    .filter(|symbol| !symbol.is_undef())
                    .map(|symbol| object.sym_name(symbol))
                    .filter(|name| calls.contains(*name)),
            ),
            RawInput::Dso(dso) => defined_names.extend(dso.defs.keys().copied().filter(|name| calls.contains(*name))),
            RawInput::Lto(input) if *live => defined_names.extend(
                input
                    .syms
                    .iter()
                    .flat_map(|symbols| symbols.iter())
                    .filter_map(defined)
                    .filter(|name| calls.contains(*name)),
            ),
            RawInput::Lto(_) | RawInput::Member(_) => {}
        }
    }
    let mut libcalls = Vec::new();
    let mut call_members = vec![false; raw.len()];
    for (index, unit) in raw.iter().enumerate() {
        let (symbols, ir) = match unit {
            RawInput::Lto(input)
                if input.lazy && (!llvm_only || triple(std::slice::from_ref(unit), [true]).is_some()) =>
            {
                (input.syms.unwrap_or_default(), true)
            }
            RawInput::Member(input) => (input.symbols.rows(), false),
            RawInput::Object(_) | RawInput::Lto(_) | RawInput::Dso(_) => continue,
        };
        for name in symbols.iter().filter_map(defined).filter(|name| calls.contains(*name)) {
            call_members[index] |= !ir;
            if defined_names.insert(name) && ir {
                libcalls.push(Name::from(name));
            }
        }
    }
    libcalls.sort_unstable_by(|a, b| a.as_bytes().cmp(b.as_bytes()));
    (libcalls, call_members)
}
