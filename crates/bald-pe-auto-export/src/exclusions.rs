//! LLD's built-in exclusion lists, packed at compile time into one string
//! and a table of integer spans so they need no load-time relocations (a
//! table of `&str` would need one per name in a PIE). Each list is sorted
//! for binary search.

/// The lists, in the order of the `range` indices below.
const GROUPS: &[&[&str]] = &[
    // EXCLUDED_I386_SYMBOLS: Symbols never exported from an i386 DLL.
    &[
        "_DllEntryPoint@12",
        "_DllMain@12",
        "_DllMainCRTStartup@12",
        "__NULL_IMPORT_DESCRIPTOR",
        "___dso_handle",
        "__fmode",
        "__impure_ptr",
        "__load_config_used",
        "__pei386_runtime_relocator",
        "_do_pseudo_reloc",
        "_environ",
        "_impure_ptr",
    ],
    // EXCLUDED_LIBRARIES: Runtime libraries whose archive members never export symbols.
    &[
        "libc++",
        "libc++abi",
        "libclang_rt.builtins",
        "libclang_rt.builtins-aarch64",
        "libclang_rt.builtins-arm",
        "libclang_rt.builtins-i386",
        "libclang_rt.builtins-x86_64",
        "libclang_rt.profile",
        "libclang_rt.profile-aarch64",
        "libclang_rt.profile-arm",
        "libclang_rt.profile-i386",
        "libclang_rt.profile-x86_64",
        "libcygwin",
        "libflang_rt.runtime",
        "libg2c",
        "libgcc",
        "libgcc_s",
        "libgcj",
        "libmingw32",
        "libmingwex",
        "libmsvcrt",
        "libmsvcrt-os",
        "libmsys-2.0",
        "libobjc",
        "libpthread",
        "libstdc++",
        "libsupc++",
        "libucrt",
        "libucrtapp",
        "libucrtbase",
        "libunwind",
        "libwinpthread",
    ],
    // EXCLUDED_OBJECTS: Startup and import objects that never export symbols.
    &[
        "crt0.o",
        "crt1.o",
        "crt1u.o",
        "crt2.o",
        "crt2u.o",
        "crtbegin.o",
        "crtend.o",
        "dllcrt1.o",
        "dllcrt2.o",
        "gcrt0.o",
        "gcrt1.o",
        "gcrt2.o",
    ],
    // EXCLUDED_PREFIXES: Symbol prefixes that are never exported.
    &[
        ".",
        "__IMPORT_DESCRIPTOR_",
        "__builtin_",
        "__imp_",
        "__nm_",
        "__os_arm64x_",
        "__profc_",
        "__profd_",
        "__profvp_",
        "__rtti_",
    ],
    // EXCLUDED_SUFFIXES: Symbol suffixes that are never exported.
    &["_NULL_THUNK_DATA", "_iname"],
    // EXCLUDED_SYMBOLS: Symbols never exported from a DLL for other machines.
    &[
        "DllEntryPoint",
        "DllMain",
        "DllMainCRTStartup",
        "__NULL_IMPORT_DESCRIPTOR",
        "__chpe_metadata",
        "__dso_handle",
        "_fmode",
        "_impure_ptr",
        "_load_config_used",
        "_pei386_runtime_relocator",
        "do_pseudo_reloc",
        "environ",
        "impure_ptr",
    ],
];

const COUNT: usize = {
    let mut count = 0;
    let mut group = 0;
    while group < GROUPS.len() {
        count += GROUPS[group].len();
        group += 1;
    }
    count
};

const TEXT_LEN: usize = {
    let mut len = 0;
    let mut group = 0;
    while group < GROUPS.len() {
        let mut i = 0;
        while i < GROUPS[group].len() {
            len += GROUPS[group][i].len();
            i += 1;
        }
        group += 1;
    }
    len
};

/// Whether `a` sorts after `b`, byte by byte as `str::cmp` does.
const fn after(a: &[u8], b: &[u8]) -> bool {
    let mut i = 0;
    while i < a.len() && i < b.len() {
        if a[i] != b[i] {
            return a[i] > b[i];
        }
        i += 1;
    }
    a.len() > b.len()
}

const PACKED: ([u8; TEXT_LEN], [(u16, u8); COUNT]) = {
    let mut text = [0; TEXT_LEN];
    let mut names = [(0, 0); COUNT];
    let (mut at, mut entry, mut group) = (0, 0, 0);
    while group < GROUPS.len() {
        let list = GROUPS[group];
        let mut i = 0;
        while i < list.len() {
            let name = list[i].as_bytes();
            assert!(i == 0 || after(name, list[i - 1].as_bytes()), "exclusion lists must be sorted and unique");
            assert!(at <= u16::MAX as usize && name.len() <= u8::MAX as usize);
            let mut j = 0;
            while j < name.len() {
                text[at + j] = name[j];
                j += 1;
            }
            names[entry] = (at as u16, name.len() as u8);
            at += name.len();
            entry += 1;
            i += 1;
        }
        group += 1;
    }
    (text, names)
};

/// The first entry and the length of list `group` in `NAMES`.
const fn range(group: usize) -> (usize, usize) {
    let mut first = 0;
    let mut i = 0;
    while i < group {
        first += GROUPS[i].len();
        i += 1;
    }
    (first, GROUPS[group].len())
}

// Each output is a const of its own: a reference into `PACKED` would put
// the whole tuple in the binary, once per reference.
const TEXT_BYTES: [u8; TEXT_LEN] = PACKED.0;
const NAME_SPANS: [(u16, u8); COUNT] = PACKED.1;

/// Every name, back to back.
pub(crate) const TEXT: &str = match core::str::from_utf8(&TEXT_BYTES) {
    Ok(text) => text,
    Err(_) => panic!("exclusion names are UTF-8"),
};
/// Each name's `(start, len)` in `TEXT`.
pub(crate) const NAMES: &[(u16, u8)] = &NAME_SPANS;
/// Symbols never exported from an i386 DLL.
pub(crate) const EXCLUDED_I386_SYMBOLS: (usize, usize) = range(0);
/// Runtime libraries whose archive members never export symbols.
pub(crate) const EXCLUDED_LIBRARIES: (usize, usize) = range(1);
/// Startup and import objects that never export symbols.
pub(crate) const EXCLUDED_OBJECTS: (usize, usize) = range(2);
/// Symbol prefixes that are never exported.
pub(crate) const EXCLUDED_PREFIXES: (usize, usize) = range(3);
/// Symbol suffixes that are never exported.
pub(crate) const EXCLUDED_SUFFIXES: (usize, usize) = range(4);
/// Symbols never exported from a DLL for other machines.
pub(crate) const EXCLUDED_SYMBOLS: (usize, usize) = range(5);
