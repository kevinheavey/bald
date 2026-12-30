//! LLD's built-in filter for the symbols a MinGW DLL exports
//! automatically: never the runtime libraries', startup objects' or import
//! machinery's.

pub mod filter;

mod exclusions;
use exclusions::{
    EXCLUDED_I386_SYMBOLS, EXCLUDED_LIBRARIES, EXCLUDED_OBJECTS, EXCLUDED_PREFIXES, EXCLUDED_SUFFIXES,
    EXCLUDED_SYMBOLS, NAMES, TEXT,
};
fn text((at, len): (u16, u8)) -> &'static str {
    &TEXT[usize::from(at)..usize::from(at) + usize::from(len)]
}
fn entries((at, len): (usize, usize)) -> &'static [(u16, u8)] {
    &NAMES[at..at + len]
}
fn contains(range: (usize, usize), name: &str) -> bool {
    entries(range).binary_search_by(|&span| text(span).cmp(name)).is_ok()
}
fn names(range: (usize, usize)) -> impl Iterator<Item = &'static str> {
    entries(range).iter().copied().map(text)
}

/// Match built-in exclusions against the target's raw COFF symbol names.
/// i386 cdecl startup names are distinct from its excluded stdcall names.
pub(crate) fn default_allows(object: &str, symbol: &[u8], i386: bool) -> bool {
    default_allows_for::<false>(object, symbol, i386)
}

fn default_allows_for<const EAGER: bool>(object: &str, symbol: &[u8], i386: bool) -> bool {
    let Ok(symbol) = std::str::from_utf8(symbol) else {
        return true;
    };
    let excluded = if i386 { EXCLUDED_I386_SYMBOLS } else { EXCLUDED_SYMBOLS };
    if contains(excluded, symbol)
        || symbol.starts_with(if i386 { "__head_" } else { "_head_" })
        || names(EXCLUDED_PREFIXES).any(|p| symbol.starts_with(p))
        || names(EXCLUDED_SUFFIXES).any(|s| symbol.ends_with(s))
    {
        return false;
    }
    fn file_name(path: &str) -> &str {
        path.rsplit(['/', '\\']).next().unwrap_or(path)
    }
    match object.strip_suffix(')').and_then(|o| o.rsplit_once('(')) {
        Some((archive, _)) => {
            let archive = file_name(archive);
            let library = archive.rsplit_once('.').map_or(archive, |(stem, _)| stem);
            EAGER || !contains(EXCLUDED_LIBRARIES, library)
        }
        None => !contains(EXCLUDED_OBJECTS, file_name(object)),
    }
}

/// BFD's PE auto-export rules differ from LLD's runtime exclusions.
fn gnu_allows(object: &str, symbol: &[u8], i386: bool) -> bool {
    let name = if i386 { symbol.strip_prefix(b"_").unwrap_or(symbol) } else { symbol };
    if name.starts_with(b".")
        || (i386 && name == b"cygwin_attach_dll")
        || (!i386 && name == b"DllEntryPoint")
        || (!i386 && matches!(name, b"DllMain" | b"DllMainCRTStartup"))
        || (i386 && matches!(name, b"DllEntryPoint@0" | b"DllMain@12" | b"DllMainCRTStartup@12"))
        || [
            b"cygwin_crt0".as_slice(),
            b"cygwin_premain0",
            b"cygwin_premain1",
            b"cygwin_premain2",
            b"cygwin_premain3",
            b"_NULL_IMPORT_DESCRIPTOR",
            // The runtime pseudo-relocator and C runtime globals.
            b"_pei386_runtime_relocator",
            b"do_pseudo_reloc",
            b"impure_ptr",
            b"_impure_ptr",
            b"_fmode",
            b"environ",
            b"__dso_handle",
        ]
        .contains(&name)
        || (!i386 && matches!(name, b"_cygwin_dll_entry" | b"_cygwin_crt0_common" | b"_cygwin_noncygwin_dll_entry"))
        || (i386
            && matches!(name, b"_cygwin_dll_entry@12" | b"_cygwin_crt0_common@8" | b"_cygwin_noncygwin_dll_entry@12"))
        || [b"__rtti_".as_slice(), b"__builtin_", b"__nm_"].iter().any(|prefix| name.starts_with(prefix))
        || [b"_head_".as_slice(), b"_IMPORT_DESCRIPTOR_"].iter().any(|prefix| name.starts_with(prefix))
        || name.ends_with(b"_iname")
        || name.ends_with(b"_NULL_THUNK_DATA")
    {
        return false;
    }
    fn base(path: &str) -> &str {
        path.rsplit(['/', '\\']).next().unwrap_or(path)
    }
    let member = object.strip_suffix(')').and_then(|o| o.rsplit_once('('));
    // Whatever follows the dot: `libgcc.a`, `libgcc.dll.a`, `libgcc.lib`.
    let runtime = member.is_some_and(|(archive, _)| {
        base(archive).split_once('.').is_some_and(|(library, _)| {
            [
                "libgcc",
                "libgcc_s",
                "libstdc++",
                "libmingw32",
                "libmingwex",
                "libg2c",
                "libsupc++",
                "libobjc",
                "libgcj",
                "libmsvcrt",
                "libmsvcrt-os",
                "libucrt",
                "libucrtbase",
                "libcygwin",
            ]
            .contains(&library)
        })
    });
    // Startup files count in a library too.
    !runtime
        && ![
            "crt0.o",
            "crt1.o",
            "crt2.o",
            "dllcrt1.o",
            "dllcrt2.o",
            "gcrt0.o",
            "gcrt1.o",
            "gcrt2.o",
            "crtbegin.o",
            "crtend.o",
        ]
        .contains(&base(member.map_or(object, |(_, member)| member)))
}
#[cfg(test)]
mod packed_tests {
    use super::{
        EXCLUDED_I386_SYMBOLS, EXCLUDED_LIBRARIES, EXCLUDED_OBJECTS, EXCLUDED_PREFIXES, EXCLUDED_SUFFIXES,
        EXCLUDED_SYMBOLS, default_allows, default_allows_for, names,
    };

    /// FNV-1a, a hash that stays fixed across Rust releases.
    fn fnv1a(bytes: &[u8]) -> u64 {
        bytes.iter().fold(0xcbf2_9ce4_8422_2325, |hash, &byte| (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3))
    }

    #[test]
    fn packed_exclusions_are_lld_s() {
        let groups = [
            EXCLUDED_LIBRARIES,
            EXCLUDED_OBJECTS,
            EXCLUDED_PREFIXES,
            EXCLUDED_SUFFIXES,
            EXCLUDED_SYMBOLS,
            EXCLUDED_I386_SYMBOLS,
        ];
        let lists: Vec<Vec<&str>> = groups.into_iter().map(|group| names(group).collect()).collect();
        assert_eq!(lists.iter().map(Vec::len).collect::<Vec<_>>(), [32, 12, 10, 2, 13, 12]);
        assert_eq!(fnv1a(format!("{lists:?}").as_bytes()), 1_150_007_165_526_193_546);
        assert_eq!(lists[3], ["_NULL_THUNK_DATA", "_iname"]);
    }

    /// Every rule and its boundaries: each excluded name as is, decorated,
    /// extended and embedded, in every object and archive spelling.
    #[test]
    fn immutable_exclusion_packing_preserves_every_rule_and_boundary() {
        let mut symbols = vec![b"user".to_vec(), vec![b'x', 0xff]];
        for name in names(EXCLUDED_SYMBOLS)
            .chain(names(EXCLUDED_I386_SYMBOLS))
            .chain(names(EXCLUDED_PREFIXES))
            .chain(names(EXCLUDED_SUFFIXES))
        {
            for value in [name.to_string(), format!("_{name}"), format!("{name}x"), format!("x{name}")] {
                symbols.push(value.into_bytes());
            }
        }
        let mut objects = vec!["user.o".to_owned(), "user.a(member.o)".to_owned()];
        for name in names(EXCLUDED_OBJECTS) {
            objects.extend([name.to_string(), format!("dir/{name}"), format!("dir\\{name}"), name.to_uppercase()]);
        }
        for name in names(EXCLUDED_LIBRARIES) {
            for suffix in ["a", "lib", "so"] {
                objects.extend([
                    format!("{name}.{suffix}(member.o)"),
                    format!("dir/{name}.{suffix}(member.o)"),
                    format!("{name}.{suffix}(member.o"),
                    format!("{name}x.{suffix}(member.o)"),
                ]);
            }
        }
        let mut verdicts = Vec::new();
        for object in &objects {
            for symbol in &symbols {
                for i386 in [false, true] {
                    assert_eq!(default_allows(object, symbol, i386), default_allows_for::<false>(object, symbol, i386));
                    verdicts.push(u8::from(default_allows_for::<false>(object, symbol, i386)));
                    verdicts.push(u8::from(default_allows_for::<true>(object, symbol, i386)));
                }
            }
        }
        assert_eq!((verdicts.len(), verdicts.iter().filter(|&&allowed| allowed == 1).count()), (260_400, 126_764));
        assert_eq!(fnv1a(&verdicts), 3_427_017_742_445_371_969);
        assert!(!default_allows("crt2.o", b"user", false));
        assert!(!default_allows("dir/libgcc.a(member.o)", b"user", false));
        assert!(default_allows_for::<true>("dir/libgcc.a(member.o)", b"user", false));
        assert!(!default_allows("user.o", b"_DllMain@12", true));
        assert!(default_allows("user.o", b"_DllMain@12", false));
    }
}

#[cfg(test)]
mod gnu_tests {
    /// BFD's `autofilter_symbollist_i386` and suffix list, which x86-64
    /// uses too: the runtime pseudo-relocator, C runtime globals, Cygwin
    /// entry hooks and import thunk data are never exported.
    #[test]
    fn gnu_filter_keeps_runtime_symbols_private() {
        for name in ["impure_ptr", "_impure_ptr", "_fmode", "environ", "__dso_handle", "do_pseudo_reloc"] {
            assert!(!super::gnu_allows("a.o", name.as_bytes(), false), "{name}");
            assert!(!super::gnu_allows("a.o", format!("_{name}").as_bytes(), true), "_{name}");
        }
        for name in ["_pei386_runtime_relocator", "_cygwin_dll_entry", "foo_NULL_THUNK_DATA"] {
            assert!(!super::gnu_allows("a.o", name.as_bytes(), false), "{name}");
        }
        assert!(!super::gnu_allows("a.o", b"__cygwin_dll_entry@12", true));
        assert!(super::gnu_allows("a.o", b"keep", false));
        assert!(super::gnu_allows("a.o", b"_keep", true));
        assert!(super::gnu_allows("a.o", b"environment", false));
    }
}
