pub mod import_only;
use bald_coff_types::IMAGE_SYM_CLASS_EXTERNAL;
use bald_par::{Par, ParIteratorExt};
use bald_pe_write_plan::{SUBSYSTEM_CONSOLE, SUBSYSTEM_GUI};
use rayon::iter::ParallelIterator as _;
/// lld-link's findMangle() of an undefined entry, among the symbols defined
/// eagerly or by a library's index: on i386 the first stdcall, fastcall,
/// vectorcall or C++ function of its name, elsewhere the C++ one.
pub fn mangled_entry(entry: &str, i386: bool, cache: &bald_pe_extract_types::ExtractionCache<'_>) -> Option<String> {
    bald_par::temp_root(|par| mangled_entry_in(par, entry, i386, cache))
}

fn mangled_entry_in(
    par: &Par,
    entry: &str,
    i386: bool,
    cache: &bald_pe_extract_types::ExtractionCache<'_>,
) -> Option<String> {
    let eager = cache.object_slots.iter().flat_map(|&slot| {
        let object = &cache.objects[&(slot, u64::MAX)];
        object
            .symbols
            .iter()
            .filter(|symbol| {
                (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0)
                    || symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
            })
            .map(|symbol| object.symbol_name(symbol))
    });
    // The archive index answers at once; the command line's objects, read in
    // parallel, otherwise (each extraction round asks again).
    let defined_eagerly = || {
        par.iter(&cache.object_slots).any(|&slot| {
            let object = &cache.objects[&(slot, u64::MAX)];
            object.symbols.iter().enumerate().any(|(index, symbol)| {
                let strong = symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number != 0;
                let weak = symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL;
                (strong || weak)
                    && object.symbol_name(symbol) == entry.as_bytes()
                    && (strong || weak_entry_defined(object, index, cache))
            })
        })
    };
    if cache.names.lookup(entry.as_bytes()).is_some_and(|id| cache.definers.get(id).is_some_and(Option::is_some))
        || defined_eagerly()
    {
        return None;
    }
    let indexed = || {
        cache.names.iter().filter(|&(id, _)| cache.definers.get(id).is_some_and(Option::is_some)).map(|(_, name)| name)
    };
    if i386 {
        // Several spellings, each searched over every name in turn.
        let names: Vec<&[u8]> = eager.chain(indexed()).collect();
        return bald_pe_write_types::find_mangle(entry, i386, false, names)
            .map(|name| String::from_utf8_lossy(name).into_owned());
    }
    // One spelling: the first name with its prefix, searched in parallel in
    // the same order. Each extraction round asks again; serially, over
    // DuckDB's names, that took 20 ms a round.
    let mangled = |name: &[u8]| bald_pe_write_types::find_mangle(entry, false, false, [name]).is_some();
    let defined = |symbol: &&bald_coff_types::Symbol| {
        (symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0)
            || symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
    };
    let found = par.iter(&cache.object_slots).find_map_first(|&slot| {
        let object = &cache.objects[&(slot, u64::MAX)];
        object.symbols.iter().filter(defined).map(|symbol| object.symbol_name(symbol)).find(|&name| mangled(name))
    });
    let found = found.or_else(|| {
        (cache.names.par_iter(par)).find_map_first(|(id, name)| {
            (cache.definers.get(id).is_some_and(Option::is_some) && mangled(name)).then_some(name)
        })
    });
    found.map(|name| String::from_utf8_lossy(name).into_owned())
}
/// Only an alias that reaches a definition can suppress a mangled entry.
#[cold]
fn weak_entry_defined(
    object: &bald_pe_extract_types::ParsedCoff<'_>,
    index: usize,
    cache: &bald_pe_extract_types::ExtractionCache<'_>,
) -> bool {
    let mut current = bald_coff_types::SymbolId::from_usize_unchecked(index);
    // Local weak chains can cycle. The number of symbol records bounds them.
    for _ in 0..object.symbols.len() {
        let Some(target) = object.weak_fallback_index(current) else { return false };
        let Some(symbol) = object.symbols.get(target.index()) else { return false };
        if symbol.section_number != 0 {
            return true;
        }
        if symbol.storage_class != bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL {
            let name = object.symbol_name(symbol);
            return cache.objects.values().any(|candidate| {
                candidate.symbols.iter().any(|symbol| {
                    symbol.section_number != 0
                        && symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL
                        && candidate.symbol_name(symbol) == name
                })
            });
        }
        current = target;
    }
    false
}

/// The CRT startup an executable without /ENTRY gets, from which of `main`,
/// `wmain`, `WinMain` and `wWinMain` it defines: GNU ld's own entries for
/// `--subsystem native`, `posix` and `wince` (`gnu` is the subsystem in GNU
/// mode), else a GUI or console one, wide where only the wide main exists.
pub fn crt_startup(
    mains: [bool; 4],
    gnu: Option<bald_args_pe::Subsystem>,
    subsystem: Option<bald_args_pe::Subsystem>,
    (msvc_entries, lld_link_inference): (bool, bool),
) -> &'static str {
    use bald_args_pe::Subsystem;
    if gnu == Some(Subsystem::NATIVE) {
        "NtProcessStartup"
    } else if gnu == Some(Subsystem::POSIX) {
        "__PosixProcessStartup"
    } else if gnu == Some(Subsystem::WINDOWS_CE) {
        "WinMainCRTStartup"
    } else if bald_pe_driver_types::is_gui_subsystem(subsystem)
        || (lld_link_inference && infer_subsystem(mains) == Some(SUBSYSTEM_GUI))
    {
        if msvc_entries && !mains[2] && mains[3] { "wWinMainCRTStartup" } else { "WinMainCRTStartup" }
    } else if msvc_entries && !mains[0] && mains[1] {
        "wmainCRTStartup"
    } else {
        "mainCRTStartup"
    }
}
/// Infer lld-link's executable subsystem from its entry-point definitions.
pub fn infer_subsystem([main, wmain, win_main, w_win_main]: [bool; 4]) -> Option<u16> {
    if main || wmain {
        Some(SUBSYSTEM_CONSOLE)
    } else if win_main || w_win_main {
        Some(SUBSYSTEM_GUI)
    } else {
        None
    }
}
/// Ambiguities reported once, after CRT entry and subsystem inference settle.
pub fn inference_warnings(
    mains: [bool; 4],
    subsystem: Option<u16>,
    default_entry: bool,
) -> Vec<bald_pe_warning::Warning> {
    let [main, wmain, win_main, w_win_main] = mains;
    let mut warnings = Vec::new();
    if subsystem.is_none() && (main || wmain) && (win_main || w_win_main) {
        warnings.push(
            format!(
                "found {} and {}; defaulting to /subsystem:console",
                if main { "main" } else { "wmain" },
                if win_main { "WinMain" } else { "wWinMain" }
            )
            .into(),
        );
    }
    if default_entry {
        let pair = match subsystem.or_else(|| infer_subsystem(mains)) {
            Some(SUBSYSTEM_CONSOLE) if main && wmain => Some(("wmain", "main")),
            Some(SUBSYSTEM_GUI) if win_main && w_win_main => Some(("wWinMain", "WinMain")),
            _ => None,
        };
        if let Some((wide, narrow)) = pair {
            warnings.push(format!("found both {wide} and {narrow}; using latter").into());
        }
    }
    warnings
}
/// link.exe's LNK4272 for each library whose members are for another machine
/// than the image: it can resolve nothing, which otherwise shows only as
/// undefined symbols (LLD #38313). x64 and ARM64 libraries mix in ARM64EC and
/// ARM64X links.
pub fn machine_conflicts(
    target: Option<u16>,
    paths: &[std::path::PathBuf],
    datas: &[&[u8]],
) -> Vec<bald_pe_warning::Warning> {
    let name = |machine: u16| match machine {
        0x14c => "x86".to_owned(),
        0x8664 => "x64".to_owned(),
        0x1c4 => "ARM".to_owned(),
        0xaa64 => "ARM64".to_owned(),
        0xa641 => "ARM64EC".to_owned(),
        0xa64e => "ARM64X".to_owned(),
        other => format!("{other:#x}"),
    };
    let Some(target) = target.filter(|&machine| machine != bald_coff_types::IMAGE_FILE_MACHINE_UNKNOWN) else {
        return Vec::new();
    };
    let hybrid = |machine: u16| matches!(machine, 0x8664 | 0xaa64 | 0xa641 | 0xa64e);
    (paths.iter().zip(datas))
        .filter(|(_, data)| data.starts_with(b"!<arch>\n"))
        .filter_map(|(path, data)| {
            let found = bald_pe_library_machine::library_data_machine(data)?;
            (found != target && found != u16::MAX && !(hybrid(found) && hybrid(target))).then(|| {
                let (found, target) = (name(found), name(target));
                format!("{}: library machine type {found} conflicts with target machine type {target}", path.display())
                    .into()
            })
        })
        .collect()
}
/// The entry of a 32-bit x86 link, which decorates C names with `_`. A
/// default entry (`defaulted`) is the CRT's: GNU ld's `_` plus its name, with
/// `@12` for a DLL's stdcall entry; lld-link's MSVC CRT names its DLL entry
/// `__DllMainCRTStartup@12` (MinGW's under -lldmingw). A named entry is
/// GNU ld's verbatim and lld-link's decorated.
pub fn i386_entry(entry: &str, defaulted: bool, dll: bool, msvc: bool, lld_link: bool, ld_lld: bool) -> String {
    let entry = if ld_lld && !defaulted { entry.strip_prefix('_').unwrap_or(entry) } else { entry };
    match (defaulted, dll, lld_link || ld_lld) {
        (true, true, _) if msvc => "__DllMainCRTStartup@12".to_owned(),
        (true, true, _) => "_DllMainCRTStartup@12".to_owned(),
        (false, _, false) => entry.to_owned(),
        _ if entry.starts_with('?') || entry == "__ImageBase" => entry.to_owned(),
        _ => format!("_{entry}"),
    }
}

/// Which of `main`, `wmain`, `WinMain` and `wWinMain` the command line's
/// objects or the archives define: in lld-link mode, only those read before
/// the entry root, from which lld-link infers it.
pub fn main_definitions(
    eager: &mut Option<[bool; 4]>,
    cache: &mut bald_pe_extract_types::ExtractionCache<'_>,
    i386: bool,
) -> [bool; 4] {
    bald_par::temp_root(|par| main_definitions_in(par, eager, cache, i386))
}

fn main_definitions_in(
    par: &Par,
    eager: &mut Option<[bool; 4]>,
    cache: &mut bald_pe_extract_types::ExtractionCache<'_>,
    i386: bool,
) -> [bool; 4] {
    const PLAIN: [&[u8]; 4] = [b"main", b"wmain", b"WinMain", b"wWinMain"];
    // i386's cdecl and stdcall spellings.
    const I386: [&[u8]; 4] = [b"_main", b"_wmain", b"_WinMain@16", b"_wWinMain@16"];
    let names = if i386 { I386 } else { PLAIN };
    let matches = |symbol: &[u8], index: usize| {
        let base = if i386 && index >= 2 { &names[index][..names[index].len() - 3] } else { names[index] };
        let stem = base.strip_prefix(b"_").unwrap_or(base);
        let lead = symbol.strip_prefix(b"?").or_else(|| symbol.strip_prefix(b"@")).unwrap_or(symbol);
        symbol == base
            || symbol == names[index]
            || (symbol.starts_with(base) || lead.starts_with(stem))
                && bald_pe_write_types::find_mangle_bytes(base, i386, false, [symbol]).is_some()
    };
    let mark = |symbol: &[u8], found: &mut [bool; 4]| {
        let lead = symbol.strip_prefix(b"?").or_else(|| symbol.strip_prefix(b"@")).unwrap_or(symbol);
        let lead = if i386 { lead.strip_prefix(b"_").unwrap_or(lead) } else { lead };
        let index = match lead {
            [b'm', ..] => 0,
            [b'w', b'm', ..] => 1,
            [b'W', ..] => 2,
            [b'w', b'W', ..] => 3,
            _ => return,
        };
        if !found[index] {
            found[index] = matches(symbol, index);
        }
    };
    let or = |a: [bool; 4], b: [bool; 4]| std::array::from_fn(|i| a[i] | b[i]);
    // Proving the absent entries absent reads every symbol: in parallel.
    let eager = eager.get_or_insert_with(|| {
        par.iter(&cache.object_slots)
            .map(|&slot| {
                let object = &cache.objects[&(slot, u64::MAX)];
                let mut found = [false; 4];
                for symbol in &object.symbols {
                    if symbol.storage_class == IMAGE_SYM_CLASS_EXTERNAL && symbol.section_number > 0
                        || symbol.storage_class == bald_coff_types::IMAGE_SYM_CLASS_WEAK_EXTERNAL
                    {
                        mark(object.symbol_name(symbol), &mut found);
                    }
                }
                found
            })
            .reduce(|| [false; 4], or)
    });
    let mut found = *eager;
    if found != [true; 4] {
        // An archive's index never changes: scan each one once (a restart's
        // second scan of every name was a third of the time between rounds).
        let new: Vec<usize> =
            cache.archives.keys().copied().filter(|slot| !cache.entry_archives.contains_key(slot)).collect();
        let scanned: Vec<(usize, [bool; 4])> = par
            .iter(&new)
            .map_par(|par, &slot| {
                let index = &cache.archives[&slot].index;
                let found = par
                    .iter(index.as_slice())
                    .fold(
                        || [false; 4],
                        |mut found, &(name, _)| {
                            mark(name, &mut found);
                            found
                        },
                    )
                    .reduce(|| [false; 4], or);
                (slot, found)
            })
            .collect();
        cache.entry_archives.extend(scanned);
        // lld-link infers the entry from the libraries it has read by then,
        // not from those only a member the entry pulls names.
        let archive = |slot: &usize| cache.entry_archives.get(slot).copied().unwrap_or_default();
        found = match &cache.stage_one {
            Some((_, slots)) => slots.iter().map(archive).fold(found, or),
            None => cache.archives.keys().map(archive).fold(found, or),
        };
    }
    found
}
