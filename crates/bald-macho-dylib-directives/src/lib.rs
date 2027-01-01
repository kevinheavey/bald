//! `$ld$` directives in a dylib's exports, which change what the library
//! exports, or under which install name, for one deployment target, as
//! ld64 and lld's `DylibFile::handleLDSymbol` apply them.

use bald_macho_dylib::MachoDylib;
use rustc_hash::{FxHashMap, FxHashSet};
use std::ops::Range;

/// The target the directives are matched against: its `PLATFORM_*` number
/// and minimum OS version, packed like a dylib version.
#[derive(Clone, Copy)]
pub struct Target {
    pub platform: u32,
    pub min_os: u32,
    /// Directives of a binary dylib, not a text stub: ld64 matches their
    /// `os` condition as text, against the macOS target's major.minor only.
    pub binary: bool,
}

impl Target {
    /// The target for the directives of the library file `data`.
    pub fn of(platform: u32, min_os: u32, data: &[u8]) -> Self {
        Self { platform, min_os, binary: !bald_macho_dylib::is_tbd(data) }
    }
}

/// What a `$ld$<action>$...` directive does.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    Hide,
    Add,
    InstallName,
    Previous,
}

impl Action {
    fn of(action: &str) -> Option<Self> {
        Some(match action {
            "hide" => Self::Hide,
            "add" => Self::Add,
            "install_name" => Self::InstallName,
            "previous" => Self::Previous,
            _ => return None,
        })
    }
}

/// A dotted version packed into 16 major, 8 minor and 8 patch bits.
fn version(text: &str) -> Option<u32> {
    let mut parts = text.split('.');
    let mut field = |max: u32| match parts.next() {
        None => Some(0),
        Some(part) => part.parse::<u32>().ok().filter(|&n| n <= max),
    };
    let packed = (field(0xffff)? << 16) | (field(0xff)? << 8) | field(0xff)?;
    parts.next().is_none().then_some(packed)
}

/// `os<version>$<rest>` when the version is the target's.
fn for_target(text: &str, target: Target) -> Option<&str> {
    let (condition, rest) = text.strip_prefix("os")?.split_once('$')?;
    if target.binary {
        // ld64 compares `$os<major>.<minor>$`, with 0.0 off macOS.
        let os = if target.platform == 1 { target.min_os } else { 0 };
        return (condition == format!("{}.{}", os >> 16, (os >> 8) & 0xff)).then_some(rest);
    }
    (version(condition)? == target.min_os).then_some(rest)
}

/// Apply `dylib`'s `$ld$` directives for `target` and drop them from its
/// exports: `hide` drops a name, `add` adds one, `install_name` and a
/// `previous` without a symbol rename the library (or the inlined library
/// listing it), and a `previous` with one moves that name to the library
/// it names, returned as libraries of their own. Costs a prefix check per
/// export when there are none.
pub fn apply(dylib: &mut MachoDylib, target: Target) -> Vec<MachoDylib> {
    apply_with_hidden(dylib, target, &[]).0
}

/// Also retain suppressed names for re-exports loaded after the directives.
/// `separate` says which inlined libraries (none beyond its end) are linked
/// as libraries of their own: what `dylib` hides, they still export.
pub fn apply_with_hidden(
    dylib: &mut MachoDylib,
    target: Target,
    separate: &[bool],
) -> (Vec<MachoDylib>, FxHashSet<Vec<u8>>) {
    if !dylib.exports.iter().any(|name| name.starts_with(b"$ld$")) {
        return (Vec::new(), FxHashSet::default());
    }
    // Names hidden by the library's own directives, which hide them
    // in all that it exports, then by each inlined document's, which hide only that
    // document's exports.
    let mut hidden: Vec<FxHashSet<Vec<u8>>> = vec![FxHashSet::default(); dylib.inlined.len() + 1];
    let mut added: Vec<(usize, Vec<u8>)> = Vec::new();
    let mut moved = Moved::default();
    // Which document lists the export: None for the library's own.
    let document =
        |dylib: &MachoDylib, index: usize| (dylib.inlined.iter()).position(|inlined| inlined.exports.contains(&index));
    for index in 0..dylib.exports.len() {
        let Some(directive) = dylib.exports[index].strip_prefix(b"$ld$") else {
            continue;
        };
        // Stubs such as Foundation's carry tens of thousands of `previous`
        // directives, nearly all for other versions: skip those unparsed.
        if let Some(rest) = directive.strip_prefix(b"previous$")
            && !previous_may_apply(rest, target)
        {
            continue;
        }
        let Ok(directive) = std::str::from_utf8(directive) else {
            continue;
        };
        let directive = directive.to_owned();
        // Unknown actions are only dropped from the exports, as ld64 drops them.
        let Some((action, rest)) = directive.split_once('$').and_then(|(a, rest)| Some((Action::of(a)?, rest))) else {
            continue;
        };
        let doc = document(dylib, index);
        // A document nothing re-exports is no part of the library.
        if doc.is_some_and(|doc| !dylib.inlined[doc].reexported) {
            continue;
        }
        if let Some(field) = invalid_version(action, rest, target) {
            dylib.warnings.push(format!(
                "{}: failed to parse {field} version, symbol '$ld${directive}' ignored",
                dylib.install_name
            ));
            continue;
        }
        match action {
            Action::Hide => {
                let name = if rest.starts_with("os") { for_target(rest, target) } else { Some(rest) };
                hidden[doc.map_or(0, |doc| doc + 1)].extend(name.map(|name| name.as_bytes().to_vec()));
            }
            Action::Add => added.extend(for_target(rest, target).map(|name| (index, name.into()))),
            Action::InstallName => {
                if let Some(name) = for_target(rest, target) {
                    match doc {
                        Some(doc) => dylib.inlined[doc].install_name = name.into(),
                        None => dylib.install_name = name.into(),
                    }
                }
            }
            Action::Previous => {
                previous(dylib, doc, rest, target, &mut hidden[doc.map_or(0, |doc| doc + 1)], &mut moved)
            }
        }
    }
    let (own, scoped) = hidden.split_first().expect("the library's own set");
    let inlined = &dylib.inlined;
    // Whether the library, or the inlined document listing the export at
    // `index` of `range_of`, hides `name`.
    let hidden_by = |name: &[u8], index: usize, range_of: fn(&bald_macho_dylib::Inlined) -> &Range<usize>| {
        let document = inlined.iter().position(|inlined| range_of(inlined).contains(&index));
        let whole = !document.is_some_and(|document| separate.get(document) == Some(&true));
        whole && own.contains(name) || document.is_some_and(|document| scoped[document].contains(name))
    };
    // In the order of the exports, at most one for each.
    let mut added = added.into_iter().peekable();
    let exports = std::mem::take(&mut dylib.exports);
    let mut kept = Vec::with_capacity(exports.len());
    // Each old index's position in the new list, and the new length.
    let mut map = Vec::with_capacity(exports.len() + 1);
    for (index, name) in exports.into_iter().enumerate() {
        map.push(kept.len());
        kept.extend(added.next_if(|&(at, _)| at == index).map(|(_, name)| name));
        if !name.starts_with(b"$ld$") && !hidden_by(&name, index, |doc| &doc.exports) {
            kept.push(name);
        }
    }
    map.push(kept.len());
    dylib.exports = kept;
    let remap = |range: &Range<usize>, map: &[usize]| map[range.start]..map[range.end];
    dylib.own_exports = map[dylib.own_exports.min(map.len() - 1)];
    let weak = std::mem::take(&mut dylib.weak_exports);
    let mut weak_kept = Vec::with_capacity(weak.len());
    let mut weak_map = Vec::with_capacity(weak.len() + 1);
    for (index, name) in weak.into_iter().enumerate() {
        weak_map.push(weak_kept.len());
        if !hidden_by(&name, index, |doc| &doc.weak_exports) {
            weak_kept.push(name);
        }
    }
    weak_map.push(weak_kept.len());
    dylib.weak_exports = weak_kept;
    for inlined in &mut dylib.inlined {
        inlined.exports = remap(&inlined.exports, &map);
        inlined.weak_exports = remap(&inlined.weak_exports, &weak_map);
    }
    let own = hidden.swap_remove(0);
    (moved.libraries, own)
}

// VersionTuple accepts up to four decimal components, with unsigned wrapping.
// Do not diagnose valid versions merely because they exceed our packed format.
fn valid_version(text: &str) -> bool {
    text.split('.').count() <= 4
        && text.split('.').all(|field| !field.is_empty() && field.bytes().all(|b| b.is_ascii_digit()))
}

fn invalid_version(action: Action, rest: &str, target: Target) -> Option<&'static str> {
    match action {
        Action::InstallName => {
            let condition = rest.split('$').next().unwrap_or("");
            (!condition.strip_prefix("os").is_some_and(valid_version)).then_some("os")
        }
        Action::Hide if rest.starts_with("os") => {
            (!valid_version(rest[2..].split('$').next().unwrap_or(""))).then_some("hidden")
        }
        Action::Previous => {
            let fields: Vec<_> = rest.splitn(6, '$').collect();
            if fields.get(2).and_then(|p| p.parse::<u32>().ok()) != Some(target.platform) {
                return None;
            }
            for (index, name) in [(3, "start"), (4, "end")] {
                if !fields.get(index).is_some_and(|v| valid_version(v)) {
                    return Some(name);
                }
            }
            if let (Some(start), Some(end)) = (version(fields[3]), version(fields[4]))
                && (target.min_os < start || target.min_os >= end)
            {
                return None;
            }
            (!fields[1].is_empty() && !valid_version(fields[1])).then_some("compatibility")
        }
        Action::Hide | Action::Add => None,
    }
}

/// Whether a `previous` directive can act or warn for `target`: not when
/// it names another platform, or valid versions whose range excludes the
/// target, which `invalid_version` and `previous` both pass over.
fn previous_may_apply(rest: &[u8], target: Target) -> bool {
    // `rest` is `name$compatibility$platform$start$end$symbol$`. Its fields
    // are found by their `$`s, as `splitn(6, '$')` splits them, not read as
    // text: Foundation's stub has tens of thousands.
    let mut dollars = memchr::memchr_iter(b'$', rest);
    let (Some(_), Some(compatibility_end)) = (dollars.next(), dollars.next()) else {
        return false;
    };
    let ends = [dollars.next(), dollars.next(), dollars.next()];
    let field = |after: usize, end: Option<usize>| &rest[after + 1..end.unwrap_or(rest.len())];
    if parse_u32(field(compatibility_end, ends[0])) != Some(target.platform) {
        return false;
    }
    let start = ends[0].map(|after| field(after, ends[1]));
    let end = ends[1].map(|after| field(after, ends[2]));
    match (start.and_then(packed_version), end.and_then(packed_version)) {
        (Some(start), Some(end)) => start <= target.min_os && target.min_os < end,
        _ => true,
    }
}

/// `str::parse::<u32>`, on bytes: an optional `+`, then decimal digits.
fn parse_u32(text: &[u8]) -> Option<u32> {
    let digits = text.strip_prefix(b"+").unwrap_or(text);
    if digits.is_empty() {
        return None;
    }
    digits.iter().try_fold(0u32, |value, &byte| {
        byte.is_ascii_digit().then_some(())?;
        value.checked_mul(10)?.checked_add(u32::from(byte - b'0'))
    })
}

/// `version` of a field `valid_version` accepts, on bytes.
fn packed_version(text: &[u8]) -> Option<u32> {
    let mut parts = text.split(|&byte| byte == b'.');
    let mut field = |max: u32| match parts.next() {
        None => Some(0),
        Some(part) => {
            (!part.is_empty() && part.iter().all(u8::is_ascii_digit)).then_some(())?;
            parse_u32(part).filter(|&n| n <= max)
        }
    };
    let packed = (field(0xffff)? << 16) | (field(0xff)? << 8) | field(0xff)?;
    parts.next().is_none().then_some(packed)
}

/// The libraries that `previous` directives move names to.
#[derive(Default)]
struct Moved {
    libraries: Vec<MachoDylib>,
    /// Where each is, by its install name: one library can name thousands.
    by_name: FxHashMap<String, usize>,
    /// The names of `MachoDylib::thread_local_exports`, once one is asked for.
    thread_locals: Option<FxHashSet<Vec<u8>>>,
}

/// `$ld$previous$<install name>$<compatibility version>$<platform>$<start>$<end>$<symbol>$`:
/// from `start` up to, not including, `end` on `platform`, the symbol (or,
/// with none, the whole library) was in the library `install name`.
fn previous(
    dylib: &mut MachoDylib,
    doc: Option<usize>,
    rest: &str,
    target: Target,
    hidden: &mut FxHashSet<Vec<u8>>,
    moved: &mut Moved,
) {
    let mut fields = rest.splitn(6, '$');
    let (Some(install), Some(compat), Some(platform), Some(start), Some(end)) =
        (fields.next(), fields.next(), fields.next(), fields.next(), fields.next())
    else {
        return;
    };
    let symbol = fields.next().unwrap_or("");
    let symbol = symbol.rsplit_once('$').map_or(symbol, |(symbol, _)| symbol);
    if platform.parse::<u32>().ok() != Some(target.platform) {
        return;
    }
    let (Some(start), Some(end)) = (version(start), version(end)) else {
        return;
    };
    if target.min_os < start || target.min_os >= end {
        return;
    }
    let (current, compatibility) = match doc {
        Some(doc) => {
            let inlined = &dylib.inlined[doc];
            (inlined.current_version, inlined.compatibility_version)
        }
        None => (dylib.current_version, dylib.compatibility_version),
    };
    let compat = if compat.is_empty() {
        None
    } else {
        match version(compat) {
            Some(compat) => Some(compat),
            None => return,
        }
    };
    if symbol.is_empty() {
        let compat = compat.unwrap_or(compatibility);
        match doc {
            Some(doc) => {
                let inlined = &mut dylib.inlined[doc];
                inlined.install_name = install.into();
                inlined.compatibility_version = compat;
            }
            None => {
                dylib.install_name = install.into();
                dylib.compatibility_version = compat;
            }
        }
        return;
    }
    hidden.insert(symbol.as_bytes().to_vec());
    let thread_locals = moved
        .thread_locals
        .get_or_insert_with(|| dylib.thread_local_exports.iter().map(|name| name.to_vec()).collect());
    let thread_local = thread_locals.contains(symbol.as_bytes());
    let library = match moved.by_name.get(install) {
        Some(&index) => &mut moved.libraries[index],
        None => {
            moved.by_name.insert(install.to_owned(), moved.libraries.len());
            moved.libraries.push(MachoDylib {
                app_extension_unsafe: dylib.app_extension_unsafe,
                warnings: Vec::new(),
                dead_strippable: dylib.dead_strippable,
                thread_local_exports: Vec::new(),
                install_name: install.into(),
                exports: Vec::new(),
                weak_exports: Vec::new(),
                reexported: Vec::new(),
                compatibility_version: compat.unwrap_or(compatibility),
                current_version: compat.unwrap_or(current),
                own_exports: 0,
                inlined: Vec::new(),
                allowable_clients: Vec::new(),
                parent_umbrella: None,
                flat_inherited: Vec::new(),
            });
            moved.libraries.last_mut().unwrap()
        }
    };
    if thread_local {
        library.thread_local_exports.push(symbol.as_bytes().to_vec());
    }
    library.exports.push(symbol.as_bytes().to_vec());
    library.own_exports = library.exports.len();
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The byte parse agrees with reading the fields as text.
    #[test]
    fn previous_fields_parse_as_text_does() {
        fn as_text(rest: &str, target: Target) -> bool {
            let mut fields = rest.splitn(6, '$');
            let (_, _, platform, start, end) =
                (fields.next(), fields.next(), fields.next(), fields.next(), fields.next());
            if platform.and_then(|platform| platform.parse::<u32>().ok()) != Some(target.platform) {
                return false;
            }
            let parsed = |field: Option<&str>| field.filter(|field| valid_version(field)).and_then(version);
            match (parsed(start), parsed(end)) {
                (Some(start), Some(end)) => start <= target.min_os && target.min_os < end,
                _ => true,
            }
        }
        let target = Target { platform: 1, min_os: 13 << 16, binary: false };
        for rest in [
            "/L$1.0$1$10.9$12.0$_s$",
            "/L$1.0$1$10.9$14.0$_s$",
            "/L$1.0$1$13$13.0.1$_s$",
            "/L$1.0$1$12.9.9$13$_s$",
            "/L$1.0$6$7.0$15.0$_s$",
            "/L$1.0$+1$10.9$14.0$_s$",
            "/L$1.0$01$10.9$14.0$_s$",
            "/L$1.0$1",
            "/L$1.0$1$",
            "/L$1.0$1$10.9",
            "/L$1.0$1$10.9$",
            "/L$1.0$1$$14.0$_s$",
            "/L$1.0$1$1.2.3.4$14.0$_s$",
            "/L$1.0$1$1.2.3.4.5$14.0$_s$",
            "/L$1.0$1$99999999999$14.0$_s$",
            "/L$1.0$1$65536$14.0$_s$",
            "/L$1.0$1$10.256$14.0$_s$",
            "/L$1.0$1$+10$14.0$_s$",
            "/L$1.0$1$10.$14.0$_s$",
            "/L$1.0$$10.9$14.0$_s$",
            "/L$1.0",
            "/L",
            "",
        ] {
            assert_eq!(previous_may_apply(rest.as_bytes(), target), as_text(rest, target), "{rest}");
        }
    }

    fn stub(exports: &[&str]) -> MachoDylib {
        MachoDylib {
            app_extension_unsafe: false,
            warnings: Vec::new(),
            dead_strippable: false,
            thread_local_exports: Vec::new(),
            install_name: "/usr/lib/libldm.dylib".into(),
            exports: exports.iter().map(|name| name.as_bytes().to_vec()).collect(),
            weak_exports: Vec::new(),
            reexported: Vec::new(),
            compatibility_version: 0x1_0000,
            current_version: 0x1_0000,
            own_exports: exports.len(),
            inlined: Vec::new(),
            allowable_clients: Vec::new(),
            parent_umbrella: None,
            flat_inherited: Vec::new(),
        }
    }

    const MACOS_13: Target = Target { platform: 1, min_os: 13 << 16, binary: false };

    fn names(dylib: &MachoDylib) -> Vec<&str> {
        (dylib.exports.iter()).map(|name| std::str::from_utf8(name).unwrap()).collect()
    }

    #[test]
    fn hide_add_and_install_name_match_the_target_version() {
        let directives = [
            "_crfn",
            "_crfn2",
            "$ld$hide$os13.0$_crfn2",
            "$ld$hide$os12.0$_crfn",
            "$ld$install_name$os13$/usr/lib/libnewname.dylib",
            "$ld$add$os13.0$_added",
            "$ld$add$os14.0$_later",
        ];
        let mut dylib = stub(&directives);
        assert!(apply(&mut dylib, MACOS_13).is_empty());
        assert_eq!(names(&dylib), ["_crfn", "_added"]);
        assert_eq!(dylib.own_exports, 2);
        assert_eq!(dylib.install_name, "/usr/lib/libnewname.dylib");

        let mut other = stub(&directives);
        let macos_12 = Target { min_os: 12 << 16, ..MACOS_13 };
        apply(&mut other, macos_12);
        assert_eq!(names(&other), ["_crfn2"]);
        assert_eq!(other.install_name, "/usr/lib/libldm.dylib");
    }

    #[test]
    fn many_added_names_take_the_places_of_their_directives() {
        // Minutes if each export looks for itself among them.
        const COUNT: usize = 300_000;
        let directives: Vec<String> = (0..COUNT)
            .map(|index| match index % 3 {
                0 => format!("$ld$add$os13.0$_{index}"),
                1 => format!("$ld$add$os12.0$_{index}"),
                _ => format!("_{index}"),
            })
            .collect();
        let mut dylib = stub(&directives.iter().map(String::as_str).collect::<Vec<_>>());
        apply(&mut dylib, MACOS_13);
        let expected: Vec<String> =
            (0..COUNT).filter(|index| index % 3 != 1).map(|index| format!("_{index}")).collect();
        assert_eq!(names(&dylib), expected);
    }

    /// ld64 matches a binary dylib's `os` condition as `<major>.<minor>`
    /// text against the macOS target, and against `0.0` on other platforms.
    #[test]
    fn binary_dylib_conditions_match_major_minor_text() {
        let directives = ["_a", "_b", "_c", "$ld$hide$os13.4$_a", "$ld$hide$os13.4.0$_b", "$ld$hide$os13$_c"];
        let macos_13_4_1 = Target { platform: 1, min_os: (13 << 16) | (4 << 8) | 1, binary: true };
        let mut dylib = stub(&directives);
        apply(&mut dylib, macos_13_4_1);
        assert_eq!(names(&dylib), ["_b", "_c"]);
        let mut text = stub(&directives);
        apply(&mut text, Target { binary: false, ..macos_13_4_1 });
        assert_eq!(names(&text), ["_a", "_b", "_c"]);
        let mut ios = stub(&directives);
        apply(&mut ios, Target { platform: 2, ..macos_13_4_1 });
        assert_eq!(names(&ios), ["_a", "_b", "_c"]);
    }

    #[test]
    fn previous_moves_a_symbol_or_renames_the_library() {
        let mut dylib = stub(&[
            "_crfn",
            "_other",
            "$ld$previous$/usr/lib/libprevold.dylib$$1$10.0$14.0$_crfn$",
            "$ld$previous$/usr/lib/libios.dylib$$2$10.0$14.0$_other$",
        ]);
        let moved = apply(&mut dylib, MACOS_13);
        assert_eq!(names(&dylib), ["_other"]);
        assert_eq!(moved.len(), 1);
        assert_eq!(moved[0].install_name, "/usr/lib/libprevold.dylib");
        assert_eq!(names(&moved[0]), ["_crfn"]);

        let mut whole = stub(&["_crfn", "$ld$previous$/usr/lib/libold.dylib$1.2$1$10$13.1$$"]);
        assert!(apply(&mut whole, MACOS_13).is_empty());
        assert_eq!(names(&whole), ["_crfn"]);
        assert_eq!(whole.install_name, "/usr/lib/libold.dylib");
        assert_eq!(whole.compatibility_version, 0x1_0200);

        // Outside [start, end) nothing changes but the directive's removal.
        let mut late = stub(&["_crfn", "$ld$previous$/usr/lib/libold.dylib$$1$10$13$$"]);
        apply(&mut late, MACOS_13);
        assert_eq!(late.install_name, "/usr/lib/libldm.dylib");
        assert_eq!(names(&late), ["_crfn"]);
    }

    /// A moved name stays thread-local, and each is looked up once.
    #[test]
    fn moved_names_keep_their_thread_locals() {
        const NAMES: usize = 100_000;
        let directives: Vec<_> =
            (0..NAMES).map(|i| format!("$ld$previous$/usr/lib/libmoved{}.dylib$$1$10.0$14.0$_s{i}$", i % 2)).collect();
        let symbols: Vec<_> = (0..NAMES).map(|i| format!("_s{i}")).collect();
        let mut dylib = stub(&symbols.iter().chain(&directives).map(String::as_str).collect::<Vec<_>>());
        dylib.thread_local_exports = (0..NAMES).filter(|i| i % 4 < 2).map(|i| format!("_s{i}").into_bytes()).collect();
        let moved = apply(&mut dylib, MACOS_13);
        assert_eq!(moved.len(), 2);
        for (library, moved) in moved.iter().enumerate() {
            let expected: Vec<_> = (library..NAMES).step_by(4).map(|i| format!("_s{i}").into_bytes()).collect();
            assert_eq!(moved.thread_local_exports.iter().map(|name| name.to_vec()).collect::<Vec<_>>(), expected);
        }
    }

    #[test]
    fn previous_finds_one_library_among_many() {
        const LIBRARIES: usize = 30_000;
        let directives: Vec<String> = (0..2 * LIBRARIES)
            .map(|i| format!("$ld$previous$/usr/lib/libmoved{}.dylib$$1$10.0$14.0$_s{i}$", i % LIBRARIES))
            .collect();
        let symbols: Vec<String> = (0..2 * LIBRARIES).map(|i| format!("_s{i}")).collect();
        let mut dylib = stub(&symbols.iter().chain(&directives).map(String::as_str).collect::<Vec<_>>());
        let start = std::time::Instant::now();
        let moved = apply(&mut dylib, MACOS_13);
        assert!(start.elapsed().as_secs() < 10, "{:?}", start.elapsed());
        assert_eq!(moved.len(), LIBRARIES);
        for (i, library) in moved.iter().enumerate() {
            assert_eq!(library.install_name, format!("/usr/lib/libmoved{i}.dylib"));
            assert_eq!(names(library), [symbols[i].as_str(), &symbols[LIBRARIES + i]]);
        }
    }

    #[test]
    fn previous_for_other_versions_is_dropped_and_malformed_versions_warn() {
        let mut dylib = stub(&[
            "_crfn",
            "$ld$previous$/usr/lib/libold.dylib$$1$10.0$10.5$_crfn$",
            "$ld$previous$/usr/lib/libold.dylib$$1$ten$14.0$_crfn$",
        ]);
        assert!(apply(&mut dylib, MACOS_13).is_empty());
        assert_eq!(names(&dylib), ["_crfn"]);
        assert_eq!(dylib.warnings.len(), 1);
        assert!(dylib.warnings[0].contains("failed to parse start version"));
    }
}
