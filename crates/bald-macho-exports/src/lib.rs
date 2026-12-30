use bald_macho_core::{Def, MachoPlacements, OutSec, OutputMode};
use bald_macho_dyld::Export;
use bald_macho_ids::{AtomId, InputSectionId, InputSymbolId, ObjectId};
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::common::Symbol as CommonSymbol;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, NameTable, ObjectNames};
use bald_macho_types::{Nlist64, S_THREAD_LOCAL_VARIABLES, SECTION_TYPE};
use bald_symbol_pattern::bytes::{BytePattern, PatternSet};
use rustc_hash::{FxHashMap, FxHashSet};

pub struct ExportInputs<'a, 'image> {
    pub objects: &'a [MachoObject<'a>],
    pub placements: &'a MachoPlacements,
    pub sections: &'image [OutSec],
    pub globals: &'a NameMap<Def>,
    /// Weak names resolution found hidden.
    pub hidden_weak: &'a NameSet,
    pub object_names: &'a ObjectNames,
    pub common_symbols: &'a [CommonSymbol],
    pub names: &'a NameTable<'a>,
    pub aliases: &'a [(String, String)],
    pub exported: Option<&'a [BytePattern]>,
    pub unexported: Option<&'a [BytePattern]>,
    /// Names linked dylibs export as weak definitions.
    pub dylib_weak_exports: &'a FxHashSet<&'a [u8]>,
    pub mode: OutputMode,
    /// `-export_dynamic`: an executable exports Rust's mangled names too.
    pub export_dynamic: bool,
    /// The image's base address; see `HeaderOptions::base`.
    pub base: u64,
}

pub struct Exports<'a> {
    /// Exported strong definitions replacing weak definitions in linked dylibs.
    pub strong_overrides: Vec<&'a [u8]>,
    pub exports: Vec<Export<'a>>,
    /// The image exports weak definitions. Strong overrides also participate
    /// in coalescing, but do not by themselves bind to weak definitions.
    pub weak_exports: bool,
}

/// The image's exports. Executables export too: dyld resolves `dlsym`,
/// plugins' flat lookups and weak coalescing against the main image
/// through its trie. All but its strong definitions with Rust's mangled
/// names ([`is_rust_name`]), unless `-export_dynamic` or an export list asks
/// for them: a name with the compiler's hashes in it is none a program or
/// plugin looks up, and a debug build has hundreds of thousands.
pub fn collect<'a>(par: &bald_par::Par, input: &ExportInputs<'a, '_>) -> Exports<'a> {
    if !input.mode.has_dyld() {
        return Exports { exports: Vec::new(), strong_overrides: Vec::new(), weak_exports: false };
    }
    // Names a dylib exports weak are few; only those defined here can be
    // overridden, so the exports are scanned only if one is.
    let overridden: FxHashSet<&[u8]> = (input.dylib_weak_exports.iter().copied())
        .filter(|name| (input.names.find(name)).is_some_and(|name| input.globals.contains_key(&name)))
        .collect();
    let every_name = input.mode.is_dylib_like() || input.export_dynamic || input.exported.is_some();
    let kept = Kept { every_name, overridden: &overridden };
    let mut exports = collect_exports(par, input, kept);
    if !input.mode.is_dylib_like() {
        exports.push(Export {
            name: b"__mh_execute_header",
            addr: 0,
            weak: false,
            kind: bald_macho_dyld::ExportKind::Regular,
            reexport: None,
        });
    }
    filter_exports(&mut exports, input.exported, input.unexported);
    let strong_overrides: Vec<_> = if overridden.is_empty() {
        Vec::new()
    } else {
        exports
            .iter()
            .filter(|export| !export.weak && overridden.contains(export.name))
            .map(|export| export.name)
            .collect()
    };
    let weak_exports = exports.iter().any(|export| export.weak);
    Exports { strong_overrides, exports, weak_exports }
}

/// Which exports stay, before the export lists select names.
#[derive(Clone, Copy)]
struct Kept<'a> {
    every_name: bool,
    /// Names that replace a dylib's weak definition.
    overridden: &'a FxHashSet<&'a [u8]>,
}

impl Kept<'_> {
    #[inline]
    fn keeps(self, export: &Export<'_>) -> bool {
        self.every_name || export.weak || !is_rust_name(export.name) || self.overridden.contains(export.name)
    }
}

/// Whether a Mach-O symbol name (with its leading underscore) is one rustc
/// mangled: `_R` and a path with a crate's disambiguator (v0), or an Itanium
/// path that ends in a 16-digit hash (legacy), either with LLVM's suffix.
pub fn is_rust_name(name: &[u8]) -> bool {
    let Some(name) = name.strip_prefix(b"_") else { return false };
    if let Some(path) = name.strip_prefix(b"_R") {
        return matches!(path.first(), Some(b'C' | b'M' | b'X' | b'Y' | b'N' | b'I'))
            && path.windows(2).any(|pair| pair == b"Cs");
    }
    if !name.starts_with(b"_ZN") {
        return false;
    }
    let mut dots = memchr::memchr_iter(b'.', name);
    let end = dots.find(|&dot| name[dot..].starts_with(b".llvm.")).unwrap_or(name.len());
    let Some(start) = end.checked_sub(20) else { return false };
    name[start..].starts_with(b"17h")
        && name[end - 1] == b'E'
        && name[start + 3..end - 1].iter().all(|digit| matches!(digit, b'0'..=b'9' | b'a'..=b'f'))
}

/// The exports of every definition, less those not `kept`, whose aliases are.
fn collect_exports<'a>(par: &bald_par::Par, input: &ExportInputs<'a, '_>, kept: Kept<'_>) -> Vec<Export<'a>> {
    use rayon::prelude::*;
    let aliased = !input.aliases.is_empty();
    // An alias can stay if its target doesn't.
    let first = Kept { every_name: aliased || kept.every_name, ..kept };
    // Per object in parallel, concatenated in object order.
    let mut exports: Vec<Export<'a>> = par
        .iter(input.objects)
        .enumerate()
        .flat_map_iter(|(object_index, object)| {
            (object.symbols.iter().enumerate()).filter_map(move |(symbol_index, symbol)| {
                object.prefetch_name(symbol_index + 8);
                symbol_export(input, object, symbol, object_index, symbol_index, first)
            })
        })
        .collect();
    for symbol in input.common_symbols {
        if !symbol.private {
            exports.push(Export {
                name: &input.names[symbol.name],
                addr: symbol.address - input.base,
                weak: false,
                kind: bald_macho_dyld::ExportKind::Regular,
                reexport: None,
            });
        }
    }
    if aliased {
        add_aliases(input, &mut exports);
        exports.retain(|export| kept.keeps(export));
    }
    exports
}

/// Aliases inherit the chosen target's kind and weakness, but not its
/// visibility: ld64 makes a command-line alias global (an export list may
/// still hide it), even of a hidden definition. Resolve chains in either
/// order.
fn add_aliases<'a>(input: &ExportInputs<'a, '_>, exports: &mut Vec<Export<'a>>) {
    let &ExportInputs { objects, globals, names, aliases, base, .. } = input;
    let capacity = if aliases.len() == 1 { 2 } else { exports.len() + aliases.len() };
    let mut by_name: FxHashMap<&[u8], usize> = FxHashMap::with_capacity_and_hasher(capacity, Default::default());
    for (index, export) in exports.iter().enumerate() {
        if let [(real, alias)] = aliases
            && export.name != real.as_bytes()
            && export.name != alias.as_bytes()
        {
            continue;
        }
        by_name.insert(export.name, index);
    }
    exports.reserve(aliases.len());
    // A worklist, not passes over every alias: an alias waits on its
    // target's name, and resumes once that resolves. A chain of N_INDR
    // symbols or `-alias_list` entries can be tens of thousands long.
    let mut waiting: FxHashMap<&[u8], Vec<usize>> = FxHashMap::default();
    let mut queue: std::collections::VecDeque<usize> = (0..aliases.len()).collect();
    let mut hidden: FxHashMap<ObjectId, Definitions<'_>> = FxHashMap::default();
    while let Some(index) = queue.pop_front() {
        let (real, alias) = &aliases[index];
        if by_name.contains_key(alias.as_bytes()) {
            continue;
        }
        let export = 'resolve: {
            if let Some(&index) = by_name.get(real.as_bytes()) {
                break 'resolve Some(Export { name: alias.as_bytes(), ..exports[index] });
            }
            Some({
                match names.find(real.as_bytes()).and_then(|name| globals.get(&name)) {
                    // Synthetic header/DSO-handle definitions and hidden
                    // commons have no input export.
                    Some(&Def::Common { addr }) => {
                        let Some(addr) = addr.checked_sub(base) else {
                            break 'resolve None;
                        };
                        Export {
                            name: alias.as_bytes(),
                            addr,
                            weak: false,
                            kind: bald_macho_dyld::ExportKind::Regular,
                            reexport: None,
                        }
                    }
                    // A hidden definition, which has no export of its own.
                    Some(&Def::Section { obj, sect, value }) => {
                        let object = &objects[obj.index()];
                        let target = (sect, value, real.as_bytes());
                        let Some(symbol_index) = hidden.entry(obj).or_default().find(object, target) else {
                            break 'resolve None;
                        };
                        let Some(export) = section_export(input, obj.index(), symbol_index, alias.as_bytes()) else {
                            break 'resolve None;
                        };
                        export
                    }
                    // A hidden absolute value: the alias exports it.
                    Some(&Def::Absolute { value }) => Export {
                        name: alias.as_bytes(),
                        addr: value,
                        weak: false,
                        kind: bald_macho_dyld::ExportKind::Absolute,
                        reexport: None,
                    },
                    None => break 'resolve None,
                }
            })
        };
        let Some(export) = export else {
            waiting.entry(real.as_bytes()).or_default().push(index);
            continue;
        };
        by_name.insert(alias.as_bytes(), exports.len());
        exports.push(export);
        queue.extend(waiting.remove(alias.as_bytes()).into_iter().flatten());
    }
}

/// What a symbol exports, if it is `kept`, before the command selects names.
#[inline(always)]
fn symbol_export<'a>(
    input: &ExportInputs<'a, '_>,
    object: &'a MachoObject<'a>,
    symbol: &Nlist64,
    object_index: usize,
    symbol_index: usize,
    kept: Kept<'_>,
) -> Option<Export<'a>> {
    if symbol.is_stab() || !symbol.is_ext() || (symbol.is_private_ext() && !symbol.is_weak_def()) {
        return None;
    }
    // Dyld consumes KIND_ABSOLUTE values without adding the base.
    if symbol.is_absolute() {
        let name = input.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
        if !input.globals.contains_key(&name) {
            return None;
        }
        return Some(Export {
            name: object.sym_name(symbol),
            addr: symbol.n_value,
            weak: false,
            kind: bald_macho_dyld::ExportKind::Absolute,
            reexport: None,
        });
    }
    if !symbol.is_defined_sect() {
        return None;
    }
    let section = object.sym_sect[symbol_index];
    // Only the copy resolution chose exports a weak definition, and only if
    // the merged visibility is not hidden.
    if symbol.is_weak_def() {
        let name = input.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
        let chosen = matches!(
            input.globals.get(&name),
            Some(&Def::Section { obj, sect, value })
                if obj.index() == object_index && sect == section && value == symbol.n_value
        );
        if !chosen || input.hidden_weak.contains(&name) {
            return None;
        }
    }
    section_export(input, object_index, symbol_index, object.sym_name(symbol)).filter(|export| kept.keeps(export))
}

/// Lookups in an object's symbol table before they get an index.
const SCANS: usize = 32;

/// A definition's section, value and name.
type Target<'a> = (InputSectionId, u64, &'a [u8]);

/// An object's external definitions, for the aliases of hidden ones.
#[derive(Default)]
struct Definitions<'a> {
    scans: usize,
    /// The first symbol of each, filled after [`SCANS`] lookups.
    index: FxHashMap<Target<'a>, usize>,
}

impl<'a> Definitions<'a> {
    /// The first symbol of `object` that defines `target`.
    fn find(&mut self, object: &'a MachoObject<'_>, target: Target<'_>) -> Option<usize> {
        let mut definitions = (object.symbols.iter().enumerate())
            .filter(|(_, symbol)| symbol.is_defined_sect() && symbol.is_ext())
            .map(|(index, symbol)| (index, (object.sym_sect[index], symbol.n_value, symbol)));
        if self.scans < SCANS {
            self.scans += 1;
            return definitions
                .find(|&(_, (section, value, symbol))| (section, value, object.sym_name(symbol)) == target)
                .map(|(index, _)| index);
        }
        if self.index.is_empty() {
            for (index, (section, value, symbol)) in definitions {
                self.index.entry((section, value, object.sym_name(symbol))).or_insert(index);
            }
        }
        self.index.get(&target).copied()
    }
}

/// The export of a definition in a section, under `name`.
fn section_export<'a>(
    input: &ExportInputs<'a, '_>,
    object_index: usize,
    symbol_index: usize,
    name: &'a [u8],
) -> Option<Export<'a>> {
    let object = &input.objects[object_index];
    let symbol = &object.symbols[symbol_index];
    let section_index = object.sym_sect[symbol_index].index();
    let placement = input.placements.get(AtomId::from_indices_unchecked(object_index, section_index))?;
    let input_section = &object.sections[section_index];
    let output = &input.sections[placement.out_sec.index()];
    // A malformed value outside its section gets no export.
    let address =
        output.addr.checked_add(placement.offset)?.checked_add(symbol.n_value.checked_sub(input_section.addr)?)?;
    Some(Export {
        name,
        // dyld binds directly to the export, without consulting n_desc.
        addr: address.checked_sub(input.base)?
            | u64::from(
                object.cputype == bald_macho_types::CPU_TYPE_ARM
                    && symbol.n_desc & bald_macho_types::N_ARM_THUMB_DEF != 0,
            ),
        weak: symbol.is_weak_def(),
        kind: if output.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES {
            bald_macho_dyld::ExportKind::ThreadLocal
        } else {
            bald_macho_dyld::ExportKind::Regular
        },
        reexport: None,
    })
}

fn filter_exports(exports: &mut Vec<Export<'_>>, exported: Option<&[BytePattern]>, unexported: Option<&[BytePattern]>) {
    if let Some(patterns) = exported {
        let patterns = PatternSet::new(patterns);
        exports.retain(|export| patterns.matches(export.name));
    }
    if let Some(patterns) = unexported {
        let patterns = PatternSet::new(patterns);
        exports.retain(|export| !patterns.matches(export.name));
    }
}

pub struct WeakDefinitionInputs<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub globals: &'a NameMap<Def>,
    pub hidden_weak: &'a NameSet,
    pub object_names: &'a ObjectNames,
    pub names: &'a NameTable<'a>,
    pub aliases: &'a [(String, String)],
    pub exported: Option<&'a [BytePattern]>,
    pub unexported: Option<&'a [BytePattern]>,
    /// Names linked dylibs export as weak definitions.
    pub dylib_weak_exports: &'a FxHashSet<&'a [u8]>,
    pub mode: OutputMode,
}

/// The exported weak definitions dyld may coalesce with another image's copy,
/// so that references to them must be weak-bound. A dylib is loaded into
/// programs that may define the same names, so all of its exported weak
/// definitions count; an executable only competes with the weak exports of
/// the dylibs it links.
pub fn weak_definitions(par: &bald_par::Par, input: &WeakDefinitionInputs<'_>) -> NameSet {
    if !input.mode.has_dyld() || !input.objects.iter().any(|object| object.has_weak_definitions) {
        return NameSet::default();
    }
    use rayon::prelude::*;
    let mut weak: NameSet = {
        par.iter(input.objects)
            .enumerate()
            .filter(|(_, object)| object.has_weak_definitions)
            .flat_map_iter(|(object_index, object)| {
                (object.symbols.iter().enumerate()).filter_map(move |(symbol_index, symbol)| {
                    if symbol.is_stab() || !symbol.is_ext() || !symbol.is_defined_sect() || !symbol.is_weak_def() {
                        return None;
                    }
                    let name =
                        input.object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
                    // Only the copy resolution chose is the definition.
                    let chosen = matches!(
                        input.globals.get(&name),
                        Some(&Def::Section { obj, sect, value })
                            if obj.index() == object_index
                                && sect == object.sym_sect[symbol_index]
                                && value == symbol.n_value
                    );
                    (chosen && !input.hidden_weak.contains(&name)).then_some(name)
                })
            })
            .collect()
    };
    if !weak.is_empty() {
        let aliases = bald_macho_aliases::known(input.aliases, input.names);
        loop {
            let before = weak.len();
            for (real, alias) in &aliases {
                if weak.contains(real) {
                    weak.insert(*alias);
                }
            }
            if weak.len() == before {
                break;
            }
        }
    }
    let exported = input.exported.map(PatternSet::new);
    let unexported = input.unexported.map(PatternSet::new);
    let export_kept = |name: &NameId| {
        let bytes = &input.names[*name];
        exported.as_ref().is_none_or(|patterns| patterns.matches(bytes))
            && unexported.as_ref().is_none_or(|patterns| !patterns.matches(bytes))
    };
    weak.retain(export_kept);
    weak
}

/// A `-flat_namespace` dylib's exported strong definitions: dyld looks each
/// reference up by name in every image, so the dylib's own calls, GOT loads
/// and pointers to them are bound by flat lookup, as ld64.lld makes them
/// interposable. Commons count too, as in ld64 (ld64.lld leaves them out),
/// when the name still resolves to a common that `public_common` says the
/// merge left public: a hidden definition or copy makes it local.
/// Weak definitions are `weak_definitions`' already.
pub fn interposable_definitions(input: &WeakDefinitionInputs<'_>, public_common: impl Fn(NameId) -> bool) -> NameSet {
    if !input.mode.has_dyld() || !input.mode.is_dylib_like() {
        return NameSet::default();
    }
    let mut names = NameSet::default();
    for (object_index, object) in input.objects.iter().enumerate() {
        for (symbol_index, symbol) in object.symbols.iter().enumerate() {
            if symbol.is_stab()
                || !symbol.is_ext()
                || symbol.is_private_ext()
                || !(symbol.is_defined_sect() || symbol.is_common())
                || symbol.is_weak_def()
            {
                continue;
            }
            let name = (input.object_names).get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
            if symbol.is_common()
                && (matches!(input.globals.get(&name), Some(Def::Section { .. } | Def::Absolute { .. }))
                    || !public_common(name))
            {
                continue;
            }
            names.insert(name);
        }
    }
    if !input.aliases.is_empty() {
        let aliases = bald_macho_aliases::known(input.aliases, input.names);
        loop {
            let before = names.len();
            for (real, alias) in &aliases {
                if names.contains(real) {
                    names.insert(*alias);
                }
            }
            if names.len() == before {
                break;
            }
        }
    }
    if input.exported.is_some() || input.unexported.is_some() {
        let policy = bald_macho_link_synthetics::common::IndexedVisibility::new(input.exported, input.unexported, None);
        names.retain(|&name| policy.is_exported(&input.names[name]));
    }
    names
}

#[test]
fn rust_names_are_those_with_the_compilers_hashes() {
    for name in [
        "__RNvCscfCIZuTU3mo_2dl18some_rust_function",
        "__RINvNtCs1_4core3ptr13drop_in_placeE.llvm.123",
        "__ZN4core3ptr13drop_in_place17h0123456789abcdefE",
        "__ZN4core3ptr13drop_in_place17h0123456789abcdefE.llvm.99",
    ] {
        assert!(is_rust_name(name.as_bytes()), "{name}");
    }
    for name in [
        "",
        "_main",
        "_R",
        "__R",
        "__RNvFoo",
        "__Znwm",
        "__ZN3foo3barE",
        "__ZN3foo17h0123456789abcdeXE",
        "__ZN17h0123456789abcdefE3fooEv",
        "_h0123456789abcdefE",
    ] {
        assert!(!is_rust_name(name.as_bytes()), "{name}");
    }
}
