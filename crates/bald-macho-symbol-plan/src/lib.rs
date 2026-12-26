use anyhow::Result;
use bald_macho_core::Def;
use bald_macho_ids::{DylibOrdinal, InputSymbolId, ObjectId};
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::common::Definition as CommonDefinition;
use bald_macho_name_map::{NameMap, NameSet};
use bald_macho_names::{NameId, NameTable, ObjectNames, diagnostic_symbol};
use bald_macho_types::N_WEAK_REF;
use bald_symbol_pattern::bytes::{BytePattern, PatternSet};
use rustc_hash::FxHashSet;
use std::sync::atomic::{AtomicBool, AtomicU8, AtomicU64, Ordering::Relaxed};

pub struct Plan {
    pub alias_warnings: Vec<String>,
    pub globals: NameMap<Def>,
    pub commons: NameMap<CommonDefinition>,
    pub import_aliases: NameMap<NameId>,
    pub alias_common_targets: NameMap<NameId>,
    pub weak_imports: NameSet,
    /// Original undefined references, collected in full only for dead-strip
    /// dylib policy; otherwise just those to dylibs with weak imports.
    pub resolved_imports: Vec<NameId>,
    /// Weak names whose merged visibility is hidden: every copy is private
    /// extern or auto-hidden. They stay out of the exports.
    pub hidden_weak: NameSet,
}

pub struct ResolveInputs<'a, 'n> {
    pub aliases: &'a [(String, String)],
    pub exported: Option<&'a [BytePattern]>,
    pub objects: &'a [MachoObject<'a>],
    pub base: u64,
    /// `__mh_execute_header`, `__mh_dylib_header` or `__mh_bundle_header`.
    pub header_symbol: &'static [u8],
    pub dylib_uses: &'a [bald_macho_core::DylibUse],
    pub import_ordinal: &'a NameMap<DylibOrdinal>,
    pub names: &'a mut NameTable<'n>,
    pub object_names: &'a ObjectNames,
    pub demangle: bool,
    pub error_limit: usize,
    /// Takes the errors for names defined more than once. The first
    /// definition stands meanwhile, for the undefined symbols to be found.
    pub duplicates: &'a bald_macho_symbol_errors::Duplicates,
    /// Dead-strip liveness, which drops commons nothing live names.
    pub live: Option<&'a bald_macho_live_state::LiveSections>,
    pub track_resolved_imports: bool,
    /// See `MachoOpts::max_default_common_align`.
    pub max_default_common_align: u8,
}

pub fn resolve(par: &bald_par::Par, input: ResolveInputs<'_, '_>) -> Result<Plan> {
    let ResolveInputs {
        aliases,
        exported,
        objects,
        base,
        header_symbol,
        dylib_uses,
        import_ordinal,
        names,
        object_names,
        demangle,
        error_limit,
        duplicates,
        live,
        track_resolved_imports,
        max_default_common_align,
    } = input;
    // The tables of names below have room for these from the start.
    let internal = [b"___dso_handle".as_slice(), header_symbol].map(|name| (name, names.intern_unchecked(name)));
    // Weak imports read only the objects' references, so they are found
    // while definitions resolve.
    let (globals, ImportFacts { weak_imports, mut resolved_imports }) = par.join(
        |par| defined_symbols(par, objects, object_names, names.len()),
        |par| {
            import_facts(
                par,
                objects,
                dylib_uses,
                import_ordinal,
                object_names,
                track_resolved_imports.then_some(&*names),
            )
        },
    );
    let Definitions { mut globals, mut weak, absolute, repeated } = globals;
    if let Some(definitions) = repeated {
        let name = |object, symbol| object_names.get(InputSymbolId::from_indices_unchecked(object, symbol));
        let report = bald_macho_symbol_errors::duplicates(objects, name, &definitions, demangle, error_limit);
        duplicates.with(|duplicates| *duplicates = report);
    }
    // Canonical aliases were chosen before liveness. A selected strong alias
    // replaces an original weak definition just as an ordinary strong one does.
    for (_, alias) in aliases {
        if let Some(name) = names.find(alias.as_bytes())
            && weak.remove(name)
        {
            globals.remove(&name);
        }
    }
    for (spelling, name) in internal {
        if globals.contains_key(&name) && !weak.contains(name) {
            return Err(bald_error::resolution(format!(
                "duplicate symbol: {} (defined in an input object and <internal>)",
                diagnostic_symbol(spelling, demangle)
            )));
        }
        globals.insert(name, Def::Common { addr: base });
    }
    let explicit = exported.filter(|_| weak.any_hidden(par)).map(PatternSet::new);
    let hidden_weak = weak.hidden(par, |name, private| {
        private || explicit.as_ref().is_none_or(|patterns| !patterns.matches(&names[name]))
    });
    let mut commons = common_symbols(par, objects, &globals, object_names, max_default_common_align);
    // Resolution happens before GC. A common that later dies still
    // satisfied its original references without using a dylib export.
    resolved_imports =
        keep_imports(par, resolved_imports, |name| !globals.contains_key(name) && !commons.contains_key(name));
    if let Some(live) = live {
        commons.retain(|&name, _| live.name_is_referenced(name));
        // Only an absolute definition is dropped, so only names that had
        // one are visited rather than every definition.
        for name in absolute {
            if matches!(globals.get(&name), Some(Def::Absolute { .. })) && !live.name_is_referenced(name) {
                globals.remove(&name);
            }
        }
    }
    let aliases = bald_macho_aliases::resolve::resolve_with_warnings(
        aliases,
        &commons,
        &mut globals,
        names,
        import_ordinal,
        demangle,
        |name| live.is_none_or(|live| live.name_is_referenced(name)),
    )?;
    let alias_warnings = aliases.warnings;
    let alias_common_targets = aliases.commons;
    let import_aliases = aliases.imports;
    Ok(Plan {
        alias_warnings,
        globals,
        commons,
        alias_common_targets,
        import_aliases,
        weak_imports,
        resolved_imports,
        hidden_weak,
    })
}

struct Definitions {
    globals: NameMap<Def>,
    weak: WeakNames,
    /// Every name with an absolute definition.
    absolute: Vec<NameId>,
    /// Each object's external definitions, if a name has two strong ones.
    repeated: Option<Vec<Vec<usize>>>,
}

/// Some definition is not weak.
const STRONG: u8 = 1;
/// Some definition is weak.
const WEAK: u8 = 2;
/// Some weak definition is neither private extern nor auto-hidden.
const VISIBLE: u8 = 4;
/// Some weak definition is private extern.
const PRIVATE: u8 = 8;

/// What the definitions of each name are, by `NameId`.
struct WeakNames(Vec<AtomicU8>);

impl WeakNames {
    /// Whether every definition of `name` is weak.
    fn contains(&self, name: NameId) -> bool {
        self.0.get(name.index()).is_some_and(|bits| bits.load(Relaxed) & (STRONG | WEAK) == WEAK)
    }

    /// Forget a name; whether every definition of it was weak.
    fn remove(&mut self, name: NameId) -> bool {
        let weak = self.contains(name);
        if weak {
            self.0[name.index()] = AtomicU8::new(0);
        }
        weak
    }

    fn any_hidden(&self, par: &bald_par::Par) -> bool {
        use rayon::prelude::*;
        par.iter(&self.0).with_min_len(1 << 14).any(is_hidden)
    }

    /// The names every copy of which is hidden, if `keep` accepts them: a
    /// plain global copy makes the definition public. `keep` also learns
    /// whether some copy is private extern, which ld64 picks over an
    /// auto-hidden one, so that no export list can make it public.
    fn hidden(&self, par: &bald_par::Par, keep: impl Fn(NameId, bool) -> bool + Sync) -> NameSet {
        use rayon::prelude::*;
        let words = (par.chunks(&self.0, 64).enumerate().with_min_len(1 << 8)).map(|(word, names)| {
            names.iter().enumerate().filter(|(_, bits)| is_hidden(bits)).fold(0, |word_bits, (at, bits)| {
                let name = NameId::from_usize_unchecked(word * 64 + at);
                word_bits | u64::from(keep(name, bits.load(Relaxed) & PRIVATE != 0)) << at
            })
        });
        NameSet::from_words(words.collect())
    }
}

fn is_hidden(bits: &AtomicU8) -> bool {
    bits.load(Relaxed) & (STRONG | WEAK | VISIBLE) == WEAK
}

/// The names one object defines for the image.
type Defined = Vec<(NameId, Def)>;

/// Every name's definition: the first strong one, else the first weak one.
/// The names, all among the first `name_count`, come in the order of their
/// first definitions of either kind.
fn defined_symbols(
    par: &bald_par::Par,
    objects: &[MachoObject],
    object_names: &ObjectNames,
    name_count: usize,
) -> Definitions {
    use rayon::prelude::*;
    // Filter in parallel but keep only symbol indices. Each object already
    // owns the values and section references. Resolving them in input order
    // preserves which definition wins without copying them into every list.
    let per_object: Vec<Vec<usize>> = par
        .iter(objects)
        .map(|object| {
            let special = object.sections.iter().any(|section| {
                section.in_segment(bald_macho_types::Segment::Llvm)
                    || matches!(section.sect_type(), 0x2..=0x5 | 0xe)
                    || section.sectname == "__cfstring"
                    || section.sectname == "__objc_classrefs"
            });
            (object.symbols.iter().enumerate())
                .filter(|(index, symbol)| {
                    !symbol.is_stab()
                        && !object.is_lto_weak_loser(*index)
                        && symbol.is_ext()
                        && (symbol.is_defined_sect() || symbol.is_absolute())
                        && (!special || !symbol.is_defined_sect() || !ignored_label(object, *index))
                })
                .map(|(symbol_index, _)| symbol_index)
                .collect()
        })
        .collect();
    // Each name's first definition and the one it is bound to, the least by
    // position, where every weak one comes after every strong one. All
    // ordering is relaxed: joining the threads publishes what they stored.
    let ids = || par.into_iter(0..name_count).with_min_len(1 << 14);
    let table = || -> Vec<AtomicU64> { ids().map(|_| AtomicU64::new(u64::MAX)).collect() };
    let (first, chosen) = (table(), table());
    let kinds: Vec<AtomicU8> = ids().map(|_| AtomicU8::new(0)).collect();
    let position = |object: usize, symbol: usize| (object as u64) << 32 | symbol as u64;
    let least = |least: &AtomicU64, position: u64| {
        // Most copies lose, and need no exclusive hold of the entry.
        if position < least.load(Relaxed) {
            least.fetch_min(position, Relaxed);
        }
    };
    let repeated = AtomicBool::new(false);
    par.iter(objects).zip(&per_object).enumerate().for_each(|(object_index, (object, list))| {
        for &symbol_index in list {
            let symbol = &object.symbols[symbol_index];
            let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index)).index();
            let kind = if symbol.is_weak_def() {
                // A weak copy is hidden if private extern or auto-hidden.
                let auto = symbol.n_desc & N_WEAK_REF != 0
                    || (object.name_start(symbol) == b'l'
                        && symbol.n_desc & bald_macho_types::REFERENCED_DYNAMICALLY == 0);
                WEAK | if symbol.is_private_ext() {
                    PRIVATE
                } else if auto {
                    0
                } else {
                    VISIBLE
                }
            } else {
                STRONG
            };
            if kind == STRONG {
                if kinds[name].fetch_or(STRONG, Relaxed) & STRONG != 0 {
                    repeated.store(true, Relaxed);
                }
            } else if kind & !kinds[name].load(Relaxed) != 0 {
                kinds[name].fetch_or(kind, Relaxed);
            }
            let position = position(object_index, symbol_index);
            least(&first[name], position);
            least(&chosen[name], if kind == STRONG { position } else { position | 1 << 63 });
        }
    });
    let (entries, absolute): (Vec<Defined>, Vec<Vec<NameId>>) = (par.iter(&per_object).enumerate())
        .map(|(object_index, list)| {
            let (mut entries, mut absolute) = (Vec::new(), Vec::new());
            for &symbol_index in list {
                let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
                if first[name.index()].load(Relaxed) != position(object_index, symbol_index) {
                    continue;
                }
                let chosen = chosen[name.index()].load(Relaxed) & !(1 << 63);
                let (object_index, symbol_index) = ((chosen >> 32) as usize, chosen as u32 as usize);
                let object = &objects[object_index];
                let symbol = &object.symbols[symbol_index];
                let definition = if symbol.is_absolute() {
                    absolute.push(name);
                    Def::Absolute { value: symbol.n_value }
                } else {
                    Def::Section {
                        obj: ObjectId::from_usize_unchecked(object_index),
                        sect: object.sym_sect[symbol_index],
                        value: symbol.n_value,
                    }
                };
                entries.push((name, definition));
            }
            (entries, absolute)
        })
        .unzip();
    // The linker adds two names of its own.
    let count: usize = entries.iter().map(Vec::len).sum();
    let entries = bald_parallel_write::par_flatten_with_capacity(par, entries, count + 2);
    Definitions {
        globals: NameMap::from_distinct(par, name_count, entries),
        weak: WeakNames(kinds),
        absolute: absolute.concat(),
        repeated: repeated.into_inner().then_some(per_object),
    }
}

// Linker-discarded metadata and ld64's temporary literal labels never define
// a link-visible name, even when the input gives the nlist N_EXT.
#[cold]
#[inline(never)]
fn ignored_label(object: &MachoObject<'_>, index: usize) -> bool {
    let section = &object.sections[object.sym_sect[index].index()];
    if section.in_segment(bald_macho_types::Segment::Llvm) {
        return true;
    }
    if !matches!(section.sect_type(), 0x2..=0x5 | 0xe)
        && section.sectname != "__cfstring"
        && section.sectname != "__objc_classrefs"
    {
        return false;
    }
    matches!(object.name_start(&object.symbols[index]), b'l' | b'L')
}

fn common_symbols(
    par: &bald_par::Par,
    objects: &[MachoObject],
    globals: &NameMap<Def>,
    object_names: &ObjectNames,
    max_default_align: u8,
) -> NameMap<CommonDefinition> {
    use rayon::prelude::*;
    // Each name keeps its largest size and alignment, whatever the order,
    // so objects are scanned in parallel.
    // Mach-O common alignment has four bits; keep the records compact.
    let found: Vec<Vec<(NameId, u64, u8, bool)>> = par
        .iter(objects)
        .enumerate()
        .map(|(object_index, object)| {
            (object.symbols.iter().enumerate())
                .filter(|(_, symbol)| symbol.is_common())
                .filter_map(|(symbol_index, symbol)| {
                    let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index));
                    (!globals.contains_key(&name)).then(|| {
                        (
                            name,
                            symbol.n_value,
                            // As ld64: one without an alignment of its
                            // own is aligned to its size, up to a cap.
                            match symbol.comm_align() {
                                0 => (symbol.n_value.checked_next_power_of_two())
                                    .map_or(64, |size| size.trailing_zeros() as u8)
                                    .min(max_default_align),
                                align => align as u8,
                            },
                            symbol.is_private_ext(),
                        )
                    })
                })
                .collect()
        })
        .collect();
    let mut commons: NameMap<CommonDefinition> = NameMap::default();
    for (object, found) in found.into_iter().enumerate() {
        for (name, size, align, private) in found {
            let definition = CommonDefinition { size, align: u32::from(align), private, object };
            let entry = commons.entry(name).or_insert(definition);
            if definition.size >= entry.size {
                entry.private = definition.private;
                entry.object = definition.object;
            }
            entry.size = entry.size.max(definition.size);
            entry.align = entry.align.max(definition.align);
        }
    }
    commons
}

/// `names` without those `keep` rejects, in order. Each name is checked
/// on its own, so large reference histories are filtered in parallel.
pub fn keep_imports(
    par: &bald_par::Par,
    names: Vec<NameId>,
    keep: impl Fn(&NameId) -> bool + Sync + Send,
) -> Vec<NameId> {
    use rayon::prelude::*;
    par.into_iter(names).filter(|name| keep(name)).collect()
}

pub struct ImportFacts {
    pub weak_imports: NameSet,
    pub resolved_imports: Vec<NameId>,
}

pub fn import_facts(
    par: &bald_par::Par,
    objects: &[MachoObject],
    dylib_uses: &[bald_macho_core::DylibUse],
    import_ordinal: &NameMap<DylibOrdinal>,
    object_names: &ObjectNames,
    track_resolved: Option<&NameTable>,
) -> ImportFacts {
    // A name is weakly imported when every reference to it is weak. Most
    // links have no weak references at all, so gather those first and only
    // then strike the names some other reference needs strongly.
    use rayon::prelude::*;
    let references = |weak_reference: bool| {
        par.iter(objects).enumerate().flat_map_iter(move |(object_index, object)| {
            object
                .symbols
                .iter()
                .enumerate()
                .filter(move |(_, symbol)| {
                    !symbol.is_stab()
                        && symbol.is_ext()
                        && symbol.is_undef()
                        && (symbol.n_desc & N_WEAK_REF != 0) == weak_reference
                })
                .map(move |(symbol_index, _)| {
                    object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index))
                })
        })
    };
    let (mut weak, resolved_imports) = if let Some(names) = track_resolved {
        // One walk marks each referenced name, and each strongly referenced
        // one, in per-name bitsets. Consumers treat the history as a set,
        // so it keeps one entry per name, in name order.
        use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
        let words = names.len().div_ceil(64);
        let [referenced, strong]: [Vec<AtomicU64>; 2] =
            std::array::from_fn(|_| (0..words).map(|_| AtomicU64::new(0)).collect());
        par.iter(objects).enumerate().for_each(|(object_index, object)| {
            for (symbol_index, symbol) in object.symbols.iter().enumerate() {
                if symbol.is_stab() || !symbol.is_ext() || !symbol.is_undef() {
                    continue;
                }
                let name = object_names.get(InputSymbolId::from_indices_unchecked(object_index, symbol_index)).index();
                let (word, bit) = (name / 64, 1u64 << (name % 64));
                for (set, wanted) in [(&referenced, true), (&strong, symbol.n_desc & N_WEAK_REF == 0)] {
                    if wanted && set[word].load(Relaxed) & bit == 0 {
                        set[word].fetch_or(bit, Relaxed);
                    }
                }
            }
        });
        let ids = |bits: &dyn Fn(usize) -> u64| -> Vec<NameId> {
            (0..words)
                .flat_map(|word| {
                    let mut set = bits(word);
                    std::iter::from_fn(move || {
                        (set != 0).then(|| {
                            let bit = set.trailing_zeros() as usize;
                            set &= set - 1;
                            word * 64 + bit
                        })
                    })
                })
                .filter_map(|index| names.id_at(index))
                .collect()
        };
        let weak = ids(&|word| referenced[word].load(Relaxed) & !strong[word].load(Relaxed)).into_iter().collect();
        (weak, ids(&|word| referenced[word].load(Relaxed)))
    } else {
        // Ordinary links allocate no reference-history vector, unless a dylib
        // has weak imports: whether it loads weakly depends on every reference
        // to it, also one from a weak copy that coalescing leaves out.
        let mut weak: NameSet = references(true).collect();
        let mut history = Vec::new();
        if !weak.is_empty() {
            let mut strong = references(false).collect::<Vec<_>>();
            for name in &strong {
                weak.remove(name);
            }
            let optional: FxHashSet<_> = weak.iter().filter_map(|name| import_ordinal.get(&name)).collect();
            if !optional.is_empty() {
                strong.retain(|name| import_ordinal.get(name).is_some_and(|ordinal| optional.contains(ordinal)));
                history = strong;
                history.extend(&weak);
            }
        }
        (weak, history)
    };
    let weak_ordinals: FxHashSet<DylibOrdinal> = dylib_uses
        .iter()
        .enumerate()
        .filter(|(_, dylib_use)| dylib_use.weak)
        .map(|(index, _)| DylibOrdinal::from_load_command_index_unchecked(index))
        .collect();
    for (name, ordinal) in import_ordinal {
        if weak_ordinals.contains(ordinal) {
            weak.insert(*name);
        }
    }
    ImportFacts { weak_imports: weak, resolved_imports }
}

#[test]
fn strong_definitions_replace_weak_values_in_object_order() {
    use bald_macho_ids::InputSectionId;
    use bald_macho_names::ObjectNamesBuilder;
    use bald_macho_types::{CPU_TYPE_ARM64, N_ABS, N_EXT, N_SECT, N_WEAK_DEF, Nlist64};

    let mut names = NameTable::default();
    let [a, b, c] = [b"_a", b"_b", b"_c"].map(|s| names.intern_unchecked(s));
    let mut objects = Vec::new();
    let mut inputs = ObjectNamesBuilder::default();
    for records in [
        [(a, N_SECT, N_WEAK_DEF, 1), (c, N_SECT, 0, 2)],
        [(b, N_ABS, 0, 3), (a, N_SECT, 0, 4)],
        [(b, N_SECT, N_WEAK_DEF, 5), (c, N_SECT, N_WEAK_DEF, 6)],
    ] {
        let mut object = MachoObject::empty(CPU_TYPE_ARM64);
        let mut row = inputs.start_object();
        for (name, kind, n_desc, n_value) in records {
            row.push(name);
            object.symbols.push(Nlist64 {
                n_strx: 0,
                n_type: kind | N_EXT,
                n_sect: u8::from(kind == N_SECT),
                n_desc,
                n_value,
            });
            object.sym_sect.push(InputSectionId::from_usize_unchecked(0));
        }
        objects.push(object);
    }
    let names = inputs.finish();
    bald_test_support_par::par(|par| {
        let defs = defined_symbols(par, &objects, &names, c.index() + 1);
        assert!(!defs.weak.any_hidden(par));
        assert_eq!(defs.absolute, [b]);
        assert!(
            matches!(defs.globals[&a], Def::Section { obj, sect, value: 4 } if obj.index() == 1 && sect.index() == 0)
        );
        assert!(matches!(defs.globals[&b], Def::Absolute { value: 3 }));
        assert!(matches!(defs.globals[&c], Def::Section { obj, value: 2, .. } if obj.index() == 0));
    });
}
