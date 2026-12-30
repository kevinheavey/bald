use bald_coff::CoffObject;
use bald_coff_types::IMAGE_SYM_UNDEFINED;
use bald_pe_externals::Externals;
use bald_pe_names::names::{IdItem, NONE, NameMap};
use bald_pe_placements::Placements;

use rayon::prelude::*;
use rustc_hash::FxHashSet;

/// Record which optional planning passes have work during the existing declaration scan.
#[derive(Default)]
pub struct SymbolKinds {
    pub weak: bool,
    pub common: bool,
}

pub struct Definitions<'a> {
    pub defined: NameMap<'a, ()>,
    pub ctor: bool,
    pub dtor: bool,
    pub absolutes: FxHashSet<&'a [u8]>,
    pub header_refs: u8,
    pub kinds: SymbolKinds,
}

/// Whether each of the names a header or runtime list has is referenced.
struct References<'e, 'a>(&'e Externals<'a>, &'a [CoffObject<'a>]);

impl References<'_, '_> {
    /// Whether an undefined or COMMON symbol has `name`, bare or for its import.
    fn any(&self, name: &[u8]) -> bool {
        [name.to_vec(), [b"__imp_", name].concat()].iter().any(|name| self.exactly(name))
    }

    fn exactly(&self, name: &[u8]) -> bool {
        let Self(externals, objects) = self;
        let common = |(oi, object): (usize, &bald_pe_externals::Object), id: u32| {
            object.others.iter().any(|&(symbol, other)| {
                other == id && objects[oi].symbols.at(symbol as usize).section_number == IMAGE_SYM_UNDEFINED
            })
        };
        externals.id(name).is_some_and(|id| {
            externals.referenced(id).is_some() || externals.objects.iter().enumerate().any(|object| common(object, id))
        })
    }
}

/// `weak_lists`: weak external symbols count too, as in GNU ld.
pub fn collect<'a>(
    par: &bald_par::Par,
    objects: &'a [CoffObject<'a>],
    (placements, externals): (&[Placements], &Externals<'a>),
    weak_lists: bool,
    mingw_driver: bool,
    leading_underscore: bool,
    names: bald_coff::Names<'a>,
) -> Definitions<'a> {
    // Where no name has two live definitions, each is its name's first.
    let distinct = externals.repeated().is_empty();
    let first = |oi: usize| {
        let live = externals.objects[oi].live.iter();
        live.filter(move |live| if distinct { !live.replaced } else { externals.is_first(oi, live) })
    };
    let all = || par.into_iter(0..externals.objects.len());
    let mut defined = match names {
        // With the link's name table, the names are indexed by ID.
        Some(names) => {
            let counts: Vec<usize> = all().map(|oi| first(oi).count()).collect();
            let runs = all().map(|oi| {
                first(oi).map(move |live| match externals.table_id(live.id) {
                    Some(_) => IdItem { name: b"", id: live.id, value: () },
                    None => IdItem { name: objects[oi].symbol_name_of(live.symbol), id: NONE, value: () },
                })
            });
            NameMap::from_distinct_runs(par, runs, &counts, names)
        }
        None => {
            let named = |oi: usize| first(oi).map(|live| (objects[oi].symbol_name_of(live.symbol), ())).collect();
            NameMap::from_groups(par, &all().map(named).collect::<Vec<_>>(), |_, _| {})
        }
    };
    let mut absolutes = FxHashSet::default();
    let mut kinds = SymbolKinds::default();
    let header = |name: &[u8]| match name {
        b"__image_base__" if mingw_driver => 1,
        b"___ImageBase" => 2,
        _ => 0,
    };
    let included = |object: &CoffObject<'a>| {
        let names = object.directive_values(bald_coff_directive_option::DirectiveOption::Include);
        names.fold(0, |bits, name| bits | header(name))
    };
    let mut header_refs = par.iter(objects).map(included).reduce(|| 0, |a, b| a | b);
    let mut weak_names = FxHashSet::default();
    for (oi, (object, found)) in objects.iter().zip(&externals.objects).enumerate() {
        let index = object.symbol_index();
        kinds.common |= index.common;
        kinds.weak |= !index.weaks.is_empty();
        for &(at, _) in &found.others {
            if object.symbols.at(at as usize).section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
                absolutes.insert(object.symbol_name_of(at));
            }
        }
        for &at in index.weaks.iter().filter(|_| weak_lists) {
            let (symbol, name) = (&object.symbols.at(at as usize), object.symbol_name_of(at));
            if symbol.section_number > 0 {
                let placement = placements[oi].get(symbol.section_number as usize - 1);
                if placement.is_some_and(|placement| !placement.dropped()) {
                    defined.insert_if_absent(name, ());
                }
            } else if symbol.section_number == bald_coff_types::IMAGE_SYM_ABSOLUTE {
                absolutes.insert(name);
            } else if symbol.section_number == IMAGE_SYM_UNDEFINED {
                weak_names.insert(name.strip_prefix(b"__imp_").unwrap_or(name));
                header_refs |= header(name);
            }
        }
    }
    let references = References(externals, objects);
    let list = |names: [&[u8]; 2]| names.iter().any(|&name| weak_names.contains(name) || references.any(name));
    for name in [&b"__image_base__"[..], b"___ImageBase"] {
        // GNU ld's counts instead of a file's definition.
        let replaced = weak_lists && (defined.contains_key(name) || absolutes.contains(name));
        header_refs |= if replaced || references.exactly(name) { header(name) } else { 0 };
    }
    // i386 spells the C names with one more underscore.
    if !leading_underscore && !objects.iter().any(|o| o.header.machine == bald_coff_types::IMAGE_FILE_MACHINE_I386) {
        header_refs &= !2;
    }
    Definitions {
        defined,
        ctor: list([b"__CTOR_LIST__", b"___CTOR_LIST__"]),
        dtor: list([b"__DTOR_LIST__", b"___DTOR_LIST__"]),
        absolutes,
        header_refs,
        kinds,
    }
}
