//! Give each object's symbols their places in wasm-ld's symbol table, once
//! its load order has been replayed.

use bald_wasm_load_order_types::{Offers, Order};
use bald_wasm_names::names;
use bald_wasm_object::object::Object;
use rayon::prelude::*;

/// What archive resolution knows of the names in the link.
pub struct Names<'x, 'a> {
    pub names: &'x names::Names<'a>,
    /// The IDs that scanning recorded for each object's symbols.
    pub symbols: &'x bald_wasm_load_symbols::Symbols,
    /// The IDs that each archive member defines.
    pub definitions: &'x [&'x [usize]],
    pub providers: &'x bald_archive_providers::IdMemberOrder,
}

/// What the replayed order says of an object's symbols. See the fields of
/// [`Object`] with these names.
#[derive(Default)]
pub struct Insertion {
    pub shared_weak: Vec<usize>,
    pub suspensions: Vec<(usize, usize)>,
    pub lazy_offers: Vec<(usize, usize)>,
    pub weak_offers: Vec<(usize, usize)>,
    pub symbol_ranks: Vec<usize>,
    pub symbol_end_rank: Option<usize>,
}

/// What the order says of each object, on `pool` if there is one.
///
/// Symbol insertion order differs from object layout order: lazy offers
/// and bitcode metadata have already inserted names before their bodies.
pub fn insertions(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    objects: &[Object<'_>],
    order: &Order,
    known: &Names<'_, '_>,
) -> Vec<Insertion> {
    let offers = Offers::new(order, known.definitions);
    let mut insertions: Vec<_> = match pool {
        Some(pool) => par.install_in(pool, |par| {
            par.iter(objects)
                .enumerate()
                .map_init(Vec::new, |recorded, (oi, object)| one(oi, object, recorded, order, &offers, known))
                .collect()
        }),
        None => {
            let mut recorded = Vec::new();
            (objects.iter().enumerate())
                .map(|(oi, object)| one(oi, object, &mut recorded, order, &offers, known))
                .collect()
        }
    };
    for &(object, symbol) in &order.shared_weak {
        if let Some(insertion) = insertions.get_mut(object) {
            insertion.shared_weak.push(symbol);
        }
    }
    for &(object, symbol, listed) in &order.suspensions {
        insertions[object].suspensions.push((symbol, listed));
    }
    insertions
}

/// Scanning recorded most symbols' name IDs; reuse them rather than hashing
/// every name again, and look up only the rest (generated objects). No
/// ordering reads a defined local's rank: emit and exports skip locals, and
/// import ordering ranks only symbols whose index is an import's.
fn one(
    oi: usize,
    object: &Object<'_>,
    recorded: &mut Vec<usize>,
    order: &Order,
    offers: &Offers<'_>,
    &Names { names, symbols, providers, .. }: &Names<'_, '_>,
) -> Insertion {
    recorded.clear();
    recorded.resize(object.symbols.len(), usize::MAX);
    for symbol in symbols.get(oi) {
        if let Some(slot) = recorded.get_mut(symbol.index as usize) {
            *slot = symbol.id as usize;
        }
    }
    let mut weak_offers = Vec::new();
    let symbol_ranks = (object.symbols.iter().zip(&*recorded).enumerate())
        .map(|(si, (symbol, &id))| {
            if symbol.kind == 0 && symbol.undefined() && symbol.weak() && !symbol.local() {
                let id = if id != usize::MAX { Some(id) } else { names.find(symbol.name) };
                if let Some(listed) = id.and_then(|id| offers.listed(providers.first_provider(id)?, id)) {
                    weak_offers.push((si, listed));
                }
            }
            let same = |name: &str| std::ptr::eq(name, symbol.name) || name == symbol.name;
            let id = if id != usize::MAX && same(names.get(id)) {
                Some(id)
            } else if symbol.local() && !symbol.undefined() {
                None
            } else {
                names.find(symbol.name)
            };
            id.and_then(|id| order.symbol_ranks.get(id).copied()).unwrap_or(usize::MAX)
        })
        .collect();
    let mut lazy_offers = Vec::new();
    for &si in &object.import_constraints {
        let id =
            (recorded.get(si).copied().filter(|&id| id != usize::MAX)).or_else(|| names.find(object.symbols[si].name));
        if let Some(member) = id.and_then(|id| providers.first_provider(id))
            && let Some(&listed) = order.offered.get(member).filter(|&&listed| listed != usize::MAX)
        {
            lazy_offers.push((si, listed));
        }
    }
    Insertion {
        lazy_offers,
        weak_offers,
        symbol_ranks,
        symbol_end_rank: order.object_end_rank(oi),
        ..Insertion::default()
    }
}
