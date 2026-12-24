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

/// Set each object's symbol ranks and lazy and weak offers, on `pool` if
/// there is one.
///
/// Symbol insertion order differs from object layout order: lazy offers
/// and bitcode metadata have already inserted names before their bodies.
pub fn assign(
    par: &bald_par::Par,
    pool: Option<&rayon::ThreadPool>,
    objects: &mut [Object<'_>],
    order: &Order,
    known: &Names<'_, '_>,
) {
    let offers = Offers::new(order, known.definitions);
    match pool {
        Some(pool) => par.install_in(pool, |par| {
            par.iter_mut(objects)
                .enumerate()
                .for_each_init(Vec::new, |recorded, (oi, object)| one(oi, object, recorded, order, &offers, known));
        }),
        None => {
            let mut recorded = Vec::new();
            for (oi, object) in objects.iter_mut().enumerate() {
                one(oi, object, &mut recorded, order, &offers, known);
            }
        }
    }
}

/// Scanning recorded most symbols' name IDs; reuse them rather than hashing
/// every name again, and look up only the rest (generated objects). No
/// ordering reads a defined local's rank: emit and exports skip locals, and
/// import ordering ranks only symbols whose index is an import's.
fn one(
    oi: usize,
    object: &mut Object<'_>,
    recorded: &mut Vec<usize>,
    order: &Order,
    offers: &Offers<'_>,
    &Names { names, symbols, providers, .. }: &Names<'_, '_>,
) {
    object.symbol_end_rank = order.object_end_rank(oi);
    recorded.clear();
    recorded.resize(object.symbols.len(), usize::MAX);
    for symbol in symbols.get(oi) {
        if let Some(slot) = recorded.get_mut(symbol.index as usize) {
            *slot = symbol.id as usize;
        }
    }
    object.symbol_ranks = (object.symbols.iter().zip(&*recorded))
        .map(|(symbol, &id)| {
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
    object.lazy_offers.clear();
    for &si in &object.import_constraints {
        let id =
            (recorded.get(si).copied().filter(|&id| id != usize::MAX)).or_else(|| names.find(object.symbols[si].name));
        if let Some(member) = id.and_then(|id| providers.first_provider(id))
            && let Some(&listed) = order.offered.get(member).filter(|&&listed| listed != usize::MAX)
        {
            object.lazy_offers.push((si, listed));
        }
    }
    object.weak_offers.clear();
    for (si, symbol) in object.symbols.iter().enumerate() {
        if symbol.kind != 0 || !symbol.undefined() || !symbol.weak() || symbol.local() {
            continue;
        }
        let id = (recorded.get(si).copied().filter(|&id| id != usize::MAX)).or_else(|| names.find(symbol.name));
        if let Some(listed) = id.and_then(|id| offers.listed(providers.first_provider(id)?, id)) {
            object.weak_offers.push((si, listed));
        }
    }
}
