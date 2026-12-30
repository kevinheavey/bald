//! What a script's names are known to be when it opens, and which of its
//! conditional definitions wait for them.
use bald_input_types::LazySym;
use bald_resolve_scan_order::Visit;
pub mod facts;
pub mod settle;

/// A name: its entry in the lazy table, or its own number without one.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Key {
    Table(usize),
    Missing(usize),
}
/// Where a name is first seen.
#[derive(Default)]
pub struct Facts {
    pub late_common: bool,
    pub reference: Option<usize>,
    pub definition: Option<usize>,
    pub weak_reference: Option<usize>,
    pub member_weak_reference: Option<Visit>,
    pub external_reference: Option<usize>,
    pub member_reference: Option<Visit>,
    pub member_definition: Option<Visit>,
}
impl Facts {
    #[inline]
    pub fn extracted(&mut self, visit: Visit, symbol: &LazySym<'_>) {
        earlier(
            match symbol {
                LazySym::StrongUndef(_) => &mut self.member_reference,
                LazySym::WeakUndef(_) => &mut self.member_weak_reference,
                LazySym::Def(_) | LazySym::StrongDef(_) | LazySym::Common(_) => &mut self.member_definition,
            },
            visit,
        );
    }
}
pub fn earlier<T: Ord + Copy>(slot: &mut Option<T>, at: T) {
    *slot = Some(slot.map_or(at, |old| old.min(at)));
}
