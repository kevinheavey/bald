//! `raw_entry` and `raw_entry_mut` of `hashbrown`'s tables, for a key whose hash is known.
//!
//! Such a hash is taken to be the one of the key: Blood's tables count their own.
use crate::exprs::Cx;
use crate::tr::{R, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;

impl<'tcx> Cx<'_, 'tcx> {
    /// The table and the key of `table.raw_entry_mut().from_key_hashed_nocheck(hash, key)`.
    fn hashed_lookup(&self, args: &[ExprId], method: &str) -> Option<[ExprId; 2]> {
        let &[made, hash, key] = args else { return None };
        let (name, of) = self.lookup_call(made)?;
        (name == method && !self.effects(hash)).then_some([of[0], key])
    }

    /// The arguments of `HashMap::entry`, for what gives an entry.
    pub fn entry_args(&self, e: ExprId) -> Option<Vec<ExprId>> {
        let (name, args) = self.lookup_call(e)?;
        match name.as_str() {
            "HashMap::entry" | "BTreeMap::entry" => Some(args),
            "RawEntryBuilderMut::from_key_hashed_nocheck" => {
                self.hashed_lookup(&args, "HashMap::raw_entry_mut").map(Vec::from)
            }
            _ => None,
        }
    }

    /// `table.raw_entry().from_key_hashed_nocheck(hash, key)`.
    pub fn raw_lookup(&mut self, name: &str, args: &[ExprId], t: Ty<'tcx>, span: Span) -> R<Option<String>> {
        if name != "RawEntryBuilder::from_key_hashed_nocheck" {
            return Ok(None);
        }
        let Some(args) = self.hashed_lookup(args, "HashMap::raw_entry") else { return no(span, format!("`{name}`")) };
        let ty::Adt(_, kinds) = self.et(args[0]).peel_refs().kind() else { return no(span, "a table") };
        let texts = self.operands(&args, |cx, i, e| if i == 0 { cx.place(e) } else { cx.val(e) })?;
        let key = self.sought_key(texts[1].clone(), self.et(args[1]), kinds.type_at(0), false, span)?;
        self.pair_at(&texts[0], &key, t, span).map(Some)
    }
}

/// The method of `Entry` that a method of these entries stands for.
pub fn plain_name(name: &str) -> &str {
    match name {
        "RawOccupiedEntryMut::get" => "OccupiedEntry::get",
        "RawOccupiedEntryMut::get_mut" => "OccupiedEntry::get_mut",
        "RawOccupiedEntryMut::into_mut" => "OccupiedEntry::into_mut",
        "RawOccupiedEntryMut::insert" => "OccupiedEntry::insert",
        "RawOccupiedEntryMut::remove" => "OccupiedEntry::remove",
        _ => name,
    }
}
