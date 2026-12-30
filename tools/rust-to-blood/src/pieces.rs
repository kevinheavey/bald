//! `&mut [T; N]` that is a part of a slice, such as an item of `as_chunks_mut`.
//!
//! Blood has no array inside a slice, so a function can't be lent one. It is written out where it
//! is called, with the part of the slice in the place of its parameter.
use crate::exprs::Cx;
use crate::tr::Tr;
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, Ty};

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether a call lends such an array.
    pub fn lends_piece(&mut self, args: &[ExprId], inputs: &[Ty<'tcx>]) -> bool {
        args.iter().zip(inputs).any(|(&e, t)| {
            matches!(t.kind(), ty::Ref(_, of, ty::Mutability::Mut) if of.is_array())
                && self
                    .trial(|cx| cx.mut_place(e))
                    .is_ok_and(|place| place.ends_with(']') && last_index(&place).contains(".."))
        })
    }
}

/// What is in the last brackets of a place.
fn last_index(place: &str) -> &str {
    let mut depth = 0;
    let open = place.char_indices().rev().find(|(_, c)| {
        depth += match c {
            ']' => 1,
            '[' => -1,
            _ => 0,
        };
        depth == 0
    });
    open.map_or("", |(at, _)| &place[at..])
}

impl Tr<'_> {
    /// Whether a text is a call of a function that gives a whole list, not a slice of it.
    pub fn lends_list(&self, text: &str) -> bool {
        let Some((name, rest)) = text.split_once('(') else { return false };
        let mut depth = 1;
        let end = rest.find(|c: char| {
            depth += i32::from(c == '(') - i32::from(c == ')');
            depth == 0
        });
        if end != Some(rest.len() - 1) {
            return false;
        }
        let found =
            self.instances.iter().find(|i| i.1 == name).map(|(&(def, args), _)| self.signature(def, args).output());
        found.is_some_and(|t| t.is_ref() && t.peel_refs().is_adt())
    }
}
