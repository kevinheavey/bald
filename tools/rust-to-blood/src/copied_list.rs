//! A function that calls itself with two `&mut` lists of `&[u8]`.
//!
//! Blood takes it that the call can put views of one list into the other, and lets the first not change
//! after it. If a list is only added to, cut and searched, it can as well hold copies.
use crate::exprs::{Cx, inner};
use crate::tr::{R, no};
use rustc_hir::HirId;
use rustc_hir::def_id::DefId;
use rustc_middle::thir::{ExprId, ExprKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::rc::Rc;

const COPIED: &str = "Vec<Vec<u8>>";

impl<'tcx> Cx<'_, 'tcx> {
    /// Whether this parameter is such a list. The first of them stays as it is.
    pub fn copies_list(&mut self, def: DefId, inputs: &[Ty<'tcx>], i: usize) -> bool {
        let list = |t: Ty<'tcx>| match t.kind() {
            ty::Ref(_, of, ty::Mutability::Mut) if self.tr.adt_is(*of, "Vec") => {
                let item = crate::models::generic_first(*of);
                item.is_ref() && item.peel_refs().builtin_index().is_some_and(|t| t.to_string() == "u8")
            }
            _ => false,
        };
        if !list(inputs[i]) || !inputs[..i].iter().any(|&t| list(t)) || !def.is_local() || !self.tr.recurs(def) {
            return false;
        }
        let tcx = self.tr.tcx;
        if tcx.generics_of(def).requires_monomorphization(tcx) {
            return false;
        }
        let Ok((thir, _)) = tcx.thir_body(def.expect_local()) else { return false };
        let thir = Rc::new(thir.borrow().clone());
        let Some(PatKind::Binding { var, subpattern: None, .. }) =
            thir.params.iter().nth(i).and_then(|p| p.pat.as_ref()).map(|p| p.kind.clone())
        else {
            return false;
        };
        let outer = std::mem::replace(&mut self.thir, thir);
        let only = self.only_kept(def, var.0, i);
        self.thir = outer;
        only
    }

    /// Whether nothing else is done with the variable, and it is pushed to after all.
    fn only_kept(&self, def: DefId, var: HirId, i: usize) -> bool {
        let is = |e: ExprId| matches!(self.thir[e].kind, ExprKind::VarRef { id } if id.0 == var);
        let (mut good, mut added) = (0, false);
        for e in self.thir.exprs.indices() {
            let ExprKind::Call { ty, args, .. } = &self.thir[e].kind else { continue };
            if matches!(ty.kind(), ty::FnDef(of, _) if *of == def) {
                good += usize::from(is(self.copied_from(args[i])));
                continue;
            }
            let Some((name, args)) = self.lookup_call(e) else { continue };
            if matches!(name.as_str(), "Vec::push" | "Extend::extend" | "Vec::pop" | "slice::contains")
                && is(self.copied_from(args[0]))
            {
                good += 1;
                added |= !matches!(name.as_str(), "Vec::pop" | "slice::contains");
            }
        }
        added && good == self.thir.exprs.indices().filter(|&e| is(e)).count()
    }

    fn copied_from(&self, e: ExprId) -> ExprId {
        let e = inner(&self.thir, e);
        match self.lookup_call(e) {
            Some((name, args)) if name == "Deref::deref" => self.copied_from(args[0]),
            _ => e,
        }
    }

    /// The parameter's type, once it is known to be such a list.
    pub fn copied_list_type(&mut self, name: &str) -> String {
        self.copied_lists.push(name.to_owned());
        COPIED.into()
    }

    /// What the function does with its lists of copies.
    pub fn with_copies(&self, lines: &mut [String]) {
        for name in &self.copied_lists {
            for text in lines.iter_mut() {
                let made: Vec<String> = text
                    .split('\n')
                    .map(|line| {
                        let line =
                            line.replace(&format!("rs.contains_view({name}, "), &format!("rs.contains_list({name}, "));
                        let added =
                            line.trim_start().strip_prefix(&format!("{name}.push(")).and_then(|x| x.strip_suffix(')'));
                        added.map_or(line.clone(), |x| format!("{name}.push(std.slice.to_vec({x}))"))
                    })
                    .collect();
                *text = made.join("\n");
            }
        }
    }

    /// The argument for such a parameter: another one, or an empty list made for the call.
    pub fn copied_list_argument(&mut self, text: &str, span: Span) -> R<()> {
        let name = text.trim_start_matches("mut ").to_owned();
        if self.copied_lists.contains(&name) {
            return Ok(());
        }
        let made = |of: &str| format!("let {name}: {of} = []");
        match self.out.iter_mut().find(|l| **l == made("Vec<[u8]>")) {
            Some(line) => *line = made(COPIED),
            None => return no(span, "a list of views that a function keeps copies in"),
        }
        Ok(())
    }
}
