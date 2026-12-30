//! Enums with a value in them that has a cell.
//!
//! Blood clones an enum that a pattern takes a part of, and clones no cell. It only lends a part
//! whose type is a parameter. So these enums have a parameter for each part, and a function for
//! each part lends it. The patterns themselves name nothing.
use crate::exprs::{Cx, Var};
use crate::pats::Tested;
use crate::tr::{FnOut, R, Tr, field_name, variant_name};
use rustc_abi::VariantIdx;
use rustc_hir::def::CtorKind;
use rustc_middle::thir::{FieldPat, Pat, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::Span;
use std::collections::BTreeSet;

impl<'tcx> Tr<'tcx> {
    /// The types of the parts of such an enum, by variant.
    pub fn open_parts(&self, t: Ty<'tcx>) -> Option<Vec<Vec<Ty<'tcx>>>> {
        let ty::Adt(def, args) = t.kind() else { return None };
        if !def.is_enum() || !def.did().is_local() || self.is_copy(t) || self.derived_eq(t) {
            return None;
        }
        let of = |f: &ty::FieldDef| self.tcx.normalize_erasing_regions(self.env(), f.ty(self.tcx, args));
        let parts: Vec<Vec<_>> = def.variants().iter().map(|v| v.fields.iter().map(of).collect()).collect();
        let all = || parts.iter().flatten();
        let open = all().any(|t| !t.is_ref() && self.has_boxed_once(*t))
            && !all().any(|t| self.holds(*t, *def) || self.is_function_ref(*t) || !self.function_places(*t).is_empty())
            && self.kept_fields(*def).count() == all().count()
            && self.lent_fields(t).is_empty();
        open.then_some(parts)
    }

    /// The name of such an enum without its parts.
    pub fn bare_name(shown: &str) -> &str {
        shown.split('<').next().unwrap()
    }

    /// `T0, T1`, and the number of a part among them.
    fn part_names(parts: &[Vec<Ty<'tcx>>], variant: VariantIdx, field: usize) -> (String, usize) {
        let count = parts.iter().flatten().count();
        let at = parts[..variant.as_usize()].iter().flatten().count() + field;
        ((0..count).map(|i| format!("T{i}")).collect::<Vec<_>>().join(", "), at)
    }

    /// The function that lends a part.
    fn part_function(&mut self, t: Ty<'tcx>, variant: VariantIdx, field: usize, span: Span) -> R<String> {
        let shown = self.ty(t, span)?;
        let name = Self::bare_name(&shown).to_owned();
        let ty::Adt(def, _) = t.kind() else { unreachable!() };
        let parts = self.open_parts(t).unwrap();
        let of = def.variant(variant);
        let (names, at) = Self::part_names(&parts, variant, field);
        let word = variant_name(of);
        let short = if of.fields.len() == 1 { word.clone() } else { format!("{word}_{field}") };
        let place = &of.fields[rustc_abi::FieldIdx::from_usize(field)];
        let taken = match of.ctor_kind() {
            None if of.fields.len() == 1 => format!(" {{ {}: part }}", field_name(place)),
            None => format!(" {{ {}: part, .. }}", field_name(place)),
            _ => {
                let given = (0..of.fields.len()).map(|i| if i == field { "part" } else { "_" });
                format!("({})", given.collect::<Vec<_>>().join(", "))
            }
        };
        let rest =
            if def.variants().len() == 1 { String::new() } else { format!("\n_ => rs.unreachable<view T{at}>()") };
        self.helper(format!("part {name} {word} {field}"), format!("{name}_{short}").to_lowercase(), |_, helper| {
            Ok(FnOut {
                name: helper.to_owned(),
                head: format!("fn {helper}<{names}>(x: {name}<{names}>)"),
                result: format!(" -> view T{at} from {{ x }}"),
                body: format!("{{\nmatch x {{\n.{word}{taken} => part{rest}\n}}\n}}"),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// A part of the enum that `x` names, which has this variant.
    pub fn open_part(&mut self, x: &str, t: Ty<'tcx>, variant: VariantIdx, field: usize, span: Span) -> R<String> {
        let of = self.tr.open_parts(t).unwrap()[variant.as_usize()][field];
        let function = self.tr.part_function(t, variant, field, span)?;
        self.calls.insert(function.clone());
        let shown = self.tr.ty(t, span)?;
        let types = &shown[Tr::bare_name(&shown).len()..];
        // Blood takes a `view str` for a `str` where it finds the types itself.
        let types = if types.contains("view ") { types } else { "" };
        let part = format!("{function}{types}({x})");
        if !of.is_ref() && !self.tr.is_copy(of) {
            return Ok(part);
        }
        Ok(format!("rs.given<{}>({part})", self.tr.ty(of, span)?))
    }

    /// What `within` is for a pattern that is asked about `text`.
    pub fn asks_within(&self, text: &str) -> String {
        if text.starts_with("move ") || self.is_path(text) { text.to_owned() } else { String::new() }
    }

    /// A pattern for a variant of such an enum. `None` for one that takes the enum apart.
    pub fn open_pattern(
        &mut self,
        t: Ty<'tcx>,
        variant: VariantIdx,
        subs: &[FieldPat<'tcx>],
        out: &mut Tested<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let whole = self.within.clone();
        if whole.is_empty() || whole.starts_with("move ") {
            return Ok(None);
        }
        let Some(parts) = self.tr.open_parts(t) else { return Ok(None) };
        let ty::Adt(def, _) = t.kind() else { unreachable!() };
        for sub in subs {
            let of = parts[variant.as_usize()][sub.field.as_usize()];
            if matches!(sub.pattern.kind, PatKind::Wild) {
                continue;
            }
            let part = self.open_part(&whole, t, variant, sub.field.as_usize(), span)?;
            let before = out.binds.len();
            let conds = self.probe_part(&sub.pattern, &part, of, out)?;
            out.conds.extend(conds);
            // Each is a variable in the arm.
            out.binds[before..].iter_mut().for_each(|b| b.3 = true);
        }
        let of = def.variant(variant);
        let name = variant_name(of);
        Ok(Some(match of.ctor_kind() {
            Some(CtorKind::Const) => format!(".{name}"),
            Some(CtorKind::Fn) => format!(".{name}({})", vec!["_"; of.fields.len()].join(", ")),
            None => format!(".{name} {{ .. }}"),
        }))
    }

    fn probe_part(&mut self, pat: &Pat<'tcx>, part: &str, of: Ty<'tcx>, out: &mut Tested<'tcx>) -> R<Vec<String>> {
        if let PatKind::Binding { var, ty, subpattern: None, .. } = &pat.kind {
            if !out.binds.iter().any(|b| b.0 == var.0) {
                out.binds.push((var.0, part.to_owned(), self.mono(*ty), true));
            }
            return Ok(Vec::new());
        }
        self.probe(pat, part, of, out)
    }

    /// Variables for the parts that a `let .. else` found.
    pub fn name_parts(&mut self, tested: &Tested<'tcx>, span: Span) -> R<()> {
        for (var, name, t, _) in &tested.binds {
            if name.contains('(') {
                let shown = self.tr.ty(*t, span)?;
                let local = self.temp(self.tr.tcx.hir_name(*var).as_str(), &shown, name);
                if shown.starts_with("view ") {
                    self.see_view(&local);
                }
                self.vars.insert(*var, Var::Text(local));
            }
        }
        Ok(())
    }
}
