//! `dyn Any`: an enum of the types that become one in the package.
use crate::exprs::Cx;
use crate::host::Dropped;
use crate::tr::{FnOut, R, Tr, no};
use rustc_middle::thir::ExprId;
use rustc_middle::ty::{self, GenericArgsRef, Ty};
use rustc_span::Span;
use rustc_span::def_id::DefId;
use std::collections::{BTreeMap, BTreeSet};

/// The enum's name, and by variant its type and that type's Blood name.
#[derive(Clone, Default)]
pub struct Kinds<'tcx> {
    name: String,
    variants: BTreeMap<String, (Ty<'tcx>, String)>,
}

impl<'tcx> Tr<'tcx> {
    /// Whether this is `dyn Any`, with or without `Send` and `Sync`.
    pub fn is_any(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Dynamic(list, _)
            if list.principal_def_id().is_some_and(|id| self.path(id) == "std::any::Any"))
    }

    pub fn any_name(&mut self) -> String {
        if self.any.name.is_empty() {
            self.any.name = self.unique("AnyValue".into());
        }
        self.any.name.clone()
    }

    fn any_variant(&mut self, t: Ty<'tcx>, span: Span) -> R<String> {
        if t.is_ref() || self.holds_view(t) || self.carries(t) || self.is_any(t) {
            return no(span, format!("a `{t}` as a `dyn Any`"));
        }
        if self.dropped(t) != Dropped::Never {
            return no(span, format!("a `{t}`, which must be dropped, as a `dyn Any`"));
        }
        let shown = self.ty(t, span)?;
        let t = self.tcx.erase_and_anonymize_regions(t);
        let name: String = shown.chars().map(|c| if c.is_ascii_alphanumeric() { c } else { '_' }).collect();
        let name = format!("Of{}{}", name[..1].to_uppercase(), &name[1..]);
        self.any_name();
        match self.any.variants.get(&name) {
            // Two types of Rust can be one of Blood.
            Some((known, _)) if *known != t => no(span, format!("telling `{t}` from `{known}` in a `dyn Any`")),
            _ => {
                self.any.variants.insert(name.clone(), (t, shown));
                Ok(name)
            }
        }
    }

    /// The definition of the enum, if anything uses it.
    pub fn any_text(&self) -> Option<String> {
        let name = Some(&self.any.name).filter(|n| !n.is_empty())?;
        let list: String = self.any.variants.iter().map(|(variant, (_, of))| format!("{variant}({of})\n")).collect();
        Some(format!("/// What a `dyn Any` is here.\npub enum {name} {{\nNothing\n{list}}}\n"))
    }
}

impl<'tcx> Cx<'_, 'tcx> {
    /// A `Box<T>` as a `Box<dyn Any>`.
    pub fn any_box(&mut self, source: ExprId, span: Span) -> R<String> {
        let from = self.et(source);
        let of = from.boxed_ty().unwrap();
        if self.tr.is_any(of) {
            return self.val(source);
        }
        let variant = self.tr.any_variant(of, span)?;
        let name = self.tr.any_name();
        let boxed = self.val(source)?;
        let value = match boxed.strip_prefix("Box.new(").and_then(|x| x.strip_suffix(')')) {
            Some(value) => value.to_owned(),
            None => {
                let shown = self.tr.ty(from, span)?;
                format!("Box.take(mut {})", self.temp("boxed", &shown, &boxed))
            }
        };
        Ok(format!("Box.new({name}.{variant}({value}))"))
    }

    /// The methods of a `dyn Any` and of a `Box` of one.
    pub fn any_call(
        &mut self,
        def: DefId,
        generic: GenericArgsRef<'tcx>,
        args: &[ExprId],
        output: Ty<'tcx>,
        span: Span,
    ) -> R<Option<String>> {
        let Some(of) = args.first().map(|&a| self.et(a)) else { return Ok(None) };
        let method = self.tr.tcx.item_name(def).to_string();
        let boxed = of.boxed_ty().is_some_and(|t| self.tr.is_any(t));
        if !boxed && !(of.is_ref() && self.tr.is_any(of.peel_refs())) {
            return Ok(None);
        }
        if !matches!((method.as_str(), boxed), ("downcast", true) | ("downcast_ref" | "is", false)) {
            return no(span, format!("`{method}` of a `dyn Any`"));
        }
        // The first can be the allocator of the box.
        let t = generic.types().last().filter(|t| !self.tr.is_any(*t));
        let Some(t) = t else { return no(span, format!("`{method}` of a `dyn Any`")) };
        let variant = self.tr.any_variant(t, span)?;
        let name = self.tr.any_name();
        let x = self.val(args[0])?;
        if method == "is" {
            return Ok(Some(format!("{x} is .{variant}(_)")));
        }
        let result = self.tr.ty(output, span)?;
        let (param, body) = if boxed {
            let body = format!(
                "match move Box.take(mut x) {{\n.{variant}(v) => .Ok(Box.new(v))\nother => .Err(Box.new(other))\n}}"
            );
            (format!("move x: Box<{name}>"), body)
        } else {
            (format!("x: {name}"), format!("match x {{\n.{variant}(v) => .Some(v)\n_ => .None\n}}"))
        };
        let short = self.tr.short(t);
        let helper = self.tr.helper(format!("any {method} {variant}"), format!("{method}_{short}"), |_, helper| {
            Ok(FnOut {
                name: helper.to_owned(),
                head: format!("fn {helper}({param})"),
                result: format!(" -> {result}"),
                body: format!("{{\n{body}\n}}"),
                calls: BTreeSet::new(),
                needs: BTreeSet::new(),
            })
        })?;
        self.calls.insert(helper.clone());
        Ok(Some(format!("{helper}({x})")))
    }
}
