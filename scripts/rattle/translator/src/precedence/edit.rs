use super::{Result, Selection, ensure};
use anyhow::Context;
use std::{collections::BTreeMap, ops::Range};
use syn::{Expr, ExprMethodCall, ItemTrait, PathArguments, TypeParamBound, spanned::Spanned, visit::Visit};

#[derive(Default)]
struct Syntax<'a> {
    bounds: BTreeMap<usize, (usize, Range<usize>)>,
    calls: BTreeMap<usize, &'a ExprMethodCall>,
}

impl<'a> Visit<'a> for Syntax<'a> {
    fn visit_item_trait(&mut self, item: &'a ItemTrait) {
        for bound in &item.supertraits {
            if let TypeParamBound::Trait(t) = bound
                && t.paren_token.is_none()
                && t.lifetimes.is_none()
                && matches!(t.modifier, syn::TraitBoundModifier::None)
                && let Some(name) = t.path.get_ident()
            {
                let range = name.span().byte_range();
                self.bounds.insert(range.start, (item.ident.span().byte_range().start, range));
            }
        }
        syn::visit::visit_item_trait(self, item);
    }

    fn visit_expr_method_call(&mut self, expr: &'a ExprMethodCall) {
        self.calls.insert(expr.receiver.span().byte_range().start, expr);
        syn::visit::visit_expr_method_call(self, expr);
    }
}

pub(super) fn rewrite(input: &str, edits: &[Selection]) -> Result<String> {
    let syntax = syn::parse_file(input)?;
    let mut found = Syntax::default();
    found.visit_file(&syntax);
    let mut changes = vec![];
    for edit in edits {
        match edit {
            Selection::Parents { weak, strong } => {
                let (a, early) = found.bounds.get(weak).context("expected an unconstrained direct supertrait")?;
                let (b, late) = found.bounds.get(strong).context("expected an equality-bearing direct supertrait")?;
                ensure!(a == b && early.end < late.start, "unrelated supertrait bounds");
                changes.push((early.clone(), input[late.clone()].to_owned()));
                changes.push((late.clone(), input[early.clone()].to_owned()));
            }
            Selection::Call { recv, member, path } => {
                let call = found.calls.get(recv).context("expected a direct method")?;
                let Expr::Path(local) = &*call.receiver else { anyhow::bail!("expected a named local") };
                let name = local.path.get_ident().context("expected a plain variable")?;
                let target = syn::parse_str::<syn::Path>(path)?;
                ensure!(
                    target.leading_colon.is_none()
                        && target.segments.len() >= 2
                        && target.segments.iter().all(|s| matches!(s.arguments, PathArguments::None))
                        && target.segments.last().is_some_and(|s| s.ident == call.method)
                        && local.qself.is_none()
                        && local.attrs.is_empty()
                        && call.attrs.is_empty()
                        && call.turbofish.is_none()
                        && call.args.len() == 1
                        && call.method.span().byte_range().start == *member,
                    "different method or receiver"
                );
                let prefix = *recv..call.paren_token.span.open().byte_range().end;
                ensure!(
                    input.get(prefix.clone()) == Some(&format!("{name}.{}(", call.method)),
                    "expected direct receiver syntax"
                );
                changes.push((prefix, format!("crate::{path}(&mut {name}, ")));
            }
        }
    }
    changes.sort_by_key(|(r, _)| r.start);
    let mut output = input.to_owned();
    let mut limit = input.len();
    for (range, replacement) in changes.into_iter().rev() {
        ensure!(range.end <= limit, "overlapping trait resolution edits");
        limit = range.start;
        output.replace_range(range, &replacement);
    }
    syn::parse_file(&output)?;
    Ok(output)
}
