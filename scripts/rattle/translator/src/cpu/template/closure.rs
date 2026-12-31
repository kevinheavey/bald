//! Direct conditions in closure arguments to local item macros.
use super::*;
use syn::{Expr, ItemMacro, Macro, Token, punctuated::Punctuated};

// Restrict the accepted matcher to one unrepeated, comma-separated
// sequence. The closure must be an expression captured exactly once.
fn signature(rule: &ItemMacro) -> Option<(Vec<(String, String)>, TokenStream)> {
    let arm = rule.mac.tokens.clone().into_iter().collect::<Vec<_>>();
    let [T::Group(params), T::Punct(eq), T::Punct(gt), T::Group(body), rest @ ..] = &*arm else { return None };
    if eq.as_char() != '='
        || gt.as_char() != '>'
        || !(rest.is_empty() || matches!(rest,[T::Punct(end)] if end.as_char()==';'))
    {
        return None;
    }
    let params = params.stream().into_iter().collect::<Vec<_>>();
    let mut tail = &params[..];
    let mut formals = Vec::new();
    while !tail.is_empty() {
        let [T::Punct(sig), T::Ident(id), T::Punct(colon), T::Ident(kind), rest @ ..] = tail else { return None };
        if sig.as_char() != '$' || colon.as_char() != ':' || !(kind == "ident" || kind == "expr") {
            return None;
        }
        formals.push((id.to_string(), kind.to_string()));
        tail = match rest {
            [] => break,
            [T::Punct(comma), next @ ..] if comma.as_char() == ',' => next,
            _ => return None,
        };
    }
    Some((formals, body.stream()))
}

// Count every occurrence, including inside nested delimiters. Using the
// argument as data, through another macro or more than once is unsupported.
fn calls(stream: TokenStream, name: &str, opaque: bool) -> Option<usize> {
    let mut count = 0;
    let list = stream.into_iter().collect::<Vec<_>>();
    for (i, t) in list.iter().enumerate() {
        if let [T::Punct(dollar), T::Ident(id), rest @ ..] = &list[i..]
            && dollar.as_char() == '$'
            && id == name
        {
            if opaque || !matches!(rest,[T::Group(args),..] if args.delimiter()==Delimiter::Parenthesis) {
                return None;
            }
            count += 1;
        }
        if let T::Group(group) = t {
            let nested = opaque || matches!(list[..i].last(),Some(T::Punct(p)) if matches!(p.as_char(),'!'|'$'));
            count += calls(group.stream(), name, nested)?;
        }
    }
    Some(count)
}

#[derive(Default)]
struct Conditions(BTreeSet<(usize, usize)>);

impl<'ast> Visit<'ast> for Conditions {
    fn visit_expr_if(&mut self, node: &'ast syn::ExprIf) {
        if let Expr::Macro(expr) = &*node.cond {
            let span = expr.mac.span().byte_range();
            self.0.insert((span.start, span.end));
        }
        syn::visit::visit_expr_if(self, node);
    }
}

pub(super) fn checked(rule: &ItemMacro, invocation: &Macro, start: usize, end: usize) -> bool {
    let span = invocation.span().byte_range();
    if span.start > start || end > span.end || invocation.path.get_ident() != rule.ident.as_ref() {
        return false;
    }
    let Some((formals, body)) = signature(rule) else { return false };
    let Ok(args) = invocation.parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated) else { return false };
    if formals.len() != args.len() {
        return false;
    }
    for (arg, (name, kind)) in args.iter().zip(formals) {
        if let Expr::Closure(closure) = arg
            && kind == "expr"
        {
            let mut conditions = Conditions::default();
            conditions.visit_expr(&closure.body);
            if conditions.0.contains(&(start, end)) {
                return calls(body, &name, false) == Some(1);
            }
        }
    }
    false
}
