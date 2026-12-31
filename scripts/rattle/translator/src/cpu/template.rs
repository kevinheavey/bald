//! Recognize fixed feature tests and annotated functions in the output
//! side of local macro_rules arms. Never inspect the matcher as Rust code.
use proc_macro2::{Delimiter, TokenStream, TokenTree as T};
use std::collections::{BTreeMap, BTreeSet};
use syn::{spanned::Spanned, visit::Visit};
mod closure;

#[derive(Default)]
pub(super) struct Syntax {
    pub attrs: BTreeMap<usize, usize>,
    pub calls: BTreeSet<(usize, usize)>,
    pub functions: BTreeSet<(usize, usize)>,
    pub conditions: BTreeSet<(usize, usize, usize)>,
    rules: BTreeMap<usize, syn::ItemMacro>,
    invocations: Vec<syn::Macro>,
}

impl<'ast> Visit<'ast> for Syntax {
    fn visit_attribute(&mut self, attr: &'ast syn::Attribute) {
        if attr.path().is_ident("target_feature") {
            let range = attr.span().byte_range();
            self.attrs.insert(range.start, range.end);
        }
    }
    fn visit_expr_macro(&mut self, expr: &'ast syn::ExprMacro) {
        let r = expr.mac.span().byte_range();
        self.calls.insert((r.start, r.end));
    }
    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if item.ident.is_none() && item.mac.path.get_ident().is_some() {
            self.invocations.push(item.mac.clone());
        }
        if item.mac.path.is_ident("macro_rules")
            && let Some(name) = &item.ident
            && item
                .attrs
                .iter()
                .all(|a| a.path().is_ident("doc") || a.path().is_ident("allow") || a.path().is_ident("cfg"))
        {
            let ident = name.span().byte_range().start;
            self.rules.insert(ident, item.clone());
            let tokens = item.mac.tokens.clone().into_iter().collect::<Vec<_>>();
            for arm in tokens.windows(3) {
                if let [T::Punct(eq), T::Punct(gt), T::Group(body)] = arm
                    && eq.as_char() == '='
                    && gt.as_char() == '>'
                {
                    self.body(ident, body.stream());
                }
            }
        }
    }
}

fn annotated(mut tail: &[T]) -> bool {
    // Preserve architecture guards and inlining hints verbatim. No
    // procedural attribute can intervene before the unsafe function.
    while let [T::Punct(hash), T::Group(attr), rest @ ..] = tail
        && hash.as_char() == '#'
        && attr.delimiter() == Delimiter::Bracket
        && (matches!(attr.stream().into_iter().next(),Some(T::Ident(id)) if id=="cfg")
            || matches!(&*attr.stream().into_iter().collect::<Vec<_>>(), [T::Ident(id)] if id=="inline"))
    {
        tail = rest;
    }
    matches!(tail,[T::Ident(a),T::Ident(b),..] if a=="unsafe" && b=="fn")
}

impl Syntax {
    pub fn closure_argument(&self, definition: usize, start: usize, end: usize) -> bool {
        self.rules
            .get(&definition)
            .is_some_and(|rule| self.invocations.iter().any(|call| closure::checked(rule, call, start, end)))
    }

    fn body(&mut self, ident: usize, stream: TokenStream) {
        let tokens = stream.into_iter().collect::<Vec<_>>();
        for (i, t) in tokens.iter().enumerate() {
            if let [T::Punct(hash), T::Group(attr), rest @ ..] = &tokens[i..]
                && hash.as_char() == '#'
                && attr.delimiter() == Delimiter::Bracket
                && annotated(rest)
            {
                self.functions.insert((hash.span().byte_range().start, attr.span().byte_range().end));
            }
            let T::Group(group) = t else { continue };
            if group.delimiter() != Delimiter::Brace {
                continue;
            }
            let previous = &tokens[..i];
            // The feature expression must occupy the entire condition.
            // Its exact name and literal are checked against source separately.
            if let [.., T::Punct(bang), T::Group(args)] = previous
                && bang.as_char() == '!'
                && args.delimiter() == Delimiter::Parenthesis
                && let Some([_, first, ..]) =
                    previous.iter().rposition(|t| matches!(t,T::Ident(n) if n=="if")).map(|start| &previous[start..])
            {
                self.conditions.insert((ident, first.span().byte_range().start, args.span().byte_range().end));
            }
            if !matches!(previous.last(),Some(T::Punct(p)) if p.as_char()=='!')
                && !matches!(previous,[..,T::Ident(kw),T::Punct(bang),T::Ident(_)] if kw=="macro_rules" && bang.as_char()=='!')
            {
                self.body(ident, group.stream());
            }
        }
    }
}
