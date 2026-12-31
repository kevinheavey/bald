//! Tokenize compiler expansions without losing delimiters, punctuation
//! spacing or literal contents, including multiline raw strings.
use anyhow::{Context, Result};
use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};

fn flatten(stream: TokenStream, out: &mut Vec<String>) {
    let mut iter = stream.into_iter().peekable();
    while let Some(token) = iter.next() {
        match token {
            TokenTree::Group(group) => {
                let (open, close) = match group.delimiter() {
                    Delimiter::Parenthesis => ("(", ")"),
                    Delimiter::Brace => ("{", "}"),
                    Delimiter::Bracket => ("[", "]"),
                    Delimiter::None => ("<group>", "</group>"),
                };
                out.push(open.to_owned());
                flatten(group.stream(), out);
                out.push(close.to_owned());
            }
            // Both '&&' and '& &' have two ampersands. Their different
            // spacing can select different operators and evaluations.
            // A generic closer next to a comma is joint in a parameter
            // list but alone at the end of the recorded fragment.
            TokenTree::Punct(p)
                if p.spacing() == Spacing::Joint
                    && !matches!(iter.peek(),Some(TokenTree::Punct(q)) if matches!(q.as_char(),','|';')) =>
            {
                out.push(format!("joint:{p}"))
            }
            _ => out.push(token.to_string()),
        }
    }
}

pub(crate) fn tokens(value: &str) -> Result<Vec<String>> {
    let mut result = Vec::new();
    flatten(value.parse().ok().context("cannot tokenize expansion")?, &mut result);
    Ok(result)
}
