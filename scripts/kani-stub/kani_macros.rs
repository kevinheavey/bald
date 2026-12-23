//! Kani's attributes, for type checking the proofs without Kani.
//! See `scripts/check-kani-compile.py`.

extern crate proc_macro;

use proc_macro::{Delimiter, Group, TokenStream, TokenTree};

/// Functions that proofs replace although Rust does not let them name them:
/// Kani ignores visibility. Only their replacements are checked.
const PRIVATE: &[&str] = &[
    "bald_args_parse_macho::dylib_versions::call_detector",
    "Cursor::full",
    "OutSecs::primary_section",
    "TargetContext::store",
    "TargetContext::wide_identity",
];

/// Kani itself calls the function, so allow it to look unused.
#[proc_macro_attribute]
pub fn proof(_: TokenStream, item: TokenStream) -> TokenStream {
    let mut output: TokenStream = "#[allow(dead_code)]".parse().unwrap();
    output.extend(item);
    output
}

#[proc_macro_attribute]
pub fn unwind(bound: TokenStream, item: TokenStream) -> TokenStream {
    prepend(item, &format!("const _: u32 = {bound};"))
}

#[proc_macro_attribute]
pub fn solver(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}

#[proc_macro_attribute]
pub fn should_panic(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}

/// Require both functions to exist and to have the same type.
#[proc_macro_attribute]
pub fn stub(paths: TokenStream, item: TokenStream) -> TokenStream {
    let paths = split(paths);
    let [original, replacement] = paths.as_slice() else {
        panic!("kani::stub needs the original and its replacement");
    };
    // Nor does Rust let a program name a destructor.
    let name = original.to_string().replace(' ', "");
    let check = if PRIVATE.contains(&name.as_str()) || name.ends_with(">::drop") {
        format!("let _ = {replacement};")
    } else {
        format!("let _ = [{original}, {replacement}];")
    };
    prepend(item, &check)
}

/// Require every field to have a value of its own, as Kani's derive does.
#[proc_macro_derive(Arbitrary)]
pub fn arbitrary(item: TokenStream) -> TokenStream {
    let mut tokens = item.into_iter().skip_while(
        |token| !matches!(token, TokenTree::Ident(word) if ["struct", "enum"].contains(&word.to_string().as_str())),
    );
    let kind = tokens.next().expect("a struct or an enum").to_string();
    let name = tokens.next().expect("a name");
    let body = match tokens.next() {
        Some(TokenTree::Group(body)) => Some(body),
        Some(TokenTree::Punct(end)) if end.as_char() == ';' => None,
        _ => panic!("the stub of kani::Arbitrary does not support generic types; extend scripts/kani-stub"),
    };
    let values = if kind == "struct" {
        value("Self", body.as_ref())
    } else {
        split(body.expect("variants").stream())
            .into_iter()
            .map(|variant| {
                let mut tokens = declaration(variant).into_iter();
                let name = tokens.next().expect("a variant's name");
                let fields = tokens.next();
                let fields = if let Some(TokenTree::Group(fields)) = &fields { Some(fields) } else { None };
                value(&format!("Self::{name}"), fields)
            })
            .collect()
    };
    format!("impl kani::Arbitrary for {name} {{ fn any() -> Self {{ {values} unreachable!() }} }}").parse().unwrap()
}

/// A statement that builds `name` from arbitrary fields.
fn value(name: &str, fields: Option<&Group>) -> String {
    let Some(fields) = fields else {
        return format!("let _ = {name};");
    };
    let count = split(fields.stream()).into_iter();
    if fields.delimiter() == Delimiter::Parenthesis {
        return format!("let _ = {name}({});", count.map(|_| "kani::any(),").collect::<String>());
    }
    let fields: String = count
        .map(|field| format!("{}: kani::any(),", declaration(field).into_iter().next().expect("a field's name")))
        .collect();
    format!("let _ = {name} {{ {fields} }};")
}

/// A field or variant without its attributes and visibility.
fn declaration(tokens: TokenStream) -> TokenStream {
    let mut tokens = tokens.into_iter().peekable();
    while let Some(token) = tokens.peek() {
        let text = token.to_string();
        if text != "#" && text != "pub" {
            break;
        }
        tokens.next();
        // An attribute's brackets, or the scope of a visibility.
        if text == "#" || matches!(tokens.peek(), Some(TokenTree::Group(_))) {
            tokens.next();
        }
    }
    tokens.collect()
}

/// Split at commas outside angle brackets. Groups hide the other commas.
fn split(tokens: TokenStream) -> Vec<TokenStream> {
    let mut parts = vec![Vec::new()];
    let mut depth = 0;
    let mut arrow = false;
    for token in tokens {
        let punct = if let TokenTree::Punct(punct) = &token { punct.as_char() } else { ' ' };
        match punct {
            '<' => depth += 1,
            '>' if !arrow => depth -= 1,
            _ => {}
        }
        arrow = punct == '-';
        if punct == ',' && depth == 0 {
            parts.push(Vec::new());
        } else {
            parts.last_mut().unwrap().push(token);
        }
    }
    parts.into_iter().filter(|part| !part.is_empty()).map(|part| part.into_iter().collect()).collect()
}

/// Put `code` first in the function's body.
fn prepend(item: TokenStream, code: &str) -> TokenStream {
    let mut tokens: Vec<_> = item.into_iter().collect();
    let Some(TokenTree::Group(body)) = tokens.pop() else {
        panic!("expected a function with a body");
    };
    let mut inside: TokenStream = code.parse().unwrap();
    inside.extend(body.stream());
    tokens.push(TokenTree::Group(Group::new(body.delimiter(), inside)));
    tokens.into_iter().collect()
}
