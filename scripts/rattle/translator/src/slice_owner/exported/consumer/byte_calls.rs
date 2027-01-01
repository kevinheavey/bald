//! Preserve the operand selected by rustc at explicit byte calls.
//! The input generic and the trait's Self can independently be unsized.
use super::{Changes, Expr, Result, Type, bail, coords, ensure, part};
use syn::{GenericArgument, PathArguments};

// For &[u8] the pinned Rust Default implementation is exactly &[].
// This retains the byte-aligned dangling address used by zero-length
// copies. No integer address or allocation is introduced. Do not lose
// side effects, the identity of other zero-sized arrays, or the offset
// of a zero-length view into a nonempty slice.
pub(super) fn empty(text: &str, role: &str) -> Result<String> {
    let parsed = syn::parse_str::<Expr>(text)?;
    let mut expr = &parsed;
    let mut call = false;
    let kind = loop {
        match expr {
            Expr::Paren(p) if p.attrs.is_empty() => expr = &p.expr,
            Expr::MethodCall(m)
                if !call
                    && m.attrs.is_empty()
                    && m.method == "as_slice"
                    && m.turbofish.is_none()
                    && m.args.is_empty() =>
            {
                call = true;
                expr = &m.receiver;
            }
            Expr::Lit(l) if l.attrs.is_empty() && matches!(&l.lit, syn::Lit::ByteStr(s) if s.value().is_empty()) => {
                break if call { "byte_literal_slice" } else { "byte_literal" };
            }
            Expr::Reference(r)
                if r.attrs.is_empty()
                    && r.mutability.is_none()
                    && matches!(&*r.expr, Expr::Array(a) if a.attrs.is_empty() && a.elems.is_empty()) =>
            {
                break if call { "array_literal_slice" } else { "array_literal" };
            }
            _ => bail!("unrecognized empty byte slice"),
        }
    };
    ensure!(kind == role, "unexpected empty byte literal");
    Ok("<&[::core::primitive::u8] as ::core::default::Default>::default()".into())
}

pub(super) fn project(text: &str, lo: usize, hi: usize, role: &str, changes: &mut Changes) -> Result<()> {
    let fragment = &text[lo..hi];
    let expression = syn::parse_str::<Expr>(fragment)?;
    match role {
        "input_self" => {
            let Expr::Path(f) = expression else { bail!("indirect byte trait call") };
            ensure!(f.qself.is_none() && f.path.segments.len() >= 2, "unexpected byte trait path");
            let tr = f.path.segments.iter().rev().nth(1).unwrap();
            let end = lo + coords(tr).1;
            changes.0.push((lo..lo, "<[u8] as ".into()));
            changes.0.push((end..end, ">".into()));
        }
        "byte_input" => {
            let Expr::Call(call) = expression else { bail!("indirect local byte input") };
            let Expr::Path(f) = *call.func else { bail!("indirect byte function") };
            let PathArguments::AngleBracketed(a) = &f.path.segments.last().unwrap().arguments else {
                bail!("implicit byte type")
            };
            let Some(GenericArgument::Type(t @ Type::Slice(_))) = a.args.first() else {
                bail!("expected byte slice type")
            };
            ensure!(a.args.len() == 1 && call.args.len() == 1, "unexpected generic byte call");
            let ty = lo + coords(t).0;
            let (start, end) = coords(&call.args[0]);
            changes.0.push((ty..ty, "&".into()));
            changes.0.push((lo + start..lo + start, "&(".into()));
            changes.0.push((lo + end..lo + end, ")".into()));
        }
        "os_bytes" => {
            let Expr::Call(call) = expression else { bail!("indirect OS byte input") };
            let Some(Expr::Reference(loan)) = call.args.first() else { bail!("expected a borrowed Cow") };
            ensure!(call.args.len() == 1 && loan.mutability.is_none(), "mutable OS byte input");
            ensure!(!text.contains("__bald_os_loan"), "OS byte loan name already in use");
            let (start, end) = coords(loan);
            // The scrutinee keeps a temporary Cow alive for the original
            // statement. Scope the standard trait to the new method call
            // alone, even inside no_implicit_prelude. A rival extension
            // must cause an ambiguity, never silently win.
            changes.0.push((lo + start..lo + start, "match ".into()));
            changes.0.push((
                lo + end..lo + end,
                " { __bald_os_loan => { use ::core::convert::AsRef as _; __bald_os_loan.as_ref() } }".into(),
            ));
        }
        "byte_subslice" | "byte_subslice_mut" => {
            let (source, index) = match &expression {
                Expr::Call(c) if c.args.len() == 2 => (&c.args[0], &c.args[1]),
                Expr::MethodCall(c) if c.args.len() == 1 => (&*c.receiver, &c.args[0]),
                _ => bail!("indirect byte slice subscript"),
            };
            let receiver = part(fragment, source);
            let subscript = part(fragment, index);
            let borrow = if role == "byte_subslice" { "&" } else { "&mut " };
            changes.0.push((lo..hi, format!("({borrow}(*({receiver}))[{subscript}])")));
        }
        _ => bail!("unknown byte call"),
    }
    Ok(())
}

#[test]
fn empty_slice_requires_literal_syntax() -> Result<()> {
    for (source, role) in [
        ("b\"\"", "byte_literal"),
        ("br\"\".as_slice()", "byte_literal_slice"),
        ("&[]", "array_literal"),
        ("(&[]).as_slice()", "array_literal_slice"),
    ] {
        assert!(empty(source, role)?.ends_with("::default()"));
        assert!(empty(source, "other").is_err());
    }
    for other in [
        "b\"x\"",
        "b\"x\".as_slice()",
        "bytes.as_slice()",
        "make().as_slice()",
        "&mut []",
        "&[0; 0]",
        "&f()[..0]",
        "Other::as_slice(&[])",
        "b\"\".as_ref()",
        "b\"\".as_slice().as_slice()",
    ] {
        for role in ["byte_literal", "array_literal", "byte_literal_slice", "array_literal_slice"] {
            assert!(empty(other, role).is_err());
        }
    }
    Ok(())
}
