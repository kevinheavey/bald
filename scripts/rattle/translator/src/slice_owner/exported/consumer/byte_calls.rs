//! Preserve the operand selected by rustc at explicit byte calls.
//! The input generic and the trait's Self can independently be unsized.
use super::{Changes, Expr, Result, Type, bail, coords, ensure, part};
use syn::{GenericArgument, PathArguments};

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
