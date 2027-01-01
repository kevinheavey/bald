use super::*;

// Rust checks every helper body. Each move and borrow is a direct
// return, including moves of elements that have drop glue.
pub(super) fn module(f: &Family<'_>, ranges: &BTreeSet<(&str, &str)>) -> String {
    let Family { module, path, member, .. } = f;
    let mut text = format!(
        r#"
#[doc(hidden)]
pub mod {module} {{
    pub trait Storage<E>: crate{path} {{
        type Stored;
        fn store(value:Self::Stored) -> Self::{member}<E>;
        fn load(value:Self::{member}<E>) -> Self::Stored;
        fn lend(value:&Self::{member}<E>) -> &Self::Stored;
        fn lend_mut(value:&mut Self::{member}<E>) -> &mut Self::Stored;
    }}
    impl<E,S: crate{path}> Storage<E> for S {{
        type Stored = S::{member}<E>;
        #[inline(always)] fn store(value:Self::Stored)->Self::{member}<E>{{ value }}
        #[inline(always)] fn load(value:Self::{member}<E>)->Self::Stored{{ value }}
        #[inline(always)] fn lend(value:&Self::{member}<E>)->&Self::Stored{{ value }}
        #[inline(always)] fn lend_mut(value:&mut Self::{member}<E>)->&mut Self::Stored{{ value }}
    }}
"#
    );
    if f.count != 0 {
        text.push_str(
            r#"
    mod sealed {
        pub trait Fixed<E> {}
        impl<E,const N:usize> Fixed<E> for [E;N] {}
    }
    pub trait View<E,R>: sealed::Fixed<E> {
        fn view(&self, r:R) -> &[E];
    }
    impl<E,const N:usize> View<E,::core::ops::Range<usize>> for [E;N] {
        #[inline(always)] fn view(&self,r: ::core::ops::Range<usize>) -> &[E] { &self[r] }
    }
"#,
        );
        if ranges.contains(&(f.path, "index_mut")) {
            text.push_str(
                r#"
    pub trait ViewMut<E,R>: View<E,R> {
        fn view_mut(&mut self, r:R) -> &mut [E];
    }
    impl<E,const N:usize> ViewMut<E,::core::ops::Range<usize>> for [E;N] {
        #[inline(always)] fn view_mut(&mut self,r: ::core::ops::Range<usize>) -> &mut [E] { &mut self[r] }
    }
"#,
            );
        }
    }
    text.push_str("}\n");
    text
}

pub(super) fn range_bound(f: &Family<'_>, role: &str, original: &str) -> Result<String> {
    let ty = syn::parse_str::<syn::TraitBound>(original)?;
    let segment = ty.path.segments.last().context("missing array range trait")?;
    let syn::PathArguments::AngleBracketed(args) = &segment.arguments else { bail!("missing range arguments") };
    let Some(syn::GenericArgument::Type(arg)) = args.args.first() else { bail!("missing range type") };
    ensure!(
        ty.lifetimes.is_none()
            && ty.paren_token.is_none()
            && matches!(ty.modifier, syn::TraitBoundModifier::None)
            && args.args.len() == 1,
        "extra restrictions on array range"
    );
    let kind = match role {
        "index" => "View",
        "index_mut" => "ViewMut",
        _ => bail!("unknown range mode"),
    };
    Ok(format!("crate::{}::{kind}<{}, {}>", f.module, f.parameter, &original[arg.span().byte_range()]))
}

pub(super) fn access(b: &Bound<'_>, role: &str, original: &str) -> Result<(String, &'static str)> {
    let (operation, prefix) = match role {
        "lend" => ("lend", ""),
        "lend_mut" => ("lend_mut", ""),
        "borrow" => ("lend", "&"),
        "load" => ("load", ""),
        "store" => ("store", ""),
        _ => bail!("unsupported array field use"),
    };
    let expr = syn::parse_str::<syn::Expr>(original)?;
    let valid = match role {
        "lend" | "lend_mut" => matches!(expr,syn::Expr::Reference(r) if r.mutability.is_some()==(role=="lend_mut") &&
            matches!(*r.expr,syn::Expr::Field(_))),
        "borrow" | "load" => matches!(expr, syn::Expr::Field(_)),
        "store" => true,
        _ => false,
    };
    ensure!(valid, "array field and borrow evidence disagree");
    Ok((
        format!("<{} as crate::{}::Storage<{}>>::{operation}({prefix}{original})", b.owner, b.family.module, b.element),
        operation,
    ))
}

pub(super) fn constant(role: &str, text: &str) -> Result<String> {
    use syn::{Expr, Lit};
    let expr = syn::parse_str::<Expr>(text)?;
    let (receiver, message) = match (role, expr) {
        ("expect", Expr::MethodCall(call)) => {
            let Some(Expr::Lit(l)) = call.args.first() else { bail!("nonliteral array length error") };
            let Lit::Str(msg) = &l.lit else { bail!("non-string array length error") };
            ensure!(
                call.method == "expect"
                    && call.args.len() == 1
                    && call.turbofish.is_none()
                    && !msg.value().contains(['{', '}']),
                "unsupported array length panic formatting"
            );
            (text[call.receiver.span().byte_range()].to_string(), &text[msg.span().byte_range()])
        }
        ("from_ref" | "from_mut", Expr::Call(call)) => {
            let Expr::Path(f) = &*call.func else { bail!("indirect one-element array conversion") };
            let Some(one) = call.args.first() else { bail!("missing one-element input") };
            ensure!(
                call.args.len() == 1 && f.qself.is_none() && f.path.segments.iter().all(|s| s.arguments.is_none()),
                "explicit array conversion arguments"
            );
            let view = if role == "from_ref" { "as_array" } else { "as_mut_array" };
            let arg = &text[one.span().byte_range()];
            (format!("::core::slice::{role}({arg}).{view}::<1>()"), r#""one-element array view""#)
        }
        _ => bail!("unrecognized array constant expression"),
    };
    Ok(format!(
        "match {receiver} {{ ::core::option::Option::Some(__bald_value) => __bald_value, \
        ::core::option::Option::None => ::core::panic!({message}) }}"
    ))
}
