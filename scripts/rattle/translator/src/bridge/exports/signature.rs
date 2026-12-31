//! One checked signature drives both ends of the boundary. In Rattle's
//! C ABI a slice argument is two independent arguments. A struct holding
//! an address and length can use a different set of registers.
use super::*;
use syn::{FnArg, ItemFn, ReturnType, Type, Visibility};

#[derive(Clone)]
struct Parameter {
    element: String,
    slice: Option<bool>,
}
impl Parameter {
    fn read(arg: &FnArg) -> Result<Self> {
        let FnArg::Typed(t) = arg else { bail!("receiver in export") };
        ensure!(t.attrs.is_empty(), "conditional export argument");
        if let Type::Reference(r) = t.ty.as_ref() {
            ensure!(r.lifetime.is_none(), "only elided input lifetimes");
            let Type::Slice(s) = r.elem.as_ref() else { bail!("expected a borrowed scalar slice") };
            return Ok(Self { element: super::super::data(&s.elem)?, slice: Some(r.mutability.is_some()) });
        }
        Ok(Self { element: super::super::data(&t.ty)?, slice: None })
    }
    fn ty(&self) -> String {
        match self.slice {
            Some(true) => format!("&mut [{}]", self.element),
            Some(false) => format!("&[{}]", self.element),
            None => self.element.clone(),
        }
    }
    fn argument(&self, i: usize) -> String {
        format!("a{i}: {}", self.ty())
    }
    fn wire(&self, i: usize) -> String {
        match self.slice {
            Some(m) => format!("p{i}: *{} {}, n{i}: usize", if m { "mut" } else { "const" }, self.element),
            None => self.argument(i),
        }
    }
    fn send(&self, i: usize) -> String {
        match self.slice {
            Some(m) => format!("a{i}.{}(), a{i}.len()", if m { "as_mut_ptr" } else { "as_ptr" }),
            None => format!("a{i}"),
        }
    }
    fn receive(&self, i: usize) -> String {
        match self.slice {
            Some(m) => format!("unsafe {{ ::core::slice::from_raw_parts{}(p{i}, n{i}) }}", if m { "_mut" } else { "" }),
            None => format!("a{i}"),
        }
    }
}

pub(super) struct Binding {
    pub entry: String,
    pub caller: String,
    pub control: String,
    pub report: Value,
}

pub(super) fn generate(id: &str, func: &ItemFn, label: &str) -> Result<Binding> {
    let s = &func.sig;
    super::super::plain(&func.attrs)?;
    ensure!(
        !func
            .attrs
            .iter()
            .any(|a| a.path().is_ident("inline") && a.parse_args::<syn::Ident>().is_ok_and(|arg| arg == "always")),
        "an always-inline function cannot cross a call boundary"
    );
    ensure!(
        matches!(func.vis, Visibility::Public(_))
            && s.abi.is_none()
            && s.unsafety.is_none()
            && s.asyncness.is_none()
            && s.constness.is_none()
            && s.variadic.is_none()
            && s.generics.params.is_empty()
            && s.generics.where_clause.is_none(),
        "expected a safe public non-generic Rust function"
    );
    let name = s.ident.to_string();
    let input = s.inputs.iter().map(Parameter::read).collect::<Result<Vec<_>>>()?;
    let result = match &s.output {
        ReturnType::Default => String::new(),
        ReturnType::Type(_, ty) if matches!(ty.as_ref(),Type::Tuple(t) if t.elems.is_empty()) => String::new(),
        ReturnType::Type(_, ty) => format!(" -> {}", super::super::data(ty)?),
    };
    let join = |f: fn(&Parameter, usize) -> String| {
        input.iter().enumerate().map(|(i, p)| f(p, i)).collect::<Vec<_>>().join(", ")
    };
    let names = join(|_, i| format!("a{i}"));
    let typed = join(Parameter::argument);
    let types = join(|p, _| p.ty());
    let wire = join(Parameter::wire);
    let send = join(Parameter::send);
    let receive = join(Parameter::receive);
    let abi = format!("({wire}){result}");
    let stamp = reports::digest_bytes(format!("v1\0{label}\0{id}::{name}\0{abi}").as_bytes());
    let symbol = format!("rt_{id}_{name}_{}", &stamp[..32]);
    let entry = format!(
        r#"
#[unsafe(no_mangle)]
pub extern "C" fn {symbol}({typed}){result} {{
    ::{id}::{name}({names})
}}
"#
    );
    let caller = format!(
        r#"
    /// # Safety
    /// Link the matching reviewed implementation. The call must return
    /// normally and retain no references to the supplied data.
    #[inline]
    pub unsafe fn {name}({typed}){result} {{
        unsafe extern "C" {{
            fn {symbol}{abi};
        }}
        // SAFETY: these are the original borrows with their exact lengths.
        unsafe {{ {symbol}({send}) }}
    }}
"#
    );
    let control = format!(
        r#"
const _: fn({types}){result} = ::{id}::{name};
/// # Safety
/// Pointer/length pairs must denote live, aligned, non-null slices of
/// initialized elements. Mutable inputs must be exclusively borrowed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn {symbol}{abi} {{
    // SAFETY: only the matching caller may supply these borrows.
    ::{id}::{name}({receive})
}}
"#
    );
    Ok(Binding {
        entry,
        caller,
        control,
        report: json!({"symbol":symbol,"rust":format!("fn({types}){result}"),"wire":abi,
            "inline_hint":func.attrs.iter().any(|a|a.path().is_ident("inline"))}),
    })
}
