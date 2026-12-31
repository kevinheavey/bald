//! Generate a reviewable Rust import surface, never a trust grant.
//! The Bazel shim checks the declarations against the compiled Rust API.
mod adapter;
pub mod exports;
pub(crate) mod native;
mod pairs;
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use syn::{FnArg, Item, Pat, ReturnType, Type, Visibility};
type Names = BTreeSet<String>;

pub fn packed(name: &str, source: &str, module: &str) -> Result<Value> {
    pairs::generate(name, source, module)
}

pub fn attach(file: &std::path::Path, source: &str, result: &mut Value) -> Result<()> {
    let shim = result["pairs"]["shim"].as_str().unwrap_or(source).to_owned();
    native::attach(file, &shim, result)
}
fn scalar(t: &Type) -> Result<String> {
    let Type::Path(p) = t else { bail!("expected a plain type") };
    ensure!(p.qself.is_none(), "qualified type");
    Ok(p.path.get_ident().context("expected a plain type")?.to_string())
}
fn data(t: &Type) -> Result<String> {
    let name = scalar(t)?;
    ensure!(
        matches!(
            name.as_str(),
            "usize" | "u8" | "u16" | "u32" | "u64" | "isize" | "i8" | "i16" | "i32" | "i64" | "bool"
        ),
        "unsupported scalar {name}"
    );
    Ok(name)
}
fn ty(t: &Type, handles: &Names) -> Result<String> {
    if let Type::BareFn(f) = t {
        return native::callback(f, false);
    }
    if let Type::Reference(r) = t {
        ensure!(r.lifetime.is_none(), "expected an elided borrow");
        let inner = match &*r.elem {
            Type::Slice(slice) => format!("[{}]", data(&slice.elem)?),
            t => {
                let id = scalar(t)?;
                ensure!(handles.contains(&id), "expected a handle or slice");
                id
            }
        };
        return Ok(format!("&{}{inner}", if r.mutability.is_some() { "mut " } else { "" }));
    }
    if let Ok(id) = scalar(t)
        && handles.contains(&id)
    {
        return Ok(id);
    }
    data(t)
}
fn plain(attrs: &[syn::Attribute]) -> Result<()> {
    ensure!(
        attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("inline")),
        "conditional or unsupported attributes in bridge"
    );
    Ok(())
}
pub fn imports(name: &str, source: &str) -> Result<Value> {
    syn::parse_str::<syn::Ident>(name)?;
    let file = syn::parse_file(source)?;
    plain(&file.attrs)?;
    let mut handles = Names::new();
    let mut drops = Names::new();
    for item in &file.items {
        match item {
            Item::Struct(s) if matches!(s.vis, Visibility::Public(_)) => {
                plain(&s.attrs)?;
                ensure!(
                    s.generics.params.is_empty()
                        && s.generics.where_clause.is_none()
                        && s.fields.iter().all(|f| matches!(f.vis, Visibility::Inherited))
                        && handles.insert(s.ident.to_string()),
                    "expected an opaque non-generic handle"
                );
            }
            Item::Impl(i) => {
                if let Some((None, path, _)) = &i.trait_
                    && path.is_ident("Drop")
                {
                    plain(&i.attrs)?;
                    ensure!(
                        i.generics.params.is_empty()
                            && i.generics.where_clause.is_none()
                            && drops.insert(scalar(&i.self_ty)?),
                        "ambiguous destructor"
                    );
                }
                ensure!(
                    !i.items.iter().any(|m| matches!(m,syn::ImplItem::Fn(f) if matches!(f.vis,Visibility::Public(_)))),
                    "use free functions for bridge exports"
                );
            }
            Item::Fn(_) | Item::ForeignMod(_) => (),
            Item::Use(u) if matches!(u.vis, Visibility::Inherited) => (),
            Item::Struct(s) if matches!(s.vis, Visibility::Inherited) => (),
            _ => bail!("unsupported item in bridge"),
        }
    }
    ensure!(handles.is_subset(&drops), "opaque handle needs an explicit Drop implementation");
    let mut symbols = Names::new();
    let mut out = format!("#[rust_path = {name:?}]\nextern \"Rust\" {{\n");
    for h in &handles {
        out.push_str(&format!("    type {h}: Drop;\n"));
        symbols.insert(format!("{h}::impl-Drop::drop"));
    }
    let mut functions = 0;
    for item in &file.items {
        let Item::Fn(f) = item else { continue };
        if !matches!(f.vis, Visibility::Public(_)) {
            continue;
        }
        plain(&f.attrs)?;
        let s = &f.sig;
        ensure!(
            s.asyncness.is_none()
                && s.constness.is_none()
                && s.abi.is_none()
                && s.unsafety.is_none()
                && s.variadic.is_none()
                && s.generics.params.is_empty()
                && s.generics.where_clause.is_none()
                && symbols.insert(s.ident.to_string()),
            "expected unique safe non-generic free functions"
        );
        let mut args = vec![];
        let mut borrows = vec![];
        for arg in &s.inputs {
            let FnArg::Typed(a) = arg else { bail!("unexpected receiver") };
            let Pat::Ident(id) = &*a.pat else { bail!("expected a parameter name") };
            ensure!(
                a.attrs.is_empty() && id.attrs.is_empty() && id.by_ref.is_none() && id.subpat.is_none(),
                "unsupported parameter"
            );
            if let Type::Reference(r) = &*a.ty {
                borrows.push(r.mutability.is_some())
            }
            args.push(format!("{}: {}", id.ident, ty(&a.ty, &handles)?));
        }
        let result = match &s.output {
            ReturnType::Default => String::new(),
            ReturnType::Type(_, t) => {
                if let Type::Reference(r) = &**t {
                    ensure!(
                        borrows.len() == 1 && r.mutability.is_none() && matches!(&*r.elem, Type::Slice(_)),
                        "ambiguous or invalid output lifetime"
                    );
                }
                format!(" -> {}", ty(t, &handles)?)
            }
        };
        out.push_str(&format!("    fn {}({}){result};\n", s.ident, args.join(", ")));
        functions += 1;
    }
    ensure!(functions > 0, "no public functions");
    out.push_str("}\n");
    Ok(json!({"declarations":out,"requires_review":symbols,"sha256":crate::reports::digest_bytes(source.as_bytes())}))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn preserve_exclusivity_and_reject_unsupported_signatures() -> Result<()> {
        let handle = "pub struct Owner(usize);impl Drop for Owner {fn drop(&mut self){}}";
        let a = imports("demo", &format!("{handle} pub fn view(o:&mut Owner)->&[u8]{{todo!()}}"))?;
        assert!(a["declarations"].as_str().unwrap().contains("fn view(o: &mut Owner) -> &[u8];"));
        for bad in [
            "pub fn bad(a:&[(usize,usize)]){}",
            "pub fn bad(a:&mut Owner)->&mut [u8]{todo!()}",
            "pub fn bad(a:&Owner)->&Owner{todo!()}",
            "pub unsafe fn open(){}",
            "pub fn read(x:*const u8){}",
            "pub fn read<T>(t:T){}",
            "pub fn view(a:&Owner,b:&Owner)->&[u8]{todo!()}",
            "pub fn view(a:&Owner)->&mut [u8]{todo!()}",
            "#[cfg(unix)] pub fn read(){}",
            "pub fn read(a:&'static Owner){}",
            "pub struct Leaked(usize);pub fn open(){}",
        ] {
            assert!(imports("demo", &format!("{handle}{bad}")).is_err(), "{bad}");
        }
        Ok(())
    }
}
