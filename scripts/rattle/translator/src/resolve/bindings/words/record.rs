//! A sibling dependency's type cannot be named by the C supplier.
//! Require the original, named record at the borrow. Check its target
//! layout at that call, where the caller can still see the type.
use anyhow::{Context, Result, bail, ensure};
use serde::Serialize;
use std::{alloc::Layout, collections::BTreeSet};

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub(super) struct Record {
    pub path: String,
    mutable: bool,
    size: usize,
    align: usize,
    fields: Vec<Field>,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
struct Field {
    name: String,
    ty: String,
    offset: usize,
}

fn number(raw: &str) -> Result<usize> {
    let value = raw.parse::<usize>()?;
    ensure!(raw == value.to_string(), "noncanonical integer in C layout");
    Ok(value)
}
fn ident(value: &str) -> Result<()> {
    syn::parse_str::<syn::Ident>(value)?;
    ensure!(value.is_ascii() && !value.starts_with("r#"), "unsupported C field identifier");
    Ok(())
}
impl Record {
    pub fn parse(origin: &str, target: &str) -> Result<Self> {
        let mutable = match target {
            "*mut ::core::ffi::c_void" => true,
            "*const ::core::ffi::c_void" => false,
            _ => bail!("expected a void pointer to a C record"),
        };
        let fields = origin.split('|').collect::<Vec<_>>();
        let [path, size, align, fields] = fields.as_slice() else { bail!("invalid borrowed C layout") };
        ensure!(path.contains("::"), "missing C record dependency");
        for part in path.split("::") {
            ident(part)?;
        }
        let size = number(size)?;
        let align = number(align)?;
        let mut seen = BTreeSet::new();
        let mut layout = Layout::new::<()>();
        let fields = fields
            .split(',')
            .map(|row| {
                let parts = row.split(':').collect::<Vec<_>>();
                let [name, ty, offset] = parts.as_slice() else { bail!("invalid C field layout") };
                ident(name)?;
                ensure!(seen.insert(*name), "repeated field in C layout");
                let bytes = match *ty {
                    "u8" | "i8" => 1,
                    "u16" | "i16" => 2,
                    "u32" | "i32" => 4,
                    "u64" | "i64" | "usize" | "isize" => 8,
                    _ => bail!("expected integer field in C record"),
                };
                let (next, pos) = layout.extend(Layout::from_size_align(bytes, bytes)?)?;
                ensure!(pos == layout.size() && pos == number(offset)?, "padding or displaced C field");
                layout = next;
                Ok(Field { name: name.to_string(), ty: ty.to_string(), offset: pos })
            })
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            !fields.is_empty()
                && layout.size() == size
                && layout.pad_to_align().size() == size
                && layout.align() == align,
            "inconsistent borrowed C layout"
        );
        Ok(Self { path: path.to_string(), mutable, size, align, fields })
    }
    pub fn check(&self, arg: &syn::Expr) -> Result<()> {
        let syn::Expr::Reference(b) = arg else { bail!("expected a direct record borrow") };
        ensure!(
            b.attrs.is_empty() && b.mutability.is_some() == self.mutable,
            "changed record borrow mutability or attributes"
        );
        let syn::Expr::Path(p) = &*b.expr else { bail!("expected a borrowed record binding") };
        p.path.get_ident().context("expected a direct local record")?;
        ensure!(p.attrs.is_empty() && p.qself.is_none(), "unexpected attributes on C record binding");
        Ok(())
    }
    pub fn pointer(&self) -> String {
        let prefix = if self.mutable { "*mut" } else { "*const" };
        format!("{prefix} ::{}", self.path)
    }
    pub fn checks(&self) -> String {
        let path = &self.path;
        let mut body = String::new();
        for (op, n) in [("size_of", self.size), ("align_of", self.align)] {
            body.push_str(&format!("const _: () = ::core::assert!(::core::mem::{op}::<::{path}>() == {n}); "));
        }
        for field in &self.fields {
            let Field { name, offset, .. } = field;
            body.push_str(&format!(
                "const _: () = ::core::assert!(::core::mem::offset_of!(::{path}, {name}) == {offset}); "
            ));
        }
        body
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn reject_inconsistent_record_layout_and_mutability() -> Result<()> {
        let target = "*const ::core::ffi::c_void";
        let sample = "example::Pair|8|4|left:i32:0,right:u32:4";
        let verified = Record::parse(sample, target)?;
        verified.check(&syn::parse_str("&data")?)?;
        for other in ["&mut data", "&*data", "&data.field", "&compute()", "data"] {
            assert!(verified.check(&syn::parse_str(other)?).is_err(), "{other}");
        }
        for case in [
            sample.replace("8|4", "7|4"),
            sample.replace("8|4", "8|1"),
            sample.replace(":4", ":3"),
            sample.replace("left:i32", "left:i16"),
            sample.replace("right:u32", "right:u16"),
            sample.replace("right", "left"),
            sample.replace("u32", "bool"),
            sample.replace("::", "<u8>::"),
        ] {
            assert!(Record::parse(&case, target).is_err(), "{case}");
        }
        assert!(Record::parse(sample, "*const u8").is_err());
        Ok(())
    }
}
