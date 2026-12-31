//! Checked straight-line access to a single integer array in a C record.
//! Only local scalars, that array, and two resolved core operations are in
//! scope. The recompiled function and its consumer are checked separately.
use super::{
    identifier,
    inline::{self, Bodies},
};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use syn::{Expr, Pat, Stmt};

type Fields<'a> = BTreeMap<&'a str, String>;

pub(super) fn fields<'a>(defs: &BTreeMap<&'a str, (String, Value)>) -> Fields<'a> {
    defs.iter()
        .filter_map(|(&key, (_, record))| {
            let [field] = record["fields"].as_array()?.as_slice() else { return None };
            // records::inventory has already validated every element and
            // offset. A sole array field cannot have length zero.
            if !field["type"].as_str()?.starts_with('[') {
                return None;
            }
            Some((key, field["field"].as_str()?.to_owned()))
        })
        .collect()
}

struct Scope<'a> {
    target: String,
    raw: bool,
    field: &'a str,
    locals: usize,
}

impl Scope<'_> {
    fn array(&self, e: &Expr) -> bool {
        let Expr::Field(f) = e else { return false };
        if !f.attrs.is_empty() || !matches!(&f.member,syn::Member::Named(name) if name==self.field) {
            return false;
        }
        let base = if self.raw {
            let Expr::Paren(p) = f.base.as_ref() else { return false };
            let Expr::Unary(u) = p.expr.as_ref() else { return false };
            if !p.attrs.is_empty() || !u.attrs.is_empty() || !matches!(u.op, syn::UnOp::Deref(_)) {
                return false;
            }
            u.expr.as_ref()
        } else {
            f.base.as_ref()
        };
        matches!(base,Expr::Path(p) if p.attrs.is_empty() && p.qself.is_none() && p.path.is_ident(self.target.as_str()))
    }

    fn word(&self, e: &Expr) -> bool {
        matches!(e,Expr::Index(i) if i.attrs.is_empty() && self.array(&i.expr) && self.value(&i.index))
    }

    fn size(&self, e: &Expr) -> bool {
        let Expr::Call(c) = e else { return false };
        let Expr::Path(p) = c.func.as_ref() else { return false };
        let Some(Expr::Reference(r)) = c.args.first() else { return false };
        c.attrs.is_empty()
            && p.attrs.is_empty()
            && p.qself.is_none()
            && p.path.leading_colon.is_some()
            && p.path.segments.iter().all(|s| s.arguments.is_none())
            && p.path.segments.iter().map(|s| s.ident.to_string()).eq(["core", "mem", "size_of_val"])
            && c.args.len() == 1
            && r.attrs.is_empty()
            && r.mutability.is_none()
            && self.word(&r.expr)
    }

    fn value(&self, e: &Expr) -> bool {
        inline::closed(e, self.locals, &|x| self.word(x) || self.size(x))
    }

    fn statement(&self, e: &Expr) -> bool {
        use syn::BinOp as B;
        match e {
            Expr::Return(r) => r.attrs.is_empty() && r.expr.as_ref().is_none_or(|v| self.value(v)),
            Expr::Binary(b) => {
                b.attrs.is_empty()
                    && matches!(
                        b.op,
                        B::AddAssign(_)
                            | B::SubAssign(_)
                            | B::MulAssign(_)
                            | B::DivAssign(_)
                            | B::RemAssign(_)
                            | B::BitAndAssign(_)
                            | B::BitXorAssign(_)
                            | B::BitOrAssign(_)
                            | B::ShlAssign(_)
                            | B::ShrAssign(_)
                    )
                    && self.word(&b.left)
                    && self.value(&b.right)
            }
            Expr::MethodCall(c) => {
                c.attrs.is_empty()
                    && c.method == "fill"
                    && c.turbofish.is_none()
                    && self.array(&c.receiver)
                    && c.args.len() == 1
                    && self.value(&c.args[0])
            }
            _ => false,
        }
    }

    fn bind(&mut self, p: &Pat) -> bool {
        let Pat::Ident(i) = p else { return false };
        let name = format!("v{}", self.locals);
        self.locals += 1;
        i.attrs.is_empty() && i.by_ref.is_none() && i.mutability.is_none() && i.subpat.is_none() && i.ident == name
    }

    fn local(&mut self, l: &syn::Local) -> bool {
        let Some(init) = &l.init else { return false };
        if init.diverge.is_some() || !l.attrs.is_empty() {
            return false;
        }
        if let Pat::Tuple(p) = &l.pat {
            let Expr::Tuple(v) = init.expr.as_ref() else { return false };
            return p.attrs.is_empty()
                && v.attrs.is_empty()
                && p.elems.len() >= 2
                && p.elems.len() == v.elems.len()
                && v.elems.iter().all(|e| self.value(e))
                && p.elems.iter().all(|pat| self.bind(pat));
        }
        self.value(&init.expr) && self.bind(&l.pat)
    }

    fn closed(&mut self, block: &syn::Block) -> bool {
        block.stmts.iter().all(|s| match s {
            Stmt::Local(l) => self.local(l),
            Stmt::Expr(e, Some(_)) => self.statement(e),
            Stmt::Expr(e, None) => self.value(e),
            _ => false,
        })
    }
}

pub(super) fn definition(bodies: &Bodies, row: &str, arrays: &Fields<'_>) -> Result<(String, Value)> {
    let (prefix, mir) =
        row.strip_prefix("array\t").and_then(|s| s.rsplit_once('\t')).context("missing array function")?;
    inline::fingerprint(mir)?;
    let (signature, checks) = prefix.rsplit_once('\t').context("missing pointer check mode")?;
    let checks = checks.parse::<bool>()?;
    let parts = signature.split('\t').collect::<Vec<_>>();
    let [_, name, attr, abi, inputs, out, safety, field] = parts.as_slice() else {
        bail!("invalid array function header")
    };
    identifier(field)?;
    let qualifier = match *safety {
        "safe" => "",
        "unsafe" => "unsafe ",
        _ => bail!("invalid safety"),
    };
    ensure!(*out == "()" || inline::primitive(out), "invalid array function output");
    let args = inputs.split(',').collect::<Vec<_>>();
    let mut target = None;
    for (i, &t) in args.iter().enumerate() {
        if inline::primitive(t) {
            continue;
        }
        let record = ["*const crate::", "*mut crate::", "&mut crate::", "&crate::"]
            .iter()
            .find_map(|prefix| t.strip_prefix(prefix))
            .context("unknown array argument")?;
        identifier(record)?;
        ensure!(
            target.is_none() && arrays.get(record).is_some_and(|f| f == field),
            "missing or ambiguous array record"
        );
        target = Some((i, record, t.starts_with('*')));
    }
    let (index, record, raw) = target.context("expected one record argument")?;
    let mut scope = Scope { target: format!("v{index}"), raw, field, locals: args.len() };
    let body = bodies.term(signature)?;
    ensure!(scope.closed(&syn::parse_str(body)?), "open array expression");
    let item = inline::render(name, &args, out, attr, abi, qualifier, body)?;
    Ok((
        item,
        json!({"runtime_mir":mir,"abi":abi,"unsafe":*safety=="unsafe","argument":index,
        "record":record,"field":field,"pointer_assertions":checks}),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bodies_cannot_capture_external_values_or_inject_items() -> Result<()> {
        let header = "mod1\tmark\tinline\tRust\t&mut crate::Bits,usize\t()\tsafe\twords";
        let arrays = BTreeMap::from([("Bits", "words".to_owned())]);
        let row = format!("array\t{header}\tfalse\t42");
        let make = |body: &str| {
            Bodies::parse("sys", &format!("array-body\t{header}\t{{ {body} }}\nsupplier\tsys\n")).map(Option::unwrap)
        };
        let valid = "let (v2,v3)=(v1/8usize,v1%8usize); v0.words[v2]|=1u8<<v3;";
        let b = make(valid)?;
        let (item, proof) = definition(&b, &row, &arrays)?;
        assert!(item.contains("pub fn mark(v0: &mut crate::Bits, v1: usize)"));
        assert_eq!(proof["record"], "Bits");
        assert!(definition(&b, &row, &BTreeMap::new()).is_err());
        assert!(definition(&b, &row, &BTreeMap::from([("Bits", "other".into())])).is_err());
        for body in [
            "fn foo(){}",
            "return outside();",
            "let v2=free;",
            "let v2=v2;",
            "let v0=0u8;",
            "let (v2,v3)=(v1,v2);",
            "let v2=unsafe {read()};",
            "let v2=include!{ \"word\" };",
            "let v2=::other::mem::size_of_val(&v0.words[v1]);",
            "let v2=::core::mem::size_of_val(&mut v0.words[v1]);",
            "v0.words[v1]|=8;",
            "v0.words[v1]|=v9;",
            "v0.words[v1]|=read!();",
            "v0.other[v1]|=1u8;",
            "(*v0).words[v1]|=1u8;",
            "v1.words[v1]|=1u8;",
            "v0.words.sort();",
            "v0.words.fill::<u8>(0u8);",
            "#[cfg(any())] v0.words.fill(0u8);",
            "v0.words.fill(v0.words[borrow()]);",
            "v0.words.fill(0u8); } fn other(){",
        ] {
            let b = make(body)?;
            assert!(definition(&b, &row, &arrays).is_err(), "{body}");
        }
        Ok(())
    }
}
