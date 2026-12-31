//! Match an expanded, typed leaf function from the provider with a
//! consumer's actual definition. Its body is recompiled as Rust before
//! either projection may be used. Const functions also require matching CTFE MIR.
use super::{identifier, integer};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::collections::BTreeMap;

#[derive(Debug, Default)]
pub(crate) struct Bodies(BTreeMap<String, Option<String>>);

pub(super) fn primitive(t: &str) -> bool {
    integer(t) || t == "bool"
}

// No interpolation of paths, blocks, macros or other items into a
// provider. Only expressions over the named primitive parameters.
pub(super) fn closed(e: &syn::Expr, parameters: usize, extra: &dyn Fn(&syn::Expr) -> bool) -> bool {
    use syn::{BinOp as B, Expr};
    match e {
        Expr::Paren(p) => p.attrs.is_empty() && closed(&p.expr, parameters, extra),
        Expr::Path(p) => {
            p.attrs.is_empty()
                && p.qself.is_none()
                && p.path.get_ident().is_some_and(|id| {
                    let spelling = id.to_string();
                    spelling
                        .strip_prefix('v')
                        .and_then(|digits| digits.parse::<usize>().ok())
                        .is_some_and(|i| i < parameters && spelling == format!("v{i}"))
                })
        }
        Expr::Lit(l) => {
            l.attrs.is_empty()
                && match &l.lit {
                    syn::Lit::Int(n) => integer(n.suffix()) && n.base10_parse::<u64>().is_ok(),
                    syn::Lit::Bool(_) => true,
                    _ => false,
                }
        }
        Expr::Unary(u) => {
            u.attrs.is_empty()
                && matches!(u.op, syn::UnOp::Not(_) | syn::UnOp::Neg(_))
                && closed(&u.expr, parameters, extra)
        }
        Expr::Cast(c) => {
            c.attrs.is_empty()
                && matches!(c.ty.as_ref(),syn::Type::Path(p) if p.qself.is_none() && p.path.get_ident().is_some_and(|i|integer(&i.to_string())))
                && closed(&c.expr, parameters, extra)
        }
        Expr::Binary(b) => {
            b.attrs.is_empty()
                && matches!(
                    b.op,
                    B::Add(_)
                        | B::Sub(_)
                        | B::Mul(_)
                        | B::Div(_)
                        | B::Rem(_)
                        | B::And(_)
                        | B::Or(_)
                        | B::BitXor(_)
                        | B::BitAnd(_)
                        | B::BitOr(_)
                        | B::Shl(_)
                        | B::Shr(_)
                        | B::Eq(_)
                        | B::Lt(_)
                        | B::Le(_)
                        | B::Ne(_)
                        | B::Ge(_)
                        | B::Gt(_)
                )
                && closed(&b.left, parameters, extra)
                && closed(&b.right, parameters, extra)
        }
        _ => extra(e),
    }
}

pub(super) fn render(
    name: &str,
    args: &[&str],
    out: &str,
    inline: &str,
    abi: &str,
    qualifier: &str,
    body: &str,
) -> Result<String> {
    identifier(name)?;
    let args = args.iter().enumerate().map(|(i, t)| format!("v{i}: {t}")).collect::<Vec<_>>().join(", ");
    let attr = match inline {
        "inline" => "#[inline]\n",
        "plain" => "",
        _ => bail!("invalid inlining attribute"),
    };
    let convention = match abi {
        "Rust" => "",
        "C" => "extern \"C\" ",
        _ => bail!("invalid inline function ABI"),
    };
    let item = format!("{attr}pub {qualifier}{convention}fn {name}({args}) -> {out} {body}");
    syn::parse_str::<syn::ItemFn>(&item)?;
    Ok(item)
}

pub(super) fn fingerprint(s: &str) -> Result<()> {
    ensure!(s.parse::<u128>()?.to_string() == s, "invalid function fingerprint");
    Ok(())
}

impl Bodies {
    pub(super) fn term(&self, signature: &str) -> Result<&str> {
        self.0.get(signature).and_then(|t| t.as_deref()).context("no unambiguous typed provider expression")
    }
    pub(crate) fn parse(id: &str, evidence: &str) -> Result<Option<Self>> {
        if evidence == format!("no-foreign-functions\t{id}\n") {
            return Ok(None);
        }
        let expressions =
            evidence.strip_suffix(&format!("supplier\t{id}\n")).context("missing binding supplier identity")?;
        let mut items = BTreeMap::new();
        for row in expressions.lines() {
            let (kind, rest) =
                row.split_once('\t').with_context(|| format!("cannot isolate foreign declarations: {row}"))?;
            let count = match kind {
                "expression" => 6,
                "direct-body" => 7,
                "array-body" => 8,
                _ => bail!("cannot isolate foreign declarations: {row}"),
            };
            let (signature, term) = rest.rsplit_once('\t').context("invalid supplier evidence")?;
            ensure!(signature.split('\t').count() == count, "invalid inline function signature");
            items.entry(signature.to_owned()).and_modify(|body| *body = None).or_insert(Some(term.to_owned()));
        }
        Ok(Some(Self(items)))
    }

    // The compiler checked the original expanded body and the resolved
    // runtime MIR separately. Reconstruct just the direct call. The
    // foreign declaration must also be present in this very inventory.
    pub(super) fn direct(&self, row: &str, inventory: &str) -> Result<(String, Value)> {
        let all = row.strip_prefix("direct-call\t").context("missing direct wrapper")?;
        let (signature, target) = all.rsplit_once('\t').context("missing direct target")?;
        let fields = signature.split('\t').collect::<Vec<_>>();
        let [_, name, attr, abi, inputs, out, path] = fields.as_slice() else { bail!("malformed direct wrapper") };
        identifier(name)?;
        identifier(target)?;
        ensure!(name != &target && self.term(signature)? == target, "different direct C target");
        let args = if inputs.is_empty() { vec![] } else { inputs.split(',').collect::<Vec<_>>() };
        ensure!(args.iter().all(|v| integer(v)) && integer(out), "non-integer direct C wrapper");
        let declaration = format!("function\t{path}\t{target}\t{inputs}\t{out}");
        ensure!(inventory.lines().any(|line| line == declaration), "direct wrapper lacks its exact C import");
        let operands = (0..args.len()).map(|i| format!("v{i}")).collect::<Vec<_>>().join(", ");
        let code = format!("{{ unsafe {{ crate::{target}({operands}) }} }}");
        let item = render(name, &args, out, attr, abi, "", &code)?;
        Ok((
            item,
            json!({
                "abi":abi,"forwarded_symbol":target,"source_module":path,
                "inputs":args,"output":out,
                "verification":"one direct C call, each integer argument unchanged and in order, direct return",
            }),
        ))
    }

    pub(super) fn definition(&self, row: &str) -> Result<(String, Value)> {
        let all = row.strip_prefix("inline\t").context("missing inline function")?;
        let (prefix, ctfe) = all.rsplit_once('\t').context("missing CTFE body")?;
        let (signature, mir) = prefix.rsplit_once('\t').context("missing runtime body")?;
        fingerprint(ctfe)?;
        fingerprint(mir)?;
        let parts = signature.split('\t').collect::<Vec<_>>();
        let [_, name, inline, abi, inputs, out] = parts.as_slice() else { bail!("malformed inline definition") };
        let term = self.term(signature)?;
        let args = if inputs.is_empty() { vec![] } else { inputs.split(',').collect::<Vec<_>>() };
        ensure!(args.iter().all(|t| primitive(t)) && primitive(out), "inline function requires primitive types");
        ensure!(closed(&syn::parse_str(term)?, args.len(), &|_| false), "open provider expression");
        let item = render(name, &args, out, inline, abi, "const ", &format!("{{ {term} }}"))?;
        Ok((item, json!({"runtime_mir":mir,"ctfe_mir":ctfe,"abi":abi})))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn supplier_evidence_must_describe_a_closed_expression() -> Result<()> {
        let head = "data\tpick\tinline\tC\tu32,u8\tu32";
        let define = |term: &str| format!("expression\t{head}\t{term}\n");
        let record = format!("inline\t{head}\t12\t24");
        let good = define("(v0 | (v1 as u32))");
        let supply = |s: &str| Bodies::parse("api", &format!("{s}supplier\tapi\n")).map(|p| p.unwrap());
        let bodies = supply(&good)?;
        assert!(bodies.definition(&record)?.0.contains("pub const extern \"C\" fn pick"));
        for term in [
            "v2",
            "v01",
            "data::v0",
            "v0.method()",
            "other(v0)",
            "v0+=2u32",
            "take!()",
            "&v0",
            "v0 as *const u32",
            "(v1 as X)",
            "{return v0;}",
            "v0; break",
            "unsafe {get()}",
            "2",
            "true || call()",
        ] {
            assert!(supply(&define(term))?.definition(&record).is_err(), "{term}");
        }
        assert!(supply(&format!("{good}{good}"))?.definition(&record).is_err());
        for bad in [
            record.replace("data", "other"),
            record.replace("\tC\t", "\tRust\t"),
            record.replace("u32,u8", "i32,u8"),
            record.replace("\t12", "\t?"),
            record.replace("\t24", ""),
        ] {
            assert!(bodies.definition(&bad).is_err(), "{bad}");
        }
        Ok(())
    }
}
