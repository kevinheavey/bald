//! Name the fieldless variant directly in a promoted borrow. The Rust
//! caller must still use exactly the same promotion and storage.
use crate::{graph::Package, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{ext::IdentExt, spanned::Spanned};

#[cfg(test)]
mod tests;

#[derive(Debug, PartialEq, Eq)]
struct Site {
    end: usize,
    owner: String,
    variant: String,
}
type Sites = BTreeMap<(PathBuf, usize), Site>;
type Keys = BTreeMap<(String, String, String), usize>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|row| row.starts_with("promoted_variant\tnamed\t"))
}

fn sites(src: &Path, rows: &str, phase: &str) -> Result<Sites> {
    let mut result = Sites::new();
    for line in rows.lines().filter(|row| row.starts_with("promoted_variant\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        let ["promoted_variant", state, lo, hi, owner, variant] = fields[..] else {
            bail!("invalid promotion inventory")
        };
        if state != phase {
            continue;
        }
        let (file, start) = at(src, lo)?;
        let (other, end) = at(src, hi)?;
        ensure!(file == other && start < end && !owner.is_empty() && !variant.is_empty(), "invalid variant span");
        ensure!(
            result.insert((file, start), Site { end, owner: owner.into(), variant: variant.into() }).is_none(),
            "duplicate promoted variant"
        );
    }
    Ok(result)
}

// Keep the path and every following source position intact.
fn edit(block: &str) -> Result<(String, String)> {
    let body = syn::parse_str::<syn::Block>(block)?;
    let [syn::Stmt::Item(syn::Item::Const(c)), syn::Stmt::Expr(syn::Expr::Reference(r), None)] = body.stmts.as_slice()
    else {
        bail!("expected a local constant and its borrow")
    };
    let (syn::Expr::Path(value), syn::Expr::Path(reference)) = (&*c.expr, &*r.expr) else {
        bail!("expected direct paths")
    };
    ensure!(
        c.attrs.is_empty()
            && matches!(c.vis, syn::Visibility::Inherited)
            && c.generics.params.is_empty()
            && c.generics.where_clause.is_none()
            && r.attrs.is_empty()
            && r.mutability.is_none()
            && reference.attrs.is_empty()
            && reference.qself.is_none()
            && reference.path.is_ident(&c.ident)
            && value.attrs.is_empty()
            && value.qself.is_none(),
        "indirect promoted constant"
    );
    let eq = c.eq_token.span().byte_range().start;
    let mut result = block.as_bytes().to_owned();
    for item in [c.span().byte_range().start..eq, c.semi_token.span().byte_range().start..r.span().byte_range().end] {
        for byte in &mut result[item] {
            if !byte.is_ascii_whitespace() {
                *byte = b' ';
            }
        }
    }
    ensure!(result[eq] == b'=', "unexpected constant initializer");
    result[eq] = b'&';
    Ok((String::from_utf8(result)?, c.ident.unraw().to_string()))
}

fn leaf(path: &str) -> &str {
    path.rsplit("::").next().unwrap()
}

// The outer body must still read promoted[0]. Inside that promotion
// replace one constant read by its unit variant and account for the
// entire removed constant definition. No other line may change.
fn verify(mut old: &str, mut new: &str, mut keys: Keys) -> Result<usize> {
    let mut labels = crate::mir_labels::Labels::default();
    let mut index = 0;
    loop {
        let (mut prefix, mut current) = (0, 0);
        for (left, right) in old.split_inclusive('\n').zip(new.split_inclusive('\n')) {
            let allocation = labels.row(index, left.trim_end_matches('\n'), right.trim_end_matches('\n'))?;
            if !allocation && left != right {
                break;
            }
            ensure!(left.ends_with('\n') == right.ends_with('\n'), "changed line ending");
            prefix += left.len();
            current += right.len();
            index += 1;
        }
        if prefix == old.len() && current == new.len() {
            break;
        }
        let start = old[..prefix].rfind("\nconst ").map_or(0, |i| i + 1);
        let new_start = new[..current].rfind("\nconst ").map_or(0, |i| i + 1);
        let header = old[start..].lines().next().context("missing promoted value")?;
        let (owner, t) = header
            .strip_prefix("const ")
            .and_then(|s| s.strip_suffix(" = {"))
            .and_then(|s| s.split_once("::promoted[0]: &"))
            .context("different operation outside a promoted value")?;
        let rhs = |s: &str| {
            s.lines()
                .next()
                .and_then(|l| l.strip_prefix("        _1 = "))
                .and_then(|l| l.strip_suffix(';'))
                .map(str::to_owned)
        };
        let named = rhs(&old[prefix..]).context("expected local constant read")?;
        let direct = rhs(&new[current..]).context("expected unit variant")?;
        let constant = named.strip_prefix("const ").context("expected named constant")?;
        let key = (leaf(owner).to_owned(), leaf(constant).to_owned(), leaf(&direct).to_owned());
        let count = keys.get_mut(&key).context("unrecorded promotion")?;
        *count = count.checked_sub(1).context("duplicate promotion")?;
        let promotion = |value: &str| {
            format!(
                "{header}\n    let mut _0: &{t};\n    let mut _1: {t};\n\n    bb0: {{\n        _1 = {value};\n        _0 = &_1;\n        return;\n    }}\n}}\n\n"
            )
        };
        let definition = format!(
            "const {owner}::{}: {t} = {{\n    let mut _0: {t};\n\n    bb0: {{\n        _0 = {direct};\n        return;\n    }}\n}}\n\n",
            leaf(constant)
        );
        old = old[start..]
            .strip_prefix(&promotion(&named))
            .and_then(|s| s.strip_prefix(&definition))
            .context("unexpected constant body or promotion")?;
        new = new[new_start..].strip_prefix(&promotion(&direct)).context("changed promoted borrow")?;
    }
    ensure!(keys.values().all(|n| *n == 0), "missing promoted variant");
    labels.finish()
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let planned = sites(src, rows, "named")?;
    ensure!(
        !planned.is_empty() && planned == sites(src, &r.discover_mode(id, p, src, !p.test)?, "named")?,
        "different promotions in tests"
    );
    let old = [r.staged_mir(id, p, src, false)?, r.staged_mir(id, p, src, true)?];
    let mut keys = Keys::new();
    let mut changes = vec![];
    for file in planned.keys().map(|(file, _)| file).collect::<BTreeSet<_>>() {
        let mut text = fs::read_to_string(file)?;
        let mut cursor = 0;
        for ((_, start), site) in planned.range((file.clone(), 0)..=(file.clone(), usize::MAX)) {
            ensure!(*start >= cursor, "overlapping promotion edits");
            let (replacement, name) = edit(text.get(*start..site.end).context("invalid borrow span")?)?;
            text.replace_range(*start..site.end, &replacement);
            cursor = site.end;
            *keys.entry((leaf(&site.owner).into(), name.clone(), leaf(&site.variant).into())).or_default() += 1;
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":start,"constant":name,"owner":site.owner,"variant":site.variant}));
        }
        syn::parse_file(&text)?;
        fs::write(file, text)?;
    }
    let mut labels = vec![];
    for (test, before) in [false, true].into_iter().zip(old) {
        r.check_lints(id, p, src, test)?;
        let rows = r.discover_mode(id, p, src, test)?;
        let current = sites(src, &rows, "direct")?;
        ensure!(
            !candidate(&rows) && planned.iter().all(|(key, s)| current.get(key) == Some(s)),
            "different enum target in a direct borrow"
        );
        labels.push(verify(&before, &r.staged_mir(id, p, src, test)?, keys.clone())?);
    }
    Ok(json!({"classification":"experimental","rule":"promoted enum borrow",
        "limit":"A direct shared borrow of a fieldless variant. The Rust promotion must match in both configurations.",
        "sites":changes,"renumbered_allocations":labels,
        "verification":"Resolved the same unit variant and compared the complete Rust MIR including the promotion, in the library and tests."}))
}
