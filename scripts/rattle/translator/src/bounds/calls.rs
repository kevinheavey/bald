//! Name the exact trait arguments from the surrounding implementation
//! when one is an associated type absent from both method inputs.
use super::*;
use std::ops::Range;

#[cfg(test)]
mod tests;

type Position = (PathBuf, usize);
struct Call {
    end: usize,
    constraint: Range<usize>,
    declarations: [Position; 4],
    definitions: String,
}
type Calls = BTreeMap<Position, Call>;
type Expected = BTreeMap<Position, (usize, [String; 2])>;

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|s| s.starts_with("projected_call\tinferred\t"))
}

fn calls(src: &Path, rows: &str, phase: &str) -> Result<Calls> {
    let mut calls = Calls::new();
    for row in rows.lines().filter(|s| s.starts_with("projected_call\t")) {
        let parts = row.split('\t').collect::<Vec<_>>();
        let [_, mode, lo, hi, start, end, owner, method, parent, key, definitions] = parts[..] else {
            bail!("invalid projected call inventory")
        };
        ensure!(matches!(mode, "qualified" | "inferred"), "unknown projected call kind");
        if phase != mode {
            continue;
        }
        let (file, left) = at(src, lo)?;
        let (other, right) = at(src, hi)?;
        let (a, from) = at(src, start)?;
        let (b, until) = at(src, end)?;
        ensure!(
            file == other
                && file == a
                && file == b
                && from < until
                && until <= left
                && left < right
                && !definitions.is_empty(),
            "invalid projected call span or definition"
        );
        let call = Call {
            end: right,
            constraint: from..until,
            declarations: [at(src, owner)?, at(src, method)?, at(src, parent)?, at(src, key)?],
            definitions: definitions.to_owned(),
        };
        ensure!(calls.insert((file, left), call).is_none(), "duplicate projected call");
    }
    Ok(calls)
}

fn qualify(bound: &str, source: &str) -> Result<String> {
    ensure!(
        ![bound, source].iter().any(|s| s.contains(['!', '\n', '\r']) || s.contains("/*") || s.contains("//")),
        "unsupported projected call spelling"
    );
    let p = path(bound)?;
    let last = p.segments.last().context("empty trait name")?;
    let PathArguments::AngleBracketed(args) = &last.arguments else { bail!("expected concrete trait arguments") };
    ensure!(
        args.args.len() == 2 && args.args.iter().all(|g| matches!(g, syn::GenericArgument::Type(_))),
        "expected two trait type arguments"
    );
    let syn::Expr::MethodCall(call) = syn::parse_str(source)? else { bail!("expected delegated method call") };
    let syn::Expr::Path(receiver) = &*call.receiver else { bail!("expected a self receiver") };
    let Some(syn::Expr::Path(rhs)) = call.args.first() else { bail!("expected a named argument") };
    ensure!(
        call.attrs.is_empty()
            && call.turbofish.is_none()
            && receiver.attrs.is_empty()
            && receiver.qself.is_none()
            && receiver.path.is_ident("self")
            && call.args.len() == 1
            && rhs.attrs.is_empty()
            && rhs.qself.is_none()
            && rhs.path.get_ident().is_some(),
        "unsupported receiver or method arguments"
    );
    Ok(format!("<Self as {bound}>::{}(self, {})", call.method, rhs.path.get_ident().unwrap()))
}

fn stage(src: &Path, library: &Calls, tests: &Calls) -> Result<(Vec<Value>, Expected)> {
    ensure!(!library.is_empty() && library.keys().eq(tests.keys()), "different projected calls in tests");
    let mut changes = vec![];
    let mut expected = Expected::new();
    for file in library.keys().map(|(f, _)| f).collect::<BTreeSet<_>>() {
        let text = fs::read_to_string(file)?;
        let mut out = String::new();
        let mut from = 0;
        for (pos @ (_, start), old) in library.range((file.clone(), 0)..=(file.clone(), usize::MAX)) {
            let other = &tests[pos];
            ensure!(
                old.end == other.end && old.constraint == other.constraint && old.declarations == other.declarations,
                "different projected method or constraint in tests"
            );
            let bound = text.get(old.constraint.clone()).context("invalid projected constraint")?;
            let call = text.get(*start..old.end).context("invalid projected call")?;
            let qualified = qualify(bound, call)?;
            out.push_str(text.get(from..*start).context("overlapping projected calls")?);
            let offset = out.len();
            out.push_str(&qualified);
            let definitions = [old.definitions.clone(), other.definitions.clone()];
            ensure!(
                expected.insert((file.clone(), offset), (out.len(), definitions)).is_none(),
                "duplicate qualified call"
            );
            changes.push(json!({"file":file.strip_prefix(src)?,"byte":start,"before":call,"after":qualified,"bound_byte":old.constraint.start}));
            from = old.end;
        }
        out.push_str(&text[from..]);
        syn::parse_file(&out)?;
        fs::write(file, out)?;
    }
    Ok((changes, expected))
}

fn verify(src: &Path, rows: &str, test: bool, expected: &Expected) -> Result<()> {
    ensure!(!candidate(rows), "missing explicit trait arguments");
    let after = calls(src, rows, "qualified")?;
    for (start, (end, ids)) in expected {
        let call = after.get(start).context("projected method no longer delegates to the explicit constraint")?;
        ensure!(
            call.end == *end && call.definitions == ids[usize::from(test)],
            "projected call selects a different definition"
        );
    }
    Ok(())
}

pub fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<Value> {
    let other = r.discover_mode(id, p, src, !p.test)?;
    let (lib, tests) = if p.test { (other.as_str(), rows) } else { (rows, other.as_str()) };
    let mut report = checked_bounds(src, id, p, r, "explicit projected trait arguments", || {
        let (sites, expected) = stage(src, &calls(src, lib, "inferred")?, &calls(src, tests, "inferred")?)?;
        Ok((sites, move |updated: &str, test| verify(src, updated, test, &expected)))
    })?;
    report["classification"] = json!("experimental");
    report["limit"] = json!(
        "Direct by-value delegation with a unique written local trait bound and an associated type absent from the method inputs."
    );
    report["verification"] = json!(
        "Rechecked owner, method, trait, associated type and bound substitutions. Compared qualified Rust MIR and tracked caller locations for library and tests."
    );
    Ok(report)
}
