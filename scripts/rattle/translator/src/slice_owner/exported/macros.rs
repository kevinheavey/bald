//! Expression spans alone cannot authorize changes in macro arguments.
//! A user macro can also stringify the same tokens or match them twice.
use super::{Changes, coords};
use anyhow::{Context, Result, bail, ensure};
use std::{collections::BTreeMap, path::PathBuf};
use syn::{Expr, Macro, Token, punctuated::Punctuated, visit::Visit};

type Span = (usize, usize);

#[derive(Default)]
pub(super) struct Sites {
    kinds: BTreeMap<Span, String>,
    literals: BTreeMap<Span, String>,
}

impl Sites {
    pub(super) fn contains_argument(&self, (lo, hi): Span) -> bool {
        self.kinds
            .iter()
            .any(|(&(start, end), role)| matches!(role.as_str(), "standard" | "assert") && start < lo && hi < end)
    }

    pub(super) fn editable(&self, m: &Macro) -> bool {
        self.kinds.get(&coords(m)).is_some_and(|kind| kind != "opaque")
    }
}

pub(super) fn observe(
    files: &mut BTreeMap<PathBuf, Sites>,
    op: &str,
    kind: &str,
    lo: &str,
    hi: &str,
    extra: &[&str],
) -> Result<()> {
    // These are lookups only. Never read paths from macro expansions.
    let (file, a) = lo.rsplit_once(':').context("missing macro start")?;
    let (end, b) = hi.rsplit_once(':').context("missing macro end")?;
    ensure!(file == end, "cross-file macro");
    let sites = files.entry(file.into()).or_default();
    let (map, value) = match (op, kind, extra) {
        ("macro_kind", "standard" | "assert" | "opaque", []) => (&mut sites.kinds, kind),
        ("macro_text", "assert", [text]) => (&mut sites.literals, *text),
        _ => bail!("unknown byte macro record"),
    };
    if let Some(old) = map.insert((a.parse()?, b.parse()?), value.to_owned()) {
        ensure!(old == value, "byte macro differs across configurations");
    }
    Ok(())
}

pub(super) fn arguments(m: &Macro) -> syn::Result<Punctuated<Expr, Token![,]>> {
    m.parse_body_with(Punctuated::parse_terminated)
}

struct Guard<'a> {
    sites: Option<&'a Sites>,
    changes: &'a mut Changes,
    result: Result<()>,
}

impl Guard<'_> {
    fn inspect(&mut self, m: &Macro) -> Result<()> {
        let pos = coords(m);
        if !self.changes.0.iter().any(|(r, _)| pos.0 < r.start && r.end < pos.1) {
            return Ok(());
        }
        let sites = self.sites.context("unresolved macro around byte operation")?;
        let kind = sites.kinds.get(&pos).context("unresolved macro around byte operation")?;
        ensure!(kind != "opaque", "opaque macro around byte operation");
        let args = arguments(m).context("unsupported byte macro arguments")?;
        if kind == "assert" && args.len() == 1 {
            let text = sites.literals.get(&pos).context("missing original byte assertion message")?;
            let message = syn::parse_str::<syn::LitStr>(text)?.value();
            ensure!(!message.contains(['{', '}']), "byte assertion contains format syntax");
            let end = coords(&args[0]).1;
            self.changes.0.push((end..end, format!(", {text}")));
        }
        for arg in &args {
            self.visit_expr(arg);
        }
        Ok(())
    }
}

impl<'ast> Visit<'ast> for Guard<'_> {
    fn visit_macro(&mut self, m: &'ast Macro) {
        if self.result.is_ok()
            && let Err(error) = self.inspect(m)
        {
            self.result = Err(error);
        }
    }
}

// Check after every edit has been scheduled. Some projections are
// driven directly by type-check results and bypass syntax visitors.
pub(super) fn check(tree: &syn::File, changes: &mut Changes, sites: Option<&Sites>) -> Result<()> {
    let mut guard = Guard { sites, changes, result: Ok(()) };
    guard.visit_file(tree);
    guard.result
}
