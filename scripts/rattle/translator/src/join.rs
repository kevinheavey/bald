//! Lower alloc's join for byte buffers. Only the method token changes.
//! A trait import adds the helper without hoisting arguments or receivers.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver, storage::at, test_scope::TestScope};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::visit::Visit;

#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_join";
pub const MANIFEST: &str = "join.json";
pub const SOURCE: &str = include_str!("join/library.rs");
const TRAIT: &str = "\nuse ::rt_join::JoinBytes as _;\n";

pub fn candidate(rows: &str) -> bool {
    rows.lines().any(|line| line.starts_with("join_bytes\t"))
}

type Plan = BTreeMap<PathBuf, BTreeMap<usize, (String, String)>>;

fn plan(src: &Path, rows: &str, expected: &str) -> Result<Plan> {
    let mut edits = Plan::new();
    for row in rows.lines().filter(|row| row.starts_with("join_bytes")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let [kind, start, recv, arg] = fields.as_slice() else { bail!("invalid byte join evidence") };
        ensure!(*kind == expected, "unexpected byte join binding");
        let (file, pos) = at(src, start)?;
        let prior = edits.entry(file).or_default().insert(pos, (recv.to_string(), arg.to_string()));
        ensure!(prior.is_none(), "shared source for byte join calls");
    }
    Ok(edits)
}

#[derive(Default)]
struct Calls(BTreeSet<usize>);
impl<'a> Visit<'a> for Calls {
    fn visit_expr_method_call(&mut self, node: &'a syn::ExprMethodCall) {
        if node.method == "join" && node.attrs.is_empty() && node.args.len() == 1 && node.turbofish.is_none() {
            self.0.insert(node.method.span().byte_range().start);
        }
        syn::visit::visit_expr_method_call(self, node);
    }
}

fn rewrite(src: &Path, edits: &Plan) -> Result<Vec<Value>> {
    let mut sites = vec![];
    for (path, calls) in edits {
        let mut text = fs::read_to_string(path)?;
        let mut found = Calls::default();
        found.visit_file(&syn::parse_file(&text)?);
        for (&pos, (recv, arg)) in calls {
            let token = pos..pos + 4;
            ensure!(found.0.contains(&pos) && text.get(token.clone()) == Some("join"), "unsupported byte join syntax");
            sites.push(json!({"file":path.strip_prefix(src)?,"byte":pos,"receiver":recv,"argument":arg}));
            text.replace_range(token, "__jb");
        }
        text.push_str(TRAIT);
        fs::write(path, text)?;
    }
    Ok(sites)
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>, rows: &str) -> Result<(String, Value)> {
    ensure!(p.edition != "2015", "byte joins need the extern prelude");
    let edits = plan(src, rows, "join_bytes")?;
    let (other, _) = TestScope::inspect(id, p, r, || r.discover_mode(id, p, src, !p.test))?;
    let other = other.context("byte joins require library and test inputs")?;
    ensure!(!edits.is_empty() && edits == plan(src, &other, "join_bytes")?, "byte joins differ under cfg(test)");
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    for file in files {
        let text = fs::read_to_string(file)?;
        ensure!(
            !text.split(|c: char| c != '_' && !c.is_alphanumeric()).any(|s| s == NAME || s == "__jb"),
            "byte join helper name collision"
        );
    }
    let lib = r.forward(id, p, src, false)?;
    let tests = r.forward(id, p, src, true)?;
    let sites = rewrite(src, &edits)?;
    let label = crate::support::publish(root, NAME, SOURCE)?;
    let manifest = src.parent().context("missing package")?.join(MANIFEST);
    let evidence = json!({"library":label,"implementation_sha256":digest_bytes(SOURCE.as_bytes())});
    crate::save_json(&manifest, &evidence)?;
    let mut after = Vec::new();
    for test in [false, true] {
        r.check_lints(id, p, src, test)?;
        let actual = plan(src, &r.discover_mode(id, p, src, test)?, "join_bytes_result")?;
        ensure!(actual == edits, "byte join method, receiver or separator changed");
        after.push(r.forward(id, p, src, test)?);
    }
    let tracked = crate::script::check_forward_locations(&p.src, src, &lib, Some(&tests), &after)?;
    let report = json!({"rule":"byte joins","classification":"experimental","fixed_width":true,
        "tracked_references":tracked,"sites":sites,"support":evidence,
        "limit":"Only stable standard byte views with a single byte separator. Size first, then push separators and bulk-copy each part."});
    Ok((label, report))
}
