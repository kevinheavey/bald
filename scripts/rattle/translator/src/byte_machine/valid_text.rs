//! Safety conditions for vector-to-string transfers and the concrete
//! slice implementation supplying a borrowed Cow. Resolve both selected
//! configurations before and after making the source dialect explicit.
mod calls;
mod clauses;
mod conditions;
mod queries;
#[cfg(test)]
mod tests;

use super::{Plan, validation::casts::Casts};
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use calls::{Input, Route};
use conditions::Conditions;
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

struct Module {
    file: PathBuf,
    before: String,
    projected: String,
    annotated: String,
}

pub(super) struct Checked {
    route: Route,
    modules: [Module; 2],
}

fn identify(
    src: &Path,
    validator: &str,
    files: [(&Path, &str); 2],
    records: &[String],
    casts: &Casts,
) -> Result<Option<Route>> {
    let [(slice, xs), (vector, ys)] = files;
    let subset = Input { file: slice, ast: &syn::parse_file(xs)?, code: xs };
    let owned = Input { file: vector, ast: &syn::parse_file(ys)?, code: ys };
    let [ordinary, test] = records else { anyhow::bail!("missing selected byte modes") };
    let found = calls::select(src, &subset, &owned, validator, ordinary, casts)?;
    ensure!(
        found == calls::select(src, &subset, &owned, validator, test, casts)?,
        "text contracts differ by configuration"
    );
    Ok(found)
}

pub(super) fn prepare(
    plan: &Plan,
    copy: &Path,
    module: &Path,
    id: &str,
    p: &Package,
    r: &Resolver<'_>,
    records: &[String],
) -> Result<Option<Checked>> {
    let Some(casts) = &plan.casts else { return Ok(None) };
    let Some((slice, vector)) = calls::file_pair(copy, &records[0])? else { return Ok(None) };
    let local = syn::parse_file(&fs::read_to_string(module)?)?;
    let mut definitions = local.items.iter().filter_map(|item| match item {
        syn::Item::Fn(f) if f.sig.ident == plan.names["validator"] => Some(f.sig.ident.span().byte_range().start),
        _ => None,
    });
    let at = definitions.next().context("missing validator for owned bytes")?;
    ensure!(definitions.next().is_none(), "ambiguous validation function");
    let validator = format!("{}:{at}", module.display());
    let xs = fs::read_to_string(&slice)?;
    let ys = fs::read_to_string(&vector)?;
    let Some(mut route) = identify(copy, &validator, [(&slice, &xs), (&vector, &ys)], records, casts)? else {
        return Ok(None);
    };
    let (Some(a), Some(b)) = (Conditions::collect(&syn::parse_file(&xs)?), Conditions::collect(&syn::parse_file(&ys)?))
    else {
        return Ok(None);
    };
    let selected = Conditions::resolve([&a, &b].into_iter(), id, p, r)?;
    let (Some(x), Some(y)) = (a.project(&xs, &selected)?, b.project(&ys, &selected)?) else { return Ok(None) };
    fs::write(&slice, &x)?;
    fs::write(&vector, &y)?;
    let mut observed = vec![];
    for test in [false, true] {
        let rows = r.discover_mode(id, p, copy, test)?;
        casts.verify(plan, copy, module, &rows)?;
        observed.push(rows);
    }
    let actual = identify(copy, &validator, [(&slice, &x), (&vector, &y)], &observed, casts)?;
    ensure!(actual.as_ref() == Some(&route), "changed vector transfer after cfg selection");
    if let Some(prefix) = &plan.prefix {
        let scanner = prefix.definition(copy)?;
        let select = |code: &str, rows: &str| {
            let input = Input { file: &slice, ast: &syn::parse_file(code)?, code };
            queries::Queries::select(
                &plan.names,
                (&route.slice_trait, &route.project),
                &input,
                &validator,
                &scanner,
                rows,
            )
        };
        let matched = select(&xs, &records[0])?;
        ensure!(
            select(&xs, &records[1])? == matched
                && select(&x, &observed[0])? == matched
                && select(&x, &observed[1])? == matched,
            "changed slice queries after cfg selection"
        );
        route.queries = matched;
    }
    let modules = [
        Module {
            file: route.slice.clone(),
            before: xs,
            annotated: route.view_clauses(&x, 3, &plan.names, id)?,
            projected: x,
        },
        Module {
            file: route.vector.clone(),
            before: ys,
            annotated: route.owner_clauses(&y, &plan.names)?,
            projected: y,
        },
    ];
    Ok(Some(Checked { route, modules }))
}

impl Checked {
    pub fn project(&self, src: &Path, contracts: bool) -> Result<Value> {
        let mut files = vec![];
        for change in &self.modules {
            let path = src.join(&change.file);
            let rt = path.with_extension("rt");
            ensure!(
                path.extension().is_some_and(|e| e == "rs")
                    && !rt.try_exists()?
                    && !path.is_symlink()
                    && path.canonicalize()?.starts_with(src.canonicalize()?)
                    && fs::read_to_string(&path)? == change.before,
                "changed or conflicting text module {}",
                change.file.display()
            );
            if contracts {
                fs::write(&rt, &change.annotated)?;
                fs::remove_file(&path)?;
            } else {
                fs::write(&path, &change.projected)?;
            }
            files.push(json!({"file":change.file,"original":digest_bytes(change.before.as_bytes()),
                "projected":digest_bytes(change.projected.as_bytes()),"annotated":digest_bytes(change.annotated.as_bytes())}));
        }
        Ok(json!({"concrete_slice":self.route.slices,"vector_trait":self.route.vectors,
            "slice_requires":self.route.unchecked,"owned_requires":self.route.cast,
            "checked_callers":[self.route.checked,self.route.lossy],"files":files,
            "checked_borrow":self.route.mapped,
            "queries":self.route.queries.as_ref().map(|q| [&q.ascii, &q.first, &q.utf8]),
            "mutable_views":self.route.edits.as_ref().map(|e| json!({"slice":e.slice,"vector":e.vector,"push":e.push,"pop":e.pop})),
            "retained_error":self.route.retained.as_ref().map(|e| json!({"type":e.error,
                "owned":e.bytes,"diagnostic":e.detail,"accessors":[e.getter,e.take,e.reason]})),
            "limit":"Only the concrete slice impl has clauses. The unsized trait default and all proof verdicts are separate."}))
    }

    pub fn proof(&self) -> Result<String> {
        self.route.proof()
    }
}
