//! Safety conditions for vector-to-string transfers and the concrete
//! slice implementation supplying a borrowed Cow. Resolve both selected
//! configurations before and after making the source dialect explicit.
mod borrowed;
mod calls;
mod clauses;
mod queries;
#[cfg(test)]
mod tests;

use super::{Plan, conditions::Conditions, validation::casts::Casts};
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use calls::{Input, Route};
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
    original_slice: String,
    lifted: Option<borrowed::Shape>,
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
    (src, copy): (&Path, &Path),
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
    let y = if let Some(gap) = &route.insertion {
        let result = gap.caller(&y)?;
        gap.stage(copy, &route, false)?;
        fs::write(&vector, &result)?;
        for test in [false, true] {
            r.check_lints(id, p, copy, test)?;
        }
        result
    } else {
        y
    };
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
    let original_slice = fs::read_to_string(src.join(&route.slice))?;
    Ok(Some(Checked { route, modules, original_slice, lifted: None }))
}

impl Checked {
    pub fn uses_operations(&self) -> bool {
        self.route.insertion.is_some()
    }

    // Stage the same API for rustc consumers and the final Rust-dialect
    // module. Seal and call evidence came from the two original modes,
    // and once again from the two active projections.
    pub fn stage_borrowed(&mut self, src: &Path, id: &str, names: &super::reader::Names) -> Result<Option<Value>> {
        let Some(choice) = &self.route.borrowed else { return Ok(None) };
        let file = &mut self.modules[0];
        let module = &choice.module;
        if file.file.as_os_str() != format!("{module}.rs").as_str() {
            return Ok(None);
        }
        let path = src.join(&file.file);
        let root = src.join("lib.rs");
        let mut exports = fs::read_to_string(&root)?;
        let extension = borrowed::EXTENSION;
        ensure!(
            self.lifted.is_none()
                && !exports.contains(extension)
                && !root.is_symlink()
                && !path.is_symlink()
                && fs::read_to_string(&path)? == self.original_slice,
            "changed borrowed receiver input"
        );
        // The validation pass shares a borrow in other methods of
        // this module. Before that pass runs, edit only the original
        // methods and require the two transformations to commute.
        let raw = choice.split(&self.original_slice, &self.route)?;
        let before = choice.split(&file.before, &self.route)?;
        let selected = choice.split(&file.projected, &self.route)?;
        ensure!(
            raw.extension == before.extension
                && raw.dialect == before.dialect
                && before.extension == selected.extension
                && before.dialect == selected.dialect,
            "borrowed receiver changed under cfg selection"
        );
        let mut verified = self.route.view_clauses(&selected.base, 2, names, id)?;
        let at = verified.find('\n').context("missing text dialect")? + 1;
        verified.insert_str(at, "ghost { from Prim.Native.Nat use ℕ };\nghost { from std.List use List };\n");
        file.annotated = verified + &selected.dialect;
        file.projected = selected.base + &selected.extension;
        file.before = before.base + &before.extension;
        exports.push_str(&format!("\n#[doc(hidden)]\npub use crate::{module}::{extension};\n"));
        syn::parse_file(&exports)?;
        syn::parse_file(&file.before)?;
        syn::parse_file(&file.projected)?;
        fs::write(&path, raw.base + &raw.extension)?;
        fs::write(root, exports)?;
        self.lifted = Some(choice.clone());
        let member = format!("{id}::{module}::{}::{}", self.route.slice_trait, self.route.unchecked);
        Ok(Some(json!({"rule":"borrowed text receiver","classification":"experimental",
            "method":member,"extension":extension,
            "obligation":"IsUtf8 on the bytes of the shared reference, for slices and arrays",
            "verification":"Sealed implementations project the complete receiver. Both modes use the selected unsafe default and explicit slice body.",
            "limit":"Changes trait dispatch for one shared method. Check every consumer and the Rattle verdict."})))
    }

    pub fn project(&self, src: &Path, contracts: bool) -> Result<Value> {
        let mut files = vec![];
        let insertion = self.route.insertion.as_ref().map(|gap| gap.stage(src, &self.route, contracts)).transpose()?;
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
        "insertion":insertion,
        "retained_error":self.route.retained.as_ref().map(|e| json!({"type":e.error,
            "owned":e.bytes,"diagnostic":e.detail,"accessors":[e.getter,e.take,e.reason]})),
        "borrowed_receiver":self.lifted.as_ref().map(|s|&s.module),
        "limit":if self.lifted.is_some(){
            "The shared receiver carries the UTF-8 precondition. Check every rewritten caller and the Rattle verdict separately."
        } else {
            "Only the concrete slice impl has clauses. The unsized trait default and all proof verdicts are separate."
        }}))
    }

    pub fn proof(&self) -> Result<String> {
        self.route.proof(self.lifted.as_ref())
    }

    pub fn publish_insertion(&self, proofs: &Path, id: &str) -> Result<()> {
        if let Some(gap) = &self.route.insertion {
            gap.publish(proofs, &self.route, id)?;
        }
        Ok(())
    }
}
