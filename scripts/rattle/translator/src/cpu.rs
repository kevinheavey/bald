//! Honor Rust dispatch on the CPU baseline required by the stock backend.
//! Never make a dynamic feature test succeed by changing a cfg or target.
use crate::{graph::Package, reports::digest_bytes, resolve::Resolver};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use syn::{parse::Parser, visit::Visit};

pub(crate) mod leaf;
mod native;
mod template;
use template::Syntax;
#[cfg(test)]
mod tests;

pub const NAME: &str = "rt_cpu";
pub const MANIFEST: &str = "cpu-dependency.json";
pub const REFERENCE: &str = "pub use ::std::is_x86_feature_detected as detected;\n";

pub fn candidate(records: &str) -> bool {
    records.lines().any(|l| l.starts_with("cpu_"))
}

#[derive(PartialEq, Eq, Debug)]
struct Site {
    end: usize,
    // Empty for an expression invoking the standard detection macro.
    features: String,
    template: Option<usize>,
    closure: bool,
    owners: BTreeSet<String>,
}

type Plan = BTreeMap<PathBuf, BTreeMap<usize, Site>>;

fn select(src: &Path, records: &str) -> Result<Plan> {
    let mut plan = Plan::new();
    for row in records.lines().filter(|l| l.starts_with("cpu_")) {
        let fields = row.split('\t').collect::<Vec<_>>();
        let mut template = None;
        let closure = fields[0] == "cpu_argument";
        let (lo, hi, owner, features) = match fields.as_slice() {
            ["cpu_features", lo, hi, "true", owner, features] => {
                for name in features.split(',') {
                    ensure!(
                        matches!(name, "sse2" | "ssse3" | "avx2"),
                        "translator does not handle target feature {name} at {owner}"
                    );
                }
                (*lo, *hi, *owner, *features)
            }
            ["cpu_detect", lo, hi, "true", owner] => (*lo, *hi, *owner, ""),
            ["cpu_macro" | "cpu_argument", lo, hi, "true", def, owner, "std::is_x86_feature_detected"] => {
                template = Some(crate::storage::at(src, def).context("invalid CPU macro definition")?);
                (*lo, *hi, *owner, "")
            }
            ["cpu_block", owner] => bail!("CPU feature test inside an exported or opaque macro at {owner}"),
            ["cpu_features", _, _, _, owner, ..] => {
                bail!("target feature requires an ordinary unsafe Rust function at {owner}")
            }
            _ => bail!("unresolved CPU feature evidence"),
        };
        let (file, start) = crate::storage::at(src, lo).context("missing CPU feature source span")?;
        let (other, end) = crate::storage::at(src, hi).context("missing CPU feature end span")?;
        ensure!(file == other && end > start, "inconsistent CPU feature span");
        ensure!(
            template.as_ref().is_none_or(|(path, _)| *path == file),
            "CPU feature macro and definition in different files"
        );
        let template = template.map(|(_, at)| at);
        let site = plan.entry(file).or_default().entry(start).or_insert_with(|| Site {
            end,
            features: features.into(),
            template,
            closure,
            owners: BTreeSet::new(),
        });
        ensure!(
            site.end == end && site.features == features && site.template == template && site.closure == closure,
            "conflicting CPU feature uses"
        );
        site.owners.insert(owner.into());
    }
    Ok(plan)
}

fn verify_attr(original: &str, expected: &str) -> Result<()> {
    let attrs = syn::Attribute::parse_outer.parse_str(original)?;
    let [attr] = attrs.as_slice() else { bail!("expected one target annotation") };
    ensure!(attr.path().is_ident("target_feature"), "indirect target annotation");
    let mut list = vec![];
    attr.parse_nested_meta(|meta| {
        if !meta.path.is_ident("enable") {
            return Err(meta.error("unexpected target feature key"));
        }
        let value = meta.value()?.parse::<syn::LitStr>()?.value();
        list.push(value);
        Ok(())
    })?;
    ensure!(list.join(",") == expected, "source and resolved target features differ");
    Ok(())
}

enum Action {
    Attribute(&'static str),
    Avx2,
    Avx512f,
    Ssse3,
    Sse2,
}

struct Edit {
    path: PathBuf,
    byte: usize,
    source: String,
    action: Action,
    report: Value,
}

fn prepare(src: &Path, plan: Plan) -> Result<Vec<Edit>> {
    let mut edits = vec![];
    for (path, sites) in plan {
        let code = fs::read_to_string(&path)?;
        let tree = syn::parse_file(&code)?;
        let mut syntax = Syntax::default();
        syntax.visit_file(&tree);
        let mut previous = code.len();
        for (start, site) in sites.into_iter().rev() {
            let end = site.end;
            ensure!(end <= previous, "overlapping CPU feature edits");
            previous = start;
            let span = start..end;
            let original = code.get(span.clone()).context("invalid CPU feature source")?;
            ensure!(
                original.trim() == original && !original.contains("/*") && !original.contains("//"),
                "unrecognized CPU feature tokens"
            );
            let action = if site.features.is_empty() {
                if let Some(def) = site.template {
                    ensure!(
                        if site.closure {
                            syntax.closure_argument(def, start, end)
                        } else {
                            syntax.conditions.contains(&(def, start, end))
                        },
                        "expected a direct CPU condition in a local macro"
                    );
                } else {
                    ensure!(
                        syntax.calls.contains(&(start, end)),
                        "expected a direct CPU feature expression in {} at {start}",
                        path.strip_prefix(src)?.display()
                    );
                }
                let unqualified =
                    original.strip_prefix("::std::").or_else(|| original.strip_prefix("std::")).unwrap_or(original);
                match unqualified {
                    r#"is_x86_feature_detected!("avx2")"# => Action::Avx2,
                    r#"is_x86_feature_detected!("avx512f")"# => Action::Avx512f,
                    r#"is_x86_feature_detected!("ssse3")"# => Action::Ssse3,
                    r#"is_x86_feature_detected!("sse2")"# => Action::Sse2,
                    _ => bail!("unsupported dynamic CPU feature expression {original}"),
                }
            } else {
                verify_attr(original, &site.features)?;
                let kind = if syntax.attrs.get(&start) == Some(&end) {
                    "attribute"
                } else {
                    ensure!(
                        syntax.functions.contains(&(start, end)),
                        "target feature inside an exported or opaque macro"
                    );
                    "private macro attribute"
                };
                Action::Attribute(kind)
            };
            let kind = match action {
                Action::Attribute(kind) => kind,
                Action::Avx2 => "std AVX2 detection",
                Action::Avx512f => "std AVX-512F detection",
                Action::Ssse3 => "std SSSE3 detection",
                Action::Sse2 => "constant SSE2 detection",
            };
            let mut report =
                json!({"file":path.strip_prefix(src)?,"byte":start,"kind":kind,"source":original,"owners":site.owners});
            if let Some(def) = site.template {
                report["macro_definition"] = json!(def);
                if site.closure {
                    report["closure_argument"] = json!(true);
                }
            }
            edits.push(Edit { path: path.clone(), byte: start, source: original.into(), action, report });
        }
    }
    Ok(edits)
}

fn rewrite(edits: &[Edit], fold: bool) -> Result<()> {
    for group in edits.chunk_by(|a, b| a.path == b.path) {
        let path = &group[0].path;
        let mut code = fs::read_to_string(path)?;
        let mut changed = false;
        for edit in group {
            if matches!(edit.action, Action::Sse2) != fold {
                continue;
            }
            let replacement = match edit.action {
                Action::Attribute(_) => {
                    edit.source.bytes().map(|b| if b == b'\n' || b == b'\r' { char::from(b) } else { ' ' }).collect()
                }
                Action::Sse2 => "true".into(),
                Action::Avx2 => format!(r#"::{NAME}::detected!("avx2")"#),
                Action::Avx512f => format!(r#"::{NAME}::detected!("avx512f")"#),
                Action::Ssse3 => format!(r#"::{NAME}::detected!("ssse3")"#),
            };
            let width = edit.source.len();
            let span = edit.byte..edit.byte + width;
            ensure!(code.get(span.clone()) == Some(edit.source.as_str()), "CPU feature source changed while staging");
            ensure!(replacement.len() <= width, "CPU edit exceeds original width");
            code.replace_range(span, &format!("{replacement:width$}"));
            changed = true;
        }
        if changed {
            fs::write(path, code)?;
        }
    }
    Ok(())
}

pub fn apply(root: &Path, src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(Option<String>, Value)> {
    let inventory = |test| select(src, &r.discover_mode(id, p, src, test)?);
    let selected = inventory(false)?;
    let test = inventory(true)?;
    ensure!(!selected.is_empty() || !test.is_empty(), "empty CPU feature inventory");
    let merged = crate::test_scope::modules::merge(src, id, p, r, selected, test, "CPU features")?;
    let edits = prepare(src, merged.sites)?;
    let detects = edits.iter().any(|e| matches!(e.action, Action::Avx2 | Action::Avx512f | Action::Ssse3));
    ensure!(!detects || p.edition != "2015", "CPU helper requires the extern prelude");
    let folds = edits.iter().filter(|e| matches!(e.action, Action::Sse2)).count();
    if folds != 0 {
        ensure!(
            p.target_features.iter().any(|feature| feature == r#"target_feature="sse2""#),
            "SSE2 is not in Cargo's selected baseline"
        );
        let before = [r.folded_mir(id, p, src, false)?, r.folded_mir(id, p, src, true)?];
        rewrite(&edits, true)?;
        for (test, original) in [false, true].into_iter().zip(before) {
            ensure!(
                !original.is_empty() && original == r.folded_mir(id, p, src, test)?,
                "SSE2 test does not fold to true under rustc in test={test}"
            );
        }
    }
    if folds < edits.len() {
        r.check_facade_inputs(id, p, src, (NAME, REFERENCE), merged.inputs.as_ref(), || rewrite(&edits, false))?;
    } else if let Some(inputs) = &merged.inputs {
        ensure!(
            inputs == &[r.inputs(id, p, src, false)?, r.inputs(id, p, src, true)?],
            "CPU edits changed the compiler file inventory"
        );
    }
    let sites = edits.into_iter().map(|edit| edit.report).collect::<Vec<_>>();
    let mut edit = json!({
        "classification":"experimental","rule":"x86-64 target features","fixed_width":true,
        "baseline":["sse2","ssse3","avx2"], "sites":sites,
        "verification":"Qualified Rust MIR compared under library and test configurations.",
        "limit":"Requires an x86-64-v3 Rattle host. Only active annotations on unsafe Rust functions covered by the backend baseline.",
    });
    if folds != 0 {
        edit["sse2"] = json!({"sites":folds,"value":true,"mir_opt_level":1,
            "verification":"SSE2 is in Cargo's target features. Library and test MIR are identical after constant folding, before any other CPU edits."});
    }
    if !merged.separate.is_empty() {
        edit["configuration_specific_files"] = json!(merged.separate);
    }
    if !detects {
        return Ok((None, edit));
    }
    let (library, archive) = native::publish(root)?;
    edit["classification"] = json!("foreign");
    edit["rust_facade_sha256"] = json!(digest_bytes(REFERENCE.as_bytes()));
    edit["archive"] = archive;
    edit["library"] = json!(library);
    edit["limit"] = json!(
        "Requires an x86-64-v3 Rattle host. Dynamic detection calls the standard detector on cache misses. The imported functions need contracts."
    );
    crate::save_json(&src.parent().context("missing package")?.join(MANIFEST), &edit)?;
    Ok((Some(library), edit))
}
