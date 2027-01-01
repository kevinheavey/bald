//! Private-array and packed checksum codecs. Selection is by resolved
//! operations. Never patch a package by name or change its Cargo features.
//! Check the Rust edits in both modes before emitting the Rattle-only layer.
use crate::{emit, graph::Package, reports::digest_bytes, resolve::Resolver, storage::at};
use anyhow::{Context, Result, bail, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    ops::Range,
    path::{Path, PathBuf},
    process::Command,
};
use syn::{spanned::Spanned, visit::Visit};

mod arrays;
mod dots;
mod packed;
pub(crate) mod reader;
#[cfg(test)]
mod tests;

pub(crate) fn candidate(rows: &str) -> bool {
    ["vector_use\t_mm256_maddubs_epi16\t", "vector_use\t_mm_clmulepi64_si128\t"]
        .iter()
        .all(|prefix| rows.lines().any(|l| l.starts_with(prefix)))
}

type Edits = BTreeMap<PathBuf, Vec<(Range<usize>, String, &'static str)>>;

fn span(src: &Path, lo: &str, hi: &str) -> Result<(PathBuf, Range<usize>)> {
    let (path, start) = at(src, lo)?;
    let (file, end) = at(src, hi)?;
    ensure!(path == file && start < end, "invalid codec span");
    Ok((path, start..end))
}

fn write(src: &Path, edits: Edits) -> Result<Vec<Value>> {
    let mut sites = Vec::new();
    for (path, mut entries) in edits {
        let mut input = fs::read_to_string(&path)?;
        entries.sort_by_key(|e| e.0.start);
        let mut before = input.len() + 1;
        for (range, text, kind) in entries.into_iter().rev() {
            ensure!(range.end <= before && range.start < before, "overlapping codec edits");
            let old = input.get(range.clone()).context("bad codec byte range")?;
            sites.push(json!({"file":path.strip_prefix(src)?,"byte":range.start,"kind":kind,
                "original":digest_bytes(old.as_bytes()),"generated":digest_bytes(text.as_bytes())}));
            before = range.start;
            input.replace_range(range, &text);
        }
        fs::write(path, input)?;
    }
    Ok(sites)
}

// An extern block inside an allocator body is legal in Rust 2021 but
// cannot declare a trusted import in Rattle. Lift just that declaration
// with the enclosing cfg. Both configurations must resolve every use
// to the same symbol, caller and signature afterwards.
fn declarations(path: &Path, edits: &mut Edits) -> Result<()> {
    let input = fs::read_to_string(path)?;
    let tree = syn::parse_file(&input)?;
    let mut lifted = String::new();
    for item in &tree.items {
        let syn::Item::Fn(wrapper) = item else { continue };
        for stmt in &wrapper.block.stmts {
            let syn::Stmt::Item(syn::Item::ForeignMod(block)) = stmt else { continue };
            let [syn::ForeignItem::Fn(decl)] = block.items.as_slice() else {
                bail!("expected a single allocator declaration")
            };
            ensure!(
                wrapper.sig.abi.as_ref().is_some_and(|a| a.name.as_ref().is_some_and(|s| s.value() == "C"))
                    && wrapper.sig.unsafety.is_some()
                    && block.unsafety.is_none()
                    && block.attrs.is_empty()
                    && block.abi.name.as_ref().is_some_and(|s| s.value() == "C")
                    && decl.attrs.is_empty()
                    && matches!(decl.vis, syn::Visibility::Inherited)
                    && decl.sig.variadic.is_none()
                    && wrapper.attrs.iter().all(|a| a.path().is_ident("doc") || a.path().is_ident("cfg")),
                "unreviewed allocator declaration"
            );
            let range = block.span().byte_range();
            lifted.push('\n');
            for cfg in wrapper.attrs.iter().filter(|a| a.path().is_ident("cfg")) {
                lifted.push_str(&input[cfg.span().byte_range()]);
                lifted.push('\n');
            }
            lifted.push_str("unsafe ");
            lifted.push_str(&input[range.clone()]);
            lifted.push('\n');
            let spaces = input[range.clone()].chars().map(|c| if c == '\n' { '\n' } else { ' ' }).collect();
            edits.entry(path.to_owned()).or_default().push((range, spaces, "lift foreign declaration"));
        }
    }
    if !lifted.is_empty() {
        let end = input.len();
        edits.entry(path.to_owned()).or_default().push((end..end, lifted, "allocator declarations"));
    }
    Ok(())
}

fn foreign(rows: &str) -> Vec<&str> {
    let mut sites = rows.lines().filter(|l| l.starts_with("codec_foreign\t")).collect::<Vec<_>>();
    sites.sort_unstable();
    sites
}

fn pointers(src: &Path, rows: &str, edits: &mut Edits) -> Result<()> {
    let mut allocators = BTreeSet::new();
    for line in rows.lines().filter(|l| l.starts_with("codec_bytes\t") || l.starts_with("codec_equal\t")) {
        let fields = line.split('\t').collect::<Vec<_>>();
        match fields.as_slice() {
            ["codec_bytes", lo, hi, first, last, binding, mutable] => {
                let (path, range) = span(src, lo, hi)?;
                let (file, arg) = span(src, first, last)?;
                ensure!(
                    path == file && at(src, binding)?.0 == file && range.start < arg.start && arg.end < range.end,
                    "nonlocal codec output"
                );
                let input = fs::read_to_string(&file)?;
                let name = input.get(arg).context("invalid slice argument")?;
                syn::parse_str::<syn::Ident>(name)?;
                let helper = match *mutable {
                    "true" => "__codec_output",
                    "false" => "__codec_bytes",
                    _ => bail!("invalid slice mutability"),
                };
                let value = format!("crate::{helper}({name})");
                let width = range.len();
                ensure!(
                    value.len() <= width
                        && input[range.clone()].is_ascii()
                        && !input[range.clone()].contains(['\n', '\t', '!', '#']),
                    "nonlocal byte cast"
                );
                edits.entry(path).or_default().push((range, format!("{value:width$}"), "byte slice"));
            }
            ["codec_equal", lo, hi, ll, lh, rl, rh, _signature] => {
                let (path, range) = span(src, lo, hi)?;
                let (left, l) = span(src, ll, lh)?;
                let (right, r) = span(src, rl, rh)?;
                ensure!(
                    left == path && right == path && range.start == l.start && l.end < r.start && range.end == r.end,
                    "indirect allocator comparison"
                );
                let input = fs::read_to_string(&path)?;
                ensure!(input[l.end..r.start].trim() == "==", "unrecognized pointer equality");
                // Rattle's FnPtr excludes extern "C". Compare the two
                // actual function addresses, in order, with no call.
                let address = |r: Range<usize>| format!("::core::mem::transmute::<_, *const ()>({})", &input[r]);
                let value = format!("unsafe {{ {} == {} }}", address(l), address(r));
                allocators.insert(path.clone());
                edits.entry(path).or_default().push((range, value, "allocator address"));
            }
            _ => bail!("bad codec pointer evidence"),
        }
    }
    for path in allocators {
        declarations(&path, edits)?;
    }
    let lib = src.join("lib.rs");
    let input = fs::read_to_string(&lib)?;
    let i = input.len();
    edits.entry(lib).or_default().push((i..i, include_str!("compression/views.rs.in").to_owned(), "byte reborrows"));
    Ok(())
}

pub(crate) fn apply(src: &Path, id: &str, p: &Package, r: &Resolver<'_>) -> Result<(String, String, Value)> {
    ensure!(
        !p.test
            && p.deps.is_empty()
            && p.script.is_none()
            && p.edition == "2021"
            && p.profile["debug_assertions"] == false
            && p.profile["overflow_checks"] == false
            && p.profile["opt_level"] == "3"
            && p.profile["panic"] == "unwind"
            && p.target_env.as_deref() == Some("gnu")
            && p.target_features == [r#"target_feature="fxsr""#, r#"target_feature="sse""#, r#"target_feature="sse2""#]
            && p.features
                .iter()
                .all(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')),
        "packed checksum needs a standalone release library on baseline x86-64 GNU"
    );
    let normal = r.codec(id, p, src, false)?;
    let tests = r.codec(id, p, src, true)?;
    let relevant = |s: &str| {
        s.lines()
            .filter(|l| l.starts_with("codec_bytes\t") || l.starts_with("codec_equal\t"))
            .map(str::to_owned)
            .collect::<BTreeSet<_>>()
    };
    ensure!(
        !relevant(&normal).is_empty() && relevant(&normal) == relevant(&tests),
        "conditional codec pointer conversions"
    );
    let mut edits = Edits::new();
    pointers(src, &normal, &mut edits)?;
    let constants = arrays::prepare(src, id, p, [&normal, &tests], &mut edits)?;
    let before = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    // The location checker compares entire #[track_caller] bodies, even
    // if every call site is unchanged. Account for just the rustc-typed
    // reborrows in the declaration snapshot. They consume an ASCII span
    // on one line and preserve its exact width. Compare actual compiler
    // observations before *any* codec edit and after *all* Rust edits.
    let temp = tempfile::tempdir()?;
    let baseline = temp.path().join("src");
    emit::copy(src, &baseline)?;
    let mut views = Edits::new();
    for (file, changes) in &edits {
        for change in changes.iter().filter(|e| e.2 == "byte slice") {
            let copy = baseline.join(file.strip_prefix(src)?);
            views.entry(copy).or_default().push(change.clone());
        }
    }
    write(&baseline, views)?;
    let rust = write(src, edits)?;
    arrays::recheck(src, id, p, &constants)?;
    let after = [r.forward(id, p, src, false)?, r.forward(id, p, src, true)?];
    let tracked = crate::script::check_forward_locations(&baseline, src, &before[0], Some(&before[1]), &after)?;
    let recheck = |test, before: &str| -> Result<(String, String)> {
        let rows = r.codec(id, p, src, test)?;
        ensure!(relevant(&rows).is_empty(), "unhandled codec conversion");
        ensure!(foreign(before) == foreign(&rows), "allocator calls or signatures changed");
        Ok((r.discover_mode(id, p, src, test)?, rows))
    };
    let (normal, lib_factors) = recheck(false, &normal)?;
    let (tests, test_factors) = recheck(true, &tests)?;
    // Preserve the Rust-compilable intermediate for a third differential
    // reference. The CPU and register adapters below use Rattle syntax.
    let control = src.parent().context("missing codec stage")?.join("checksum_control");
    emit::copy(src, &control)?;
    let mut edits = Edits::new();
    let (rules, deps, boundary) =
        packed::stage(src, id, p, &normal, &tests, [&lib_factors, &test_factors], &mut edits)?;
    let rattle = write(src, edits)?;
    Ok((
        rules,
        deps,
        json!({
            "rule":"packed checksum codec","classification":"experimental",
            "rust_edits":rust,"target_edits":rattle,"constants":constants.report,
            "tracked_references":tracked,"host":boundary,"control_sha256":emit::hash(&control)?,"validated":["library","test"],
            "limit":"x86-64-v3. Private fixed widths. Native Rust feature queries and carryless CRC folding. Compiler observations and runtime comparisons are not a proof."
        }),
    ))
}
