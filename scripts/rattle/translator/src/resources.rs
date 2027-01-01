//! Move literal include!, include_str! and include_bytes! inputs into a generated
//! crate. A private path per site lets rustc witness the read again even
//! when two sites name the same file or a macro has a familiar spelling.
use crate::{graph::Package, reports, resolve::Resolver};
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Component, Path, PathBuf},
};
use syn::{LitStr, Token, punctuated::Punctuated, spanned::Spanned, visit::Visit};

pub mod modules;
mod snapshot;
pub mod tables;
pub use snapshot::{snapshot, verify};

const FOLDER: &str = "__ri";

struct Site {
    mac: String,
    literal: LitStr,
    call: std::ops::Range<usize>,
    doc: bool,
}

#[derive(Default)]
struct Sites(Vec<Site>);
impl<'ast> Visit<'ast> for Sites {
    fn visit_attribute(&mut self, a: &'ast syn::Attribute) {
        if let syn::Meta::NameValue(v) = &a.meta
            && v.path.is_ident("doc")
            && let syn::Expr::Macro(e) = &v.value
            && e.attrs.is_empty()
        {
            self.collect(&e.mac, true);
        } else {
            syn::visit::visit_attribute(self, a);
        }
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.collect(m, false);
    }
}

impl Sites {
    fn collect(&mut self, m: &syn::Macro, doc: bool) {
        // Don't descend into another macro's arguments, matcher or body.
        // A qualified standard macro also resolves relative to this file.
        // The compiler read checks below, rather than the spelling, decide
        // whether this is a builtin (e.g. a local module named core).
        let Some(last) = m.path.segments.last() else { return };
        let name = &last.ident;
        let root = &m.path.segments[0].ident;
        let qualified = m.path.segments.len() == 2 && (root == "std" || root == "core");
        if (m.path.get_ident().is_some() || qualified)
            && (name == "include_str" || name == "include_bytes")
            && let Ok(args) = m.parse_body_with(Punctuated::<LitStr, Token![,]>::parse_terminated)
            && let [path] = args.into_iter().collect::<Vec<_>>().as_slice()
            && (name == "include_bytes"
                || path.value().ends_with(".rs")
                || Path::new(&path.value()).components().any(|c| c == Component::ParentDir))
        {
            self.0.push(Site { mac: name.to_string(), literal: path.clone(), call: m.span().byte_range(), doc });
        }
    }
}

// Resolve a relative path without following a symlink or walking outside the
// source workspace (only the package for dependencies).
fn resolve(base: &Path, source: &Path, from: &Path, path: &str) -> Result<(PathBuf, bool)> {
    let mut target = source.join(from);
    let mut left = false;
    ensure!(target.starts_with(base), "source outside package resources");
    for part in Path::new(path).components() {
        match part {
            Component::Normal(name) => {
                target.push(name);
                ensure!(!target.is_symlink(), "symlink in include path {path}");
            }
            Component::ParentDir if target != base => {
                ensure!(target.pop(), "invalid include path {path}");
                left |= !target.starts_with(source);
            }
            Component::CurDir => (),
            _ => anyhow::bail!("include outside package resources {path}"),
        }
    }
    Ok((target, left))
}

fn edited(mut text: String, mut edits: Vec<(std::ops::Range<usize>, String)>) -> Result<String> {
    edits.sort_by_key(|(range, _)| range.start);
    let mut limit = text.len();
    for (range, replacement) in edits.into_iter().rev() {
        ensure!(range.end <= limit && text.get(range.clone()).is_some(), "invalid include range");
        limit = range.start;
        text.replace_range(range, &replacement);
    }
    Ok(text)
}

pub fn stage(src: &Path, p: &Package, id: &str, resolver: &Resolver<'_>) -> Result<Vec<Value>> {
    let Some(base) = &p.resource_root else { return Ok(Vec::new()) };
    let mut files = vec![];
    crate::specialize::files(src, &mut files)?;
    files.sort();
    let mut candidates = Vec::new();
    let mut has_tracking = false;
    for path in files {
        let text = fs::read_to_string(&path)?;
        has_tracking |= text.contains("track_caller");
        if !text.contains("include_bytes") && !text.contains("include_str") {
            continue;
        }
        let mut sites = Sites::default();
        sites.visit_file(&syn::parse_file(&text)?);
        if !sites.0.is_empty() {
            candidates.push((path, text, sites.0));
        }
    }
    if candidates.is_empty() {
        return Ok(Vec::new());
    }
    let base = base.canonicalize()?;
    let source = p.src.canonicalize()?;
    let mut modes = Vec::new();
    // Once Cargo has supplied locked test metadata, the recovery pass
    // can also witness literal inputs used by those tests.
    // A crate can read a Rust source file as data in a test (for instance
    // as a compression corpus). Stage the original bytes before changing
    // any code. Loading that same file as a module in library mode doesn't
    // establish that the include is active there.
    let source_data = candidates
        .iter()
        .any(|(_, _, sites)| sites.iter().any(|s| s.mac == "include_str" && s.literal.value().ends_with(".rs")));
    let mut with_tests = p.test || source_data || resolver.test_evidence(p)?.is_some();
    // A workspace test can read data from a sibling without importing
    // any dev library. Once staged, that relative path no longer exists.
    // Witness both modes before relocating such a site, even if Cargo
    // selected only the release library.
    if !with_tests && !p.external {
        let package = source.parent().context("missing package directory")?;
        for (path, _, sites) in &candidates {
            let dir = path.parent().unwrap().strip_prefix(src)?;
            for site in sites {
                let (file, _) = resolve(&base, &source, dir, &site.literal.value())?;
                with_tests |= !site.doc && !file.starts_with(package);
            }
        }
    }
    for test in [false, true].into_iter().take(if with_tests { 2 } else { 1 }) {
        let reads = resolver.reads(id, p, &source, test).context("reading original include inputs")?;
        modes.push((test, reads));
    }
    let mut changes = vec![];
    let mut folders = BTreeSet::new();
    let mut copies = BTreeMap::new();
    let mut final_sources = vec![];
    for (path, text, sites) in candidates {
        let rel = path.strip_prefix(src)?;
        let mut edits = Vec::new();
        let mut final_edits = Vec::new();
        for Site { mac, literal, call, doc } in sites {
            let input = literal.value();
            let (file, outside) = resolve(&base, &source, rel.parent().unwrap(), &input)?;
            let binary = mac == "include_bytes";
            let source_text = !outside && !binary && input.ends_with(".rs");
            if !outside && !binary && !source_text {
                continue;
            }
            let key = format!("{file:?}");
            if !modes.iter().any(|(_, reads)| reads.contains(&key)) {
                continue;
            }
            ensure!(file.is_file() && file.canonicalize()? == file, "not a regular input {input}");
            let bytes = fs::read(&file)?;
            if source_text && let Some(original) = &p.cargo_source {
                let path = original.join(file.strip_prefix(&source)?);
                ensure!(
                    path.canonicalize()? == path && fs::read(&path)? == bytes,
                    "projected source differs from original included text {input}"
                );
            }
            if mac == "include_str" {
                std::str::from_utf8(&bytes).context("non-UTF8 include_str input")?;
            }
            let hash = reports::digest_bytes(&bytes);
            let folder = path.parent().unwrap().join(FOLDER);
            if folders.insert(folder.clone()) {
                fs::create_dir(&folder).context("include staging folder already exists")?;
            }
            let target = format!("{FOLDER}/{}", changes.len());
            let copy = path.parent().unwrap().join(&target);
            fs::write(&copy, &bytes)?;
            copies.insert(copy.canonicalize()?, (file, hash.clone(), binary, source_text, changes.len()));
            let span = literal.span();
            let range = span.byte_range();
            ensure!(
                text.get(range.clone())
                    .and_then(|s| syn::parse_str::<LitStr>(s).ok())
                    .is_some_and(|s| s.value() == input),
                "include argument span changed"
            );
            edits.push((range.clone(), format!("{target:?}")));
            let mut change = json!({"file":rel,"line":span.start().line,"macro":mac,"input":input,"sha256":hash});
            if binary {
                // Rattle lacks include_bytes!. Reproduce rustc's own byte
                // string expansion, with no allocation or runtime decoding.
                let value = format!("b\"{}\"", bytes.escape_ascii());
                ensure!(syn::parse_str::<syn::LitByteStr>(&value)?.value() == bytes, "byte literal changed");
                final_edits.push((call, value));
                change["rule"] = json!("embed-bytes");
                change["length"] = json!(bytes.len());
            } else {
                let mut value = format!("{target:?}");
                let old = &text[range.clone()];
                // A doc-only edit can preserve every executable token's
                // byte offset, line and column, including on the same line.
                if doc && old.len() >= value.len() && old.is_ascii() && !old.contains(['\r', '\n', '\t']) {
                    value.push_str(&" ".repeat(old.len() - value.len()));
                    change["fixed_width_doc"] = json!(true);
                }
                final_edits.push((range, value));
                change["rule"] = json!("relocate-input");
                change["output"] = json!(target);
            }
            changes.push(change);
        }
        if edits.is_empty() {
            continue;
        }
        fs::write(&path, edited(text.clone(), edits)?)?;
        final_sources.push((path, edited(text, final_edits)?));
    }
    if changes.is_empty() {
        return Ok(changes);
    }
    let mut observed = BTreeMap::<usize, Vec<&str>>::new();
    for (test, original) in &modes {
        let reads = resolver.reads(id, p, src, *test).context("reading staged include inputs")?;
        for (copy, (file, _, _, source_text, index)) in &copies {
            let active = reads.contains(&format!("{copy:?}"));
            if *source_text && active {
                observed.entry(*index).or_default().push(if *test { "test" } else { "library" });
            }
            ensure!(
                (*source_text && !active) || active == original.contains(&format!("{file:?}")),
                "cannot confirm compiler read of {} in {} mode",
                copy.display(),
                if *test { "test" } else { "library" }
            );
        }
    }
    for (path, text) in final_sources {
        fs::write(path, text)?;
    }
    for (copy, (file, hash, binary, source_text, index)) in copies {
        if source_text {
            let active = observed.remove(&index).context("unconfirmed source text include")?;
            changes[index]["source_text_modes"] = json!(active);
        }
        ensure!(reports::digest(&file)? == hash && reports::digest(&copy)? == hash, "include input changed");
        if binary {
            fs::remove_file(copy)?;
        }
    }
    for folder in folders {
        if fs::read_dir(&folder)?.next().is_none() {
            fs::remove_dir(folder)?;
        }
    }
    for (test, _) in modes {
        ensure!(
            resolver.relocated_expansion(id, p, &source, test)? == resolver.relocated_expansion(id, p, src, test)?,
            "relocated input changes expanded Rust"
        );
    }
    if has_tracking && changes.iter().any(|change| change["fixed_width_doc"] != true) {
        let tracked = crate::script::check_input_locations(src, id, p, resolver)?;
        for change in &mut changes {
            change["tracked_references"] = json!(tracked);
        }
    }
    Ok(changes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{emit, graph::Graph};
    use std::process::Command;

    const EXAMPLE: &str = r##"#![doc = include_str!("../guide.md")]
pub const TEXT: &str = include_str!(r#"../guide.md"#);
pub static DATA: &[u8; 4] = include_bytes!("../data");
#[cfg(test)]
mod tests {
    #[test]
    fn bytes_and_text() {
        assert_eq!(super::TEXT, "é\r\n");
        assert_eq!(super::DATA[0], 0);
        assert_eq!(super::DATA[1], 255);
        assert_eq!(super::DATA[3], 42);
    }
}
"##;

    fn fixture(root: &Path, text: &str) -> Result<Package> {
        let src = root.join("src");
        fs::create_dir(&src)?;
        fs::write(src.join("lib.rs"), text)?;
        fs::write(root.join("guide.md"), "é\r\n")?;
        fs::write(root.join("data"), [0, 255, 0, 42])?;
        Ok(Package { resource_root: Some(root.into()), src, test: true, edition: "2024".into(), ..Default::default() })
    }

    #[test]
    fn release_witnesses_test_only_sibling_inputs() -> Result<()> {
        let input = tempfile::tempdir()?;
        let scratch = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let package = input.path().join("reader");
        let other = input.path().join("options");
        fs::create_dir(&package)?;
        fs::create_dir(&other)?;
        fs::write(other.join("table"), b"alpha\nbeta\n")?;
        fs::write(other.join("bytes"), [0, 0xff, 7])?;
        fs::write(other.join("unused"), b"absent")?;
        let mut p = fixture(
            &package,
            r#"
            pub fn read(s: &str) -> usize { s.lines().count() }
            #[cfg(test)] mod tests {
                #[test] fn check() {
                    let words = include_str!("../../options/table");
                    let data = core::include_bytes!("../../options/bytes");
                    assert_eq!(super::read(words), 2);
                    assert_eq!(data[1], 255);
                }
                #[cfg(any())] const OMITTED: &str = include_str!("../../options/unused");
            }
        "#,
        )?;
        p.test = false;
        p.resource_root = Some(input.path().into());
        let staged = snapshot(&p, &scratch.path().join("first"))?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let (label, edits) = emit::generate(output.path(), "reader", &staged, &BTreeMap::new(), &r)?;
        let new = output.path().join(label.trim_start_matches("//")).join("src");
        assert_eq!(edits[0]["rule"], "relocate-input");
        assert_eq!(edits[1]["rule"], "embed-bytes");
        assert_eq!(edits.iter().filter(|e| e["input"].is_string()).count(), 2);
        assert_eq!(fs::read(new.join("__ri/0"))?, b"alpha\nbeta\n");
        assert!(!new.join("__ri/1").exists());
        assert_eq!(
            r.relocated_expansion("reader", &p, &p.src, true)?,
            r.relocated_expansion("reader", &p, &new, true)?
        );
        Ok(())
    }

    #[test]
    fn snapshots_preserve_only_required_relative_resources_across_overlays() -> Result<()> {
        let input = tempfile::tempdir()?;
        let scratch = tempfile::tempdir()?;
        let p = fixture(input.path(), EXAMPLE)?;
        fs::write(input.path().join("unused"), "unused")?;
        let first = snapshot(&p, &scratch.path().join("first"))?;
        assert_eq!(first.resource_digests.len(), 4);
        let second = snapshot(&first, &scratch.path().join("second"))?;
        assert_eq!(second.resource_digests.len(), 6);
        let base = second.resource_root.as_ref().unwrap();
        assert!(!base.join("unused").exists());
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        r.check_lints("tables", &second, &second.src, true)?;
        let generate = || emit::generate(scratch.path(), "tables", &second, &BTreeMap::new(), &r);
        let (_, edits) = generate()?;
        assert_eq!(edits.len(), 3);
        for path in [input.path().to_path_buf(), first.src.parent().unwrap().into(), base.clone()] {
            let file = path.join("data");
            let data = fs::read(&file)?;
            fs::write(&file, b"xxxx")?;
            assert!(generate().unwrap_err().to_string().contains("projection resource changed"));
            fs::write(file, data)?;
        }
        verify(&second)?;
        Ok(())
    }

    #[test]
    fn includes_need_a_real_compiler_read_and_literal_data() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let p = fixture(input.path(), "mod use_table;\npub use use_table::at;")?;
        let file = p.src.join("use_table.rs");
        fs::write(
            &file,
            "include!(\"table.rs\");\nconst HERE:u32=line!();\npub fn at(i:usize)->char { LETTERS[i].1 }",
        )?;
        let table = p.src.join("table.rs");
        let items = "// example\r\nstatic LETTERS: &[(char,char); 2] = &[\r\n('α','a'), ('β','b')];\r\n";
        fs::write(&table, items)?;
        let graph = Graph::new();
        let resolver = Resolver::new(&graph)?;
        let run = || emit::generate(output.path(), "case_maps", &p, &BTreeMap::new(), &resolver);
        let (label, changes) = run()?;
        assert_eq!(changes.len(), 1);
        assert_eq!(changes[0]["sha256"], reports::digest(&table)?);
        assert_eq!(changes[0]["retained_coordinates"], true);
        let dir = output.path().join(label.trim_start_matches("//")).join("src");
        assert!(!fs::read_to_string(dir.join("use_table.rs"))?.contains("include!"));
        assert_eq!(run()?.0, label);
        fs::write(&table, items.replace("'a'", "'c'"))?;
        assert_ne!(run()?.0, label);
        fs::write(&table, format!("{items}pub const AT:u32=line!();"))?;
        assert!(format!("{:#}", run().unwrap_err()).contains("immutable literal table"));
        fs::write(&table, items)?;
        fs::write(
            &file,
            r#"
const INPUT:&str=include_str!(concat!("table",".rs"));
macro_rules! include { ($p:literal) => { pub fn at(_:usize)->char{'b'} }; }
include!("table.rs");
"#,
        )?;
        assert!(format!("{:#}", run().unwrap_err()).contains("does not read its literal argument"));
        Ok(())
    }

    #[test]
    fn source_used_as_data_keeps_the_original_bytes() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let root = "include!(\"names.rs\");\n#[cfg(test)] mod probe;\n";
        let mut p = fixture(input.path(), root)?;
        p.test = false;
        fs::write(p.src.join("names.rs"), "pub const WIDTH: u32 = 22;")?;
        fs::write(
            p.src.join("probe.rs"),
            format!(
                r#"
const SAMPLE: &str = include_str!("lib.rs");
#[test] fn snapshot() {{ assert_eq!(SAMPLE, {root:?}); }}
"#
            ),
        )?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let (label, changes) = emit::generate(output.path(), "snapshot", &p, &BTreeMap::new(), &r)?;
        let copy = changes.iter().find(|e| e["rule"] == "relocate-input").unwrap();
        assert_eq!(copy["source_text_modes"], json!(["test"]));
        let dir = output.path().join(label.trim_start_matches("//")).join("src");
        assert_eq!(fs::read_to_string(dir.join(copy["output"].as_str().unwrap()))?, root);
        assert!(!fs::read_to_string(dir.join("lib.rs"))?.contains("include!"));
        let binary = output.path().join("probe");
        assert!(
            Command::new("rustc")
                .args(["--edition=2024", "--test"])
                .arg(dir.join("lib.rs"))
                .arg("-o")
                .arg(&binary)
                .status()?
                .success()
        );
        assert!(Command::new(binary).output()?.status.success());

        let projected = snapshot(&p, &output.path().join("copy"))?;
        fs::write(projected.src.join("lib.rs"), format!("{root}// extra\n"))?;
        let error = emit::generate(output.path(), "snapshot", &projected, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains("projected source differs"), "{error:#}");
        fs::write(
            p.src.join("probe.rs"),
            r#"
macro_rules! include_str { ($lit:literal) => { "masked" } }
const SAMPLE: &str = include_str!("lib.rs");
"#,
        )?;
        let error = emit::generate(output.path(), "snapshot", &p, &BTreeMap::new(), &r).unwrap_err();
        ensure!(format!("{error:#}").contains("unconfirmed source text"), "{error:#}");
        Ok(())
    }

    #[test]
    fn constant_aliases_need_both_compiler_comparisons() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let p = fixture(
            input.path(),
            r#"
mod settings {
    #[cfg(test)] pub const LEVEL: i32 = -9;
    #[cfg(not(test))] pub const LEVEL: i32 = 32;
    pub const OFFSET: usize = 7;
    pub const fn level() -> i32 { LEVEL }
}
pub type Count = u16;
include!("names.rs");
#[cfg(any())]
include!("absent.rs");
// The source pretty-printer can move a regular comment across the include.
pub const SOURCE_LINE:u32=line!();
"#,
        )?;
        let table = p.src.join("names.rs");
        let aliases = "pub const LIMIT: i32 = settings::LEVEL;\npub const BASE: Count = settings::OFFSET as Count;\n";
        fs::write(&table, aliases)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let run = || emit::generate(output.path(), "limits", &p, &BTreeMap::new(), &r);
        let (label, edits) = run()?;
        assert_eq!(edits.len(), 2);
        assert_eq!(edits[0]["rule"], "inactive table include");
        assert_eq!(edits[0]["input"], "absent.rs");
        assert_eq!(edits[1]["rule"], "include constant aliases");
        assert_eq!(edits[1]["aliases"], 2);
        assert_eq!(edits[1]["checked"], json!(["library", "test"]));
        let root = output.path().join(label.trim_start_matches("//")).join("src/lib.rs");
        assert!(!fs::read_to_string(root)?.contains("include!"));
        for invalid in ["settings::level()", "settings::LEVEL + 1", "{ settings::LEVEL }", "line!() as i32"] {
            fs::write(&table, aliases.replace("settings::LEVEL", invalid))?;
            let failure = format!("{:#}", run().unwrap_err());
            ensure!(failure.contains("immutable literal table"), "{failure}");
        }
        // A file missing from the production include list can still contribute
        // definitions in the test build. Never blank out such a directive.
        fs::write(&table, aliases)?;
        fs::write(p.src.join("absent.rs"), "pub const EXTRA: i32 = 13;")?;
        let lib = p.src.join("lib.rs");
        fs::write(&lib, fs::read_to_string(&lib)?.replace("cfg(any())", "cfg(test)"))?;
        let failure = format!("{:#}", run().unwrap_err());
        ensure!(failure.contains("root includes depend on cfg(test)"), "{failure}");
        Ok(())
    }

    #[test]
    fn embedded_bytes_participate_in_the_label_and_survive_relocation() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let p = fixture(input.path(), EXAMPLE)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let generate = || emit::generate(output.path(), "assets", &p, &BTreeMap::new(), &r);
        let (label, edits) = generate()?;
        assert_eq!(edits.len(), 3);
        assert_ne!(edits[0]["output"], edits[1]["output"]);
        let src = output.path().join(label.trim_start_matches("//")).join("src");
        assert_eq!(edits[2]["rule"], "embed-bytes");
        assert_eq!(edits[2]["length"], 4);
        assert!(!fs::read_to_string(src.join("lib.rs"))?.contains("include_bytes!"));
        for edit in &edits[..2] {
            assert_eq!(edit["rule"], "relocate-input");
            let path = src.join(edit["output"].as_str().unwrap());
            assert_eq!(reports::digest(&path)?, edit["sha256"]);
        }
        assert_eq!(label, generate()?.0);
        fs::write(input.path().join("data"), [1, 2, 3, 4])?;
        assert_ne!(label, generate()?.0);
        drop(input);
        let bin = output.path().join("test");
        assert!(
            Command::new("rustc")
                .args(["--edition=2024", "--test"])
                .arg(src.join("lib.rs"))
                .arg("-o")
                .arg(&bin)
                .status()?
                .success()
        );
        assert!(Command::new(bin).status()?.success());
        Ok(())
    }

    #[test]
    fn qualified_resource_macros_survive_typed_rechecks() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let source = r#"#![doc = core::include_str!("../guide.md")]
pub static DATA: &[u8; 4] = ::std::include_bytes!("../data");
pub fn view() -> &'static dyn std::fmt::Display { &DATA[0] }
pub fn as_ref() -> &'static u8 { &DATA[1] }
"#;
        let p = fixture(input.path(), source)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let (label, edits) = emit::generate(output.path(), "qualified", &p, &BTreeMap::new(), &r)?;
        assert_eq!(edits[0]["fixed_width_doc"], true);
        assert_eq!(edits[1]["rule"], "embed-bytes");
        let src = output.path().join(label.trim_start_matches("//")).join("src");
        drop(input);
        r.inspect_mode("qualified", &p, &src, false)?;
        r.inspect_mode("qualified", &p, &src, true)?;
        Ok(())
    }

    #[test]
    fn documentation_does_not_move_a_caller() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let suffix = "#[track_caller] pub fn location() -> u32 { column!() }";
        let source = format!(r#"#![doc = include_str!("../guide.md")] {suffix}"#);
        let p = fixture(input.path(), &source)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let (label, edits) = emit::generate(output.path(), "docs", &p, &BTreeMap::new(), &r)?;
        assert_eq!(edits[0]["fixed_width_doc"], true);
        let translated = fs::read_to_string(output.path().join(label.trim_start_matches("//")).join("src/lib.rs"))?;
        assert_eq!(translated.find(suffix), source.find(suffix));
        let ordinary = format!(r#"pub const S:&str = include_str!("../guide.md"); {suffix}"#);
        fs::write(p.src.join("lib.rs"), &ordinary)?;
        let result = emit::generate(output.path(), "docs", &p, &BTreeMap::new(), &r);
        let why = format!("{:#}", result.unwrap_err());
        assert!(why.contains("relocated input changes expanded Rust"), "{why}");
        fs::write(p.src.join("lib.rs"), ordinary.replace("column!()", "0"))?;
        let result = emit::generate(output.path(), "docs", &p, &BTreeMap::new(), &r);
        let why = format!("{:#}", result.unwrap_err());
        assert!(why.contains("location-dependent source"), "{why}");
        Ok(())
    }

    #[test]
    fn embedded_test_data_preserves_only_unchanged_caller_positions() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let original = r#"
#[track_caller]
fn mark(){}
pub fn call(){mark();}
#[test] fn case(){
    let _data=include_bytes!("../data");
    mark();
}
"#;
        let p = fixture(input.path(), original)?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let generate = || emit::generate(output.path(), "embedded", &p, &BTreeMap::new(), &r);
        let (_, changes) = generate()?;
        assert_eq!(changes[0]["rule"], "embed-bytes");
        assert!(changes[0]["tracked_references"].as_u64().unwrap() >= 3);
        for moved in [
            original.replace(";\n    mark();", "; mark();"),
            original.replace("#[test] fn case()", "pub fn case()").replace(";\n    mark();", "; mark();"),
        ] {
            fs::write(p.src.join("lib.rs"), moved)?;
            let error = generate().unwrap_err();
            ensure!(format!("{error:#}").contains("moved a #[track_caller]"), "{error:#}");
        }
        Ok(())
    }

    #[test]
    fn no_copy_of_unread_or_shadowed_payloads() -> Result<()> {
        let input = tempfile::tempdir()?;
        let output = tempfile::tempdir()?;
        let p = fixture(
            input.path(),
            r#"
            #[cfg(any())] const DISABLED: &str = include_str!("../guide.md");
            macro_rules! include_str { ($name:literal) => { "shadowed" } }
            pub const TEXT: &str = include_str!("../guide.md");
        "#,
        )?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let generate = || emit::generate(output.path(), "assets", &p, &BTreeMap::new(), &r);
        let (label, edits) = generate()?;
        assert!(edits.is_empty());
        assert!(!output.path().join(label.trim_start_matches("//")).join("src").join(FOLDER).exists());
        fs::write(
            p.src.join("lib.rs"),
            r#"
            pub const TEXT: &str = include_str!("../guide.md");
            macro_rules! include_str { ($name:literal) => { "shadowed" } }
            pub const OTHER: &str = include_str!("../guide.md");
        "#,
        )?;
        assert!(format!("{:#}", generate().unwrap_err()).contains("cannot confirm compiler read"));
        assert!(resolve(input.path(), &p.src, Path::new(""), "../../other").is_err());
        std::os::unix::fs::symlink("guide.md", input.path().join("link"))?;
        assert!(resolve(input.path(), &p.src, Path::new(""), "../link").is_err());
        Ok(())
    }

    #[test]
    #[ignore = "requires staged Rattle and Bazel"]
    fn rattle_reads_the_snapshots() -> Result<()> {
        let input = tempfile::tempdir()?;
        let qualified = EXAMPLE
            .replacen("include_str!", "core::include_str!", 1)
            .replace("include_bytes!", "::std::include_bytes!");
        let p = fixture(input.path(), &qualified)?;
        let (workspace, _) = crate::staging::workspace()?;
        let graph = Graph::new();
        let r = Resolver::new(&graph)?;
        let (label, _) = emit::generate(&workspace, "assets", &p, &BTreeMap::new(), &r)?;
        drop(input);
        assert!(
            Command::new("bazel")
                .current_dir(workspace)
                .args(["test", "--jobs=2", &format!("{label}:check")])
                .status()?
                .success()
        );
        Ok(())
    }
}
