//! Exercise strict stock verification on the actual storage modules,
//! independent of memchr, Display and whole-slice validation. Copy Rust
//! items before invoking the ordinary translator. No trait method body
//! in this test crate comes from an alternate implementation.
mod clients;
mod loads;
use super::*;
use syn::{Item, TraitItem, Type, spanned::Spanned};

fn extensions(src: &Path, name: &str, imports: &str, methods: &[&str]) -> Result<String> {
    let text = fs::read_to_string(src)?;
    let mut out = format!("{imports}\n");
    let mut keep = methods.iter().copied().collect::<BTreeSet<_>>();
    let mut seals = 0;
    for item in syn::parse_file(&text)?.items {
        let raw = &text[item.span().byte_range()];
        match &item {
            Item::Mod(m) if m.ident == "private" => out.push_str(raw),
            Item::Fn(f) if name == "ByteSlice" && f.sig.ident == "B" => out.push_str(raw),
            Item::Impl(i)
                if i.trait_
                    .as_ref()
                    .is_some_and(|(_, p, _)| p.is_ident(name) || &text[p.span().byte_range()] == "private::Sealed") =>
            {
                seals += 1;
                out.push_str(raw);
            }
            Item::Trait(t) if t.ident == name => {
                out.push_str(&text[t.span().byte_range().start..t.brace_token.span.open().byte_range().end]);
                for item in &t.items {
                    if let TraitItem::Fn(f) = item
                        && keep.remove(f.sig.ident.to_string().as_str())
                    {
                        out.push_str(&text[item.span().byte_range()]);
                        out.push('\n');
                    }
                }
                out.push('}');
            }
            _ => continue,
        }
        out.push('\n');
    }
    ensure!(
        keep.is_empty() && seals == if name == "ByteSlice" { 4 } else { 2 },
        "incomplete storage methods for {name}: {keep:?}"
    );
    Ok(out)
}

fn storage_impls(src: &Path) -> Result<String> {
    let text = fs::read_to_string(src)?;
    let mut out = String::new();
    let mut macros = (0, 0);
    let mut traits = 0;
    for item in syn::parse_file(&text)?.items {
        match &item {
            Item::Macro(_) => {
                macros.0 += 1;
                out.push_str(&text[item.span().byte_range()]);
            }
            Item::Mod(m) if m.ident == "bstr" || m.ident == "bstring" => {
                let (brace, body) = m.content.as_ref().context("missing trait module")?;
                out.push_str(&text[m.span().byte_range().start..brace.span.open().byte_range().end]);
                out.push('\n');
                for member in body {
                    match member {
                        Item::Use(_) => (),
                        Item::Macro(_) => macros.1 += 1,
                        Item::Impl(i) => {
                            let (_, path, _) = i.trait_.as_ref().context("expected storage trait")?;
                            let id = &path.segments.last().context("missing trait")?.ident;
                            if ["Display", "TryFrom"].iter().any(|s| id == s) {
                                continue;
                            }
                            traits += 1;
                        }
                        _ => bail!("review new storage item"),
                    }
                    out.push_str(&text[member.span().byte_range()]);
                    out.push('\n');
                }
                out.push('}');
            }
            _ => continue,
        }
        out.push('\n');
    }
    eprintln!("selected {traits} impls, {macros:?} macro definitions and calls");
    ensure!(macros == (5, 43) && traits == 82, "missing original trait implementations");
    Ok(out)
}

// Debug formatting walks the actual character indices and distinguishes
// the replacement character from the bytes of a decoding error. Include
// reverse stepping and the source tables, even for forward-only drivers.
fn decoder(path: &Path) -> Result<String> {
    let source = fs::read_to_string(path)?;
    let mut out = "use core::{char,cmp,fmt};\n".to_owned();
    let mut needed = BTreeSet::from([
        "ACCEPT",
        "REJECT",
        "CLASSES",
        "STATES_FORWARD",
        "CharIndices",
        "Utf8Error",
        "decode",
        "decode_lossy",
        "decode_last",
        "decode_last_lossy",
        "decode_step",
        "is_leading_or_invalid_utf8_byte",
    ]);
    let mut impls = 0;
    for item in syn::parse_file(&source)?.items {
        let selected = match &item {
            Item::Const(c) => needed.remove(c.ident.to_string().as_str()),
            Item::Struct(s) => needed.remove(s.ident.to_string().as_str()),
            Item::Fn(f) => needed.remove(f.sig.ident.to_string().as_str()),
            Item::Impl(i)
                if matches!(i.self_ty.as_ref(),Type::Path(p) if
                p.path.segments.last().is_some_and(|s|s.ident=="CharIndices"||s.ident=="Utf8Error")) =>
            {
                impls += 1;
                true
            }
            _ => false,
        };
        if selected {
            out.push_str(&source[item.span().byte_range()]);
            out.push('\n');
        }
    }
    ensure!(impls == 7 && needed.is_empty(), "review original decoder {impls} {needed:?}");
    Ok(out)
}

// Include the complete scalar module, including its own alignment test.
// The two inverse entry points do not depend on memchr.
fn inverse_search(source: &Path, dst: &Path) -> Result<()> {
    fs::create_dir_all(dst)?;
    fs::copy(source.join("scalar.rs"), dst.join("scalar.rs"))?;
    let text = fs::read_to_string(source.join("mod.rs"))?;
    let mut names = BTreeSet::from(["build_table", "find_not", "rfind_not", "scalar"]);
    let mut out = String::new();
    for item in syn::parse_file(&text)?.items {
        let name = match &item {
            Item::Mod(m) => &m.ident,
            Item::Fn(f) => &f.sig.ident,
            _ => continue,
        };
        if names.remove(name.to_string().as_str()) {
            out.push_str(&text[item.span().byte_range()]);
            out.push('\n');
        }
    }
    ensure!(names.is_empty(), "missing inverse byte searches");
    fs::write(dst.join("mod.rs"), out)?;
    Ok(())
}

fn storage(tmp: &Path, source: &Package) -> Result<Package> {
    ensure!(source.features == ["alloc", "std"], "unexpected byte features");
    let p = Package {
        src: tmp.join("src"),
        features: source.features.clone(),
        edition: source.edition.clone(),
        profile: source.profile.clone(),
        ..Default::default()
    };
    fs::create_dir_all(&p.src)?;
    for module in ["bstr.rs", "bstring.rs"] {
        fs::copy(source.src.join(module), p.src.join(module))?;
    }
    inverse_search(&source.src.join("byteset"), &p.src.join("byteset"))?;
    let slice = extensions(
        &source.src.join("ext_slice.rs"),
        "ByteSlice",
        "use crate::{bstr::BStr,byteset,utf8::CharIndices};",
        &[
            "as_bytes",
            "as_bytes_mut",
            "as_bstr",
            "as_bstr_mut",
            "char_indices",
            "find_not_byteset",
            "rfind_not_byteset",
        ],
    )?;
    let vector = extensions(
        &source.src.join("ext_vec.rs"),
        "ByteVec",
        "use crate::bstring::BString;\nuse alloc::vec::Vec;",
        &[
            "as_vec",
            "as_vec_mut",
            "into_vec",
            "as_bstring",
            "as_bstring_mut",
            "to_bstring",
            "push_byte",
            "push_char",
            "push_str",
            "pop_byte",
        ],
    )?;
    fs::write(p.src.join("ext_slice.rs"), slice)?;
    fs::write(p.src.join("ext_vec.rs"), vector)?;
    fs::write(p.src.join("utf8.rs"), decoder(&source.src.join("utf8.rs"))?)?;
    fs::write(p.src.join("impls.rs"), storage_impls(&source.src.join("impls.rs"))?)?;
    fs::write(
        p.src.join("lib.rs"),
        r#"extern crate alloc;
mod bstr;
mod bstring;
mod byteset;
mod ext_slice;
mod ext_vec;
mod impls;
mod utf8;
pub use crate::utf8::{Utf8Error, CharIndices};
pub use crate::bstr::BStr;
pub use crate::bstring::BString;
pub use crate::ext_slice::{B, ByteSlice};
pub use crate::ext_vec::ByteVec;
"#,
    )?;
    Ok(p)
}

// Rust reports the index and location in a panic. Rattle aborts with
// just the category for an out-of-bounds operation. For an assertion,
// compare the complete payload, including formatted invalid bytes.
fn check_verdict(reference: &Path, root: &Path, report: &Value, name: &str) -> Result<()> {
    use super::differential::{ASSERTION_PREFIXES, BOUNDS_PREFIXES, assertion_payload, failure_messages};
    use std::{os::unix::process::ExitStatusExt, process::Command};

    let label = report["client_label"].as_str().context("missing strict driver")?;
    let exe = root.join("bazel-bin").join(label.trim_start_matches("//")).join("driver_compare.verdict");
    ensure!(report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe)?, "changed executable");
    if name == "byte_word_search" {
        return loads::check(&exe);
    }
    let bounds = name == "byte_index_calls";
    let messages = if bounds {
        failure_messages(reference, 10, &BOUNDS_PREFIXES)?
    } else if name == "byte_assertions" {
        failure_messages(reference, 8, &ASSERTION_PREFIXES)?
    } else {
        return Ok(());
    };
    for i in 0..if bounds { 10 } else { 11 } {
        let run = |exe: &Path| -> Result<_> {
            let cwd = tempfile::tempdir()?;
            let out = Command::new(exe).arg(i.to_string()).current_dir(cwd.path()).output()?;
            ensure!(fs::read_dir(cwd.path())?.next().is_none(), "side effect for {name} {i}");
            Ok(out)
        };
        let out = run(&exe)?;
        ensure!(out == run(&exe)? && out.stdout.is_empty(), "unstable failure {name} {i}");
        let Some(original) = messages.get(i) else {
            ensure!(out.status.success() && out.stderr.is_empty(), "debug assertion ran");
            continue;
        };
        // x86_64 Linux SIGILL or SIGABRT.
        ensure!(matches!(out.status.signal(), Some(4 | 6)), "expected abort {name} {i}: {out:?}");
        let text = std::str::from_utf8(&out.stderr)?;
        let payload = text.strip_prefix("panicked: ").or_else(|| {
            let (_, payload) = text.strip_prefix("panicked at ")?.split_once(":\n")?;
            Some(payload)
        });
        let expected = if !bounds {
            assertion_payload(original)
        } else if original.starts_with("index out of bounds") {
            "index out of bounds\n"
        } else {
            "range out of bounds, or not on a char boundary\n"
        };
        ensure!(payload == Some(expected), "{name} {i}: {text:?}, expected {expected:?}");
    }
    Ok(())
}

#[test]
#[ignore = "requires stock verdicts on the selected byte storage and comparison traits"]
fn strict_storage_comparisons() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let translator = Path::new(env!("CARGO_MANIFEST_DIR"));
    let graph = super::differential::direct_graph(translator)?;
    let r = Resolver::new(&graph)?;
    let p = storage(tmp.path(), &graph[&graph::root_key(&graph, "bstr@1.13.1")?])?;
    let reference = tempfile::tempdir()?;
    super::differential::original_libraries(reference.path(), &graph, &r)?;
    let (root, _) = crate::staging::workspace()?;
    let empty = graph::Graph::new();
    let subset = Resolver::new(&empty)?;
    let (label, edits) = crate::emit::generate(&root, "bstr", &p, &BTreeMap::new(), &subset)?;
    let scalar = edits.iter().find(|e| e["rule"] == "immutable byte cursors").context("missing scalar search")?;
    ensure!(
        scalar["native_reads"][0]["obligations"].as_array().is_some_and(|a| a.len() == 10),
        "missing scalar search claims"
    );
    eprintln!("selected storage library {label}");
    for name in [
        "byte_word_search",
        "byte_copies",
        "byte_comparisons",
        "byte_identity",
        "byte_index_calls",
        "byte_ranges",
        "byte_references",
        "byte_queries",
        "byte_assertions",
        "byte_forwarding",
    ] {
        eprintln!("checking strict storage driver {name}");
        let fixture = translator.join("fixtures").join(format!("{name}.rs"));
        let original = super::differential::check_case(reference.path(), &["bstr"], &fixture, &graph, &r)?;
        ensure!(original.stderr.is_empty(), "unexpected {name} diagnostics");
        let rows = original.stdout.iter().filter(|&&c| c == b'\n').count();
        ensure!(rows > 0, "missing output for {name}");
        let dir = tempfile::tempdir()?;
        let report =
            standalone::compare_driver((&root, &subset), ("bstr", &p, &label), dir.path(), &fixture, rows as u64)?;
        ensure!(
            report["runs"]["rattle"][0]["stdout"]["sha256"] == crate::reports::digest_bytes(&original.stdout)
                && report["runs"]["rattle"][0]["stderr"]["bytes"] == 0,
            "{name} differs from complete selected Rust"
        );
        check_verdict(reference.path(), &root, &report, name)?;
    }
    Ok(())
}
