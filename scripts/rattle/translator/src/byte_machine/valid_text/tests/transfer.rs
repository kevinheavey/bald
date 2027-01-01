//! Exercise both receiver families together through their checked
//! borrow. Keep the independent sized and unsized controls for comparison.
mod arrays;
mod insertion;
use super::*;
use crate::{byte_machine, emit, graph};
use std::collections::BTreeMap;
use syn::spanned::Spanned;
use syn::{ImplItem, Item, TraitItem};

fn selected(tmp: &Path) -> Result<Checked> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).ancestors().nth(3).unwrap();
    let key = "bstr@1.13.1";
    let g = graph::load(repo, &[key.into()], false, &["--release".into()])?;
    let id = graph::root_key(&g, key)?;
    let p = &g[&id];
    let r = Resolver::new(&g)?;
    let src = &tmp.join("full");
    emit::copy(&p.src, src)?;
    r.supply_tests(&id, p)?;
    let observe = || r.discover(&id, p, src);
    let edit = crate::slice_owner::apply(src, &id, p, &r, &observe()?)?.context("missing public byte views")?;
    crate::borrow_input::apply(src, &id, p, &r, &observe()?, &[edit])?.context("missing byte arguments")?;
    crate::defaults::apply(src, &id, p, &r, &observe()?)?;
    let plan = byte_machine::check(src, &id, p, &r, &observe()?)?.context("missing machine")?;
    plan.valid_text.context("missing byte transfer contracts")
}

// Copy the actual method bodies, declarations, private seals and impls.
// Only the slice method is made required. Its concrete implementation was
// already emitted by the default-method pass for the unsized implementor.
fn subset(source: &str, tr: &str, names: &[&str], receiver: &str) -> Result<String> {
    let mut text = if receiver != "Vec<u8>" { "use core::str;\n".to_owned() } else { String::new() };
    let mut seen = (0, 0);
    let needed = |name: &syn::Ident| names.iter().any(|s| name == s);
    let literal = |span: proc_macro2::Span| &source[span.byte_range()];
    for item in syn::parse_file(source)?.items {
        match item {
            Item::Mod(m) if m.ident == "private" => text.push_str(literal(m.span())),
            Item::Trait(t) if t.ident == tr => {
                text.push_str(&source[t.vis.span().byte_range().start..t.brace_token.span.open().byte_range().end]);
                for m in &t.items {
                    let TraitItem::Fn(f) = m else { continue };
                    if !needed(&f.sig.ident) {
                        continue;
                    }
                    if receiver == "[u8]" && f.default.is_some() {
                        text.push_str(literal(f.sig.span()));
                        text.push(';');
                    } else {
                        text.push_str(literal(m.span()));
                    }
                    text.push('\n');
                    seen.0 += 1;
                }
                text.push('}');
            }
            Item::Impl(i) if literal(i.self_ty.span()) == receiver => {
                let Some((_, path, _)) = &i.trait_ else { continue };
                if path.is_ident(tr) {
                    text.push_str(
                        &source[i.impl_token.span.byte_range().start..i.brace_token.span.open().byte_range().end],
                    );
                    for m in &i.items {
                        if matches!(m,ImplItem::Fn(f) if needed(&f.sig.ident)) {
                            text.push_str(literal(m.span()));
                            text.push('\n');
                            seen.1 += 1;
                        }
                    }
                    text.push('}');
                } else if literal(path.span()) == "private::Sealed" {
                    text.push_str(literal(i.span()));
                }
            }
            _ => continue,
        }
        text.push('\n');
    }
    let supplied = match receiver {
        "[u8; N]" => 1,
        "[u8]" => names.len(),
        _ => 3,
    };
    ensure!(seen == (names.len(), supplied), "incorrect selection for {tr}: {seen:?}");
    Ok(text)
}

fn proof(r: &Route, lift: Option<&borrowed::Shape>) -> Result<String> {
    // Only String is carried by this subset. The other owner
    // contracts belong to the rest of the vector trait.
    let mut local = r.clone();
    local.hidden = "string".to_owned();
    let generated = local.proof(lift)?.replace("@crate@", "octets");
    let (head, defs) = generated.split_once("\n\n").context("missing proof declarations")?;
    let mut keep = String::new();
    let excluded = [
        format!("{}-{}-", r.slices, r.text),
        format!("{}-{}-", r.vectors, r.checked),
        format!("{}-{}-", r.vectors, r.lossy),
    ];
    let omit = |s: &str| excluded.iter().any(|prefix| s.contains(prefix));
    for line in head.lines() {
        if !omit(line) && !line.contains(".specs.ByteMachine use") {
            keep.push_str(line);
            keep.push('\n');
        }
    }
    for body in defs.split("\n\n") {
        if !omit(body) {
            keep.push('\n');
            keep.push_str(body);
            keep.push('\n');
        }
    }
    ensure!(
        keep.lines().filter(|l| l.starts_with("pub ")).count() == if lift.is_some() { 16 } else { 12 }
            && !keep.contains('@'),
        "missing transfer proof"
    );
    Ok(keep)
}

// Independent callers for the two unsafe operations. The stock library
// supplies the guard and the only facts about its result.
const CLIENTS: &str = r#"
mod ext_slice;
mod fixed_view;
mod ext_vec;
pub use ext_slice::ByteSlice;
pub use ext_vec::ByteVec;

pub fn read(bytes: &[u8]) -> Option<&str> {
    match core::str::from_utf8(bytes) {
        Ok(_) => Some(unsafe { bytes.to_str_unchecked() }),
        Err(_) => None,
    }
}

pub fn fixed<const N:usize>(array:&[u8;N]) -> Option<&str> {
    use fixed_view::ByteSlice as _;
    match core::str::from_utf8(array) {
        Ok(_) => Some(unsafe { array.to_str_unchecked() }),
        Err(_) => None,
    }
}

pub fn take(bytes: Vec<u8>) -> Result<String, Vec<u8>> {
    match core::str::from_utf8(&bytes) {
        Ok(_) => Ok(unsafe { bytes.into_string_unchecked() }),
        Err(_) => Err(bytes),
    }
}

pub fn round_trip(bytes: &mut Vec<u8>, byte: u8) -> Option<u8> {
    bytes.push_byte(byte);
    bytes.pop_byte()
}
"#;

fn clients() -> Result<String> {
    let signature = "pub fn round_trip(bytes: &mut Vec<u8>, byte: u8) -> Option<u8>";
    ensure!(CLIENTS.matches(signature).count() == 1, "missing edit caller");
    let clause = format!("{signature} ensures {{ result ≡ Some byte × bytes.new ≡ bytes.old }}");
    Ok(format!("#![dialect(Rust)]\n{}", CLIENTS.replace(signature, &clause)))
}

fn isolate(
    root: &Path,
    tmp: &Path,
    resolver: &Resolver<'_>,
    together: bool,
    insert: bool,
) -> Result<(Package, String)> {
    let checked = selected(tmp)?;
    let mut local = checked.route;
    ensure!(local.insertion.is_some(), "missing checked vector insertion");
    if !insert {
        local.insertion = None;
    }
    ensure!(local.retained.take().is_some(), "missing checked error recovery");
    ensure!(local.mapped.take().is_some(), "missing checked view");
    ensure!(local.queries.take().is_some(), "missing slice queries");
    let r = &local;
    let e = r.edits.as_ref().context("missing mutable transfers")?;
    let [view, owner] = &checked.modules;
    let mut native = CLIENTS.to_owned();
    let mut verified = clients()?;
    let mut lifted = None;
    let (slice, annotated, array) = if together {
        let shape = r.borrowed.as_ref().context("missing sealed conversion")?;
        let group = shape.split(&view.projected, r)?;
        let base = subset(&view.projected, &r.slice_trait, &[&r.project, &e.slice], "[u8]")?;
        let mut annotated = r.view_clauses(&base, 1, &Default::default(), "octets")?;
        annotated.insert_str(
            annotated.find('\n').unwrap() + 1,
            "ghost { from Prim.Native.Nat use ℕ };\nghost { from std.List use List };\n",
        );
        let clients = |s: &str| {
            s.replace("mod fixed_view;", "pub use ext_slice::__BaldBorrowedText;")
                .replace("    use fixed_view::ByteSlice as _;", "")
                .replace("array.to_str_unchecked()", "<&[u8;N] as __BaldBorrowedText>::to_str_unchecked(array)")
        };
        native = clients(&native);
        verified = clients(&verified);
        lifted = Some(shape);
        (base + &group.extension, annotated + &group.dialect, None)
    } else {
        let slice = subset(&view.projected, &r.slice_trait, &[&r.project, &e.slice, &r.unchecked], "[u8]")?;
        let array = subset(&view.projected, &r.slice_trait, &[&r.project, &r.unchecked], "[u8; N]")?;
        let annotated = r.view_clauses(&slice, 2, &Default::default(), "octets")?;
        (slice, annotated, Some(array))
    };
    let mut methods: Vec<&str> = vec![&r.borrow, &e.vector, &r.take, &r.cast, &e.push, &e.pop];
    if let Some(gap) = &r.insertion {
        methods.push(&gap.method);
    }
    let mut vector = subset(&owner.projected, &r.vec_trait, &methods, "Vec<u8>")?;
    // Use the pre-projection method, including both pointer operations
    // and set_len, for the Rust side of the strict comparison.
    let reference = if insert {
        vector.push_str("\nuse core::ptr;\nmod rattle_byte_gap;\n");
        subset(&owner.before, &r.vec_trait, &methods, "Vec<u8>")? + "\nuse core::ptr;\n"
    } else {
        vector.clone()
    };
    let p = Package { src: tmp.join("src"), edition: "2021".to_owned(), ..Default::default() };
    fs::create_dir(&p.src)?;
    fs::write(p.src.join("lib.rs"), native)?;
    fs::write(p.src.join(&view.file), &slice)?;
    if let Some(array) = &array {
        fs::write(p.src.join("fixed_view.rs"), array)?;
    }
    fs::write(p.src.join(&owner.file), &reference)?;
    let (label, _) = emit::generate(root, "octets", &p, &BTreeMap::new(), resolver)?;
    let base = root.join(label.trim_start_matches("//"));
    let stage = tempfile::tempdir_in(root)?;
    fs::copy(base.join("BUILD.bazel"), stage.path().join("BUILD.bazel"))?;
    let src = stage.path().join("src");
    fs::create_dir(&src)?;
    if let Some(gap) = &r.insertion {
        let lib = byte_machine::operations::publish(root, stage.path())?;
        let file = stage.path().join("BUILD.bazel");
        let rules = fs::read_to_string(&file)?;
        ensure!(rules.matches("deps = [\"//library/std\"").count() == 1, "missing test support location");
        fs::write(file, rules.replacen("deps = [", &format!("deps = [\"{lib}\","), 1))?;
        fs::write(src.join(&owner.file), &reference)?;
        gap.stage(&src, r, true)?;
        fs::remove_file(src.join(&owner.file))?;
    }
    fs::write(src.join("lib.rt"), verified)?;
    if let Some(array) = &array {
        fs::write(src.join("fixed_view.rt"), arrays::clauses(r, array)?)?;
    }
    fs::write(src.join(&view.file).with_extension("rt"), annotated)?;
    fs::write(src.join(&owner.file).with_extension("rt"), r.owner_clauses(&vector, &Default::default())?)?;
    let proofs = stage.path().join("proofs");
    fs::create_dir(&proofs)?;
    fs::create_dir(stage.path().join("specs"))?;
    fs::write(proofs.join("ByteText.antt"), proof(r, lifted)?)?;
    if let Some(gap) = &r.insertion {
        gap.publish(&proofs, r, "octets")?;
    }
    if !together {
        fs::write(proofs.join("Arrays.antt"), include_str!("Arrays.antt"))?;
    }
    fs::write(proofs.join("Clients.antt"), include_str!("Clients.antt"))?;
    crate::contracts::index(stage.path(), "octets")?;
    Ok((p, emit::publish(root, "octets", stage)?))
}

#[test]
#[ignore = "strict stock verdict for selected byte transfers and guarded callers"]
fn strict_transfers() -> Result<()> {
    compare(false)
}

#[test]
#[ignore = "require both sealed receiver implementations and the original unsafe default under one contract"]
fn strict_borrowed_receivers() -> Result<()> {
    compare(true)
}
fn compare(together: bool) -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = Graph::new();
    let resolver = Resolver::new(&g)?;
    let (p, label) = isolate(&root, tmp.path(), &resolver, together, false)?;
    let driver = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_valid_text.rs");
    eprintln!("strict transfer library {label}");
    crate::compare::run_units(
        &root,
        &[("octets".into(), &p, &label)],
        &driver,
        Default::default(),
        tmp.path(),
        &resolver,
    )?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing transfer driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == 65793
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict byte transfer verdict"
    );
    eprintln!("strict transfer verdict {client}");
    Ok(())
}

// Never execute these clients. They type-check in Rust, but proving safety
// for a proper subslice cannot license converting the entire allocation.
#[test]
#[ignore = "stock proofs must reject validation of a different range"]
fn reject_partial_validation() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = Graph::new();
    let resolver = Resolver::new(&g)?;
    let (_, label) = isolate(&root, tmp.path(), &resolver, true, false)?;
    let clients = include_str!("Clients.antt");
    for (guard, short, obligation) in [
        ("from_utf8(bytes)", "from_utf8(&bytes[..0])", "read-to_str_unchecked-requires"),
        ("from_utf8(&bytes)", "from_utf8(&bytes[..0])", "take-into_string_unchecked-requires"),
        ("from_utf8(array)", "from_utf8(&array[..0])", "fixed-to_str_unchecked-requires"),
    ] {
        let log = byte_machine::tests::reject_edit(&root, &label, "src/lib.rt", guard, short)?;
        let expected = format!("pub {obligation} ");
        let failure = log
            .lines()
            .filter_map(|line| {
                let (_, rest) = line.split_once("/proofs/Clients.antt:")?;
                rest.split_once(':')?.0.parse::<usize>().ok()
            })
            .any(|n| {
                clients
                    .lines()
                    .take(n)
                    .filter(|l| l.starts_with("pub "))
                    .last()
                    .is_some_and(|l| l.starts_with(&expected))
            });
        ensure!(
            failure && log.contains("k.checked_subslice.result.now") && log.lines().any(|l| l == "found 1 error"),
            "incorrect {obligation} failure: {log}"
        );
    }
    let bad =
        byte_machine::tests::reject_edit(&root, &label, "src/lib.rt", "bytes.push_byte(byte)", "bytes.push_byte(0)")?;
    ensure!(
        bad.contains("/proofs/Clients.antt:")
            && bad.contains("k.args.byte")
            && bad.lines().any(|l| l == "found 1 error"),
        "incorrect round trip failure: {bad}"
    );
    Ok(())
}
