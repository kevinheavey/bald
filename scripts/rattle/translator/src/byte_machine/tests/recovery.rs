//! A strict, *separate* verdict for slow validation and the recovery
//! helper. Export the selected nested functions in a test-only crate.
//! Neither crate under comparison presents these as the public validator.
//! The full-package checker still sees the optimized scanner and its goal.
use super::*;
use syn::{ItemFn, Stmt};

fn parts(text: &str, rendered: Option<&str>) -> Result<String> {
    let outer = syn::parse_str::<ItemFn>(text)?;
    let mut pieces = String::new();
    let mut seen = 0;
    for stmt in &outer.block.stmts {
        let Stmt::Item(Item::Fn(f)) = stmt else { continue };
        let publish = match f.sig.ident.to_string().as_str() {
            "slow" | "find_valid_up_to" => true,
            "step" if rendered.is_none() => false,
            "fast" => continue,
            _ => anyhow::bail!("unexpected nested validator"),
        };
        let part = f.span().byte_range();
        let mut extracted = if let Some(code) = rendered {
            // Find the *whole* body and its exact header, with only the
            // generated postcondition in between. No body rewriting.
            let body = f.block.span().byte_range();
            let before = &text[part.start..body.start];
            let after = &text[body];
            let start = code.find(before).context("missing loop header")?;
            let end = code.find(after).context("missing loop body")? + after.len();
            ensure!(
                start < end && code.matches(before).count() == 1 && code.matches(after).count() == 1,
                "ambiguous validation item"
            );
            code[start..end].to_owned()
        } else {
            text[part.clone()].to_owned()
        };
        if publish {
            extracted.insert_str(f.sig.fn_token.span.byte_range().start - part.start, "pub ");
        }
        pieces.push_str(&extracted);
        pieces.push('\n');
        seen += 1;
    }
    ensure!(seen == if rendered.is_none() { 3 } else { 2 }, "missing recovery functions");
    Ok(pieces)
}

fn scope_proofs(stage: &Path) -> Result<()> {
    let nested = "utf8-rattle_byte_machine-validate-block-1-";
    let root = "utf8-rattle_byte_machine-";
    let inv = stage.join("proofs/Invariants.antt");
    let full = fs::read_to_string(&inv)?;
    let fast = format!("{nested}fast");
    let mut selected = String::new();
    for line in full.lines() {
        if !line.contains(&fast) && !line.ends_with(" use Advanced") {
            selected.push_str(line);
            selected.push('\n');
        }
    }
    fs::write(inv, selected.replace(nested, root))?;
    // Keep the general skip lemma in the strict proof, even though this
    // crate does not contain the optimized loop or the scanner.
    let path = stage.join("proofs/ByteSkip.antt");
    let skip = fs::read_to_string(&path)?;
    let (lemma, _) = skip.split_once(&format!("\npub {nested}fast")).context("missing skip proof")?;
    let lemma = lemma.lines().filter(|l| !l.contains(nested)).collect::<Vec<_>>().join("\n");
    ensure!(lemma.contains("pub skip :"), "missing skip lemma");
    fs::write(path, lemma)?;
    let path = stage.join("proofs/ByteBounds.antt");
    let full = fs::read_to_string(&path)?;
    // The checked proof for the isolated functions is from the same
    // generation. Remove the separate goals for the enclosing routine.
    let declarations = full.find("    utf8-rattle_byte_machine-validate-returns-goal").context("missing outer goal")?;
    let end = full[..declarations].rfind("from Rattle.octets.crate.needs use").context("missing imports")?;
    let start = full.find("abbrev bounded").context("missing bounds proof")?;
    let until = full.find("pub utf8-rattle_byte_machine-validate-returns ").context("missing fast path")?;
    ensure!(end < start && start < until, "unexpected proof order");
    let selected = format!("{}\n{}", &full[..end], &full[start..until]);
    fs::write(path, selected.replace(nested, root))?;
    Ok(())
}

fn isolate(root: &Path, tmp: &Path, resolver: &Resolver<'_>) -> Result<(Package, String)> {
    let p = validation_cases::validation(tmp)?;
    let rows = resolver.discover_mode("octets", &p, &p.src, false)?;
    let plan = super::super::check(&p.src, "octets", &p, resolver, &rows)?.context("missing byte automaton")?;
    ensure!(
        plan.language.is_some() && plan.casts.as_ref().is_some_and(|c| c.summary().is_empty()),
        "expected validation and error accessors without conversion clients"
    );
    let lookup = plan.validator.context("missing lookup")?;
    let (label, _) = emit::generate(root, "octets", &p, &BTreeMap::new(), resolver)?;
    let stage = tempfile::tempdir_in(root)?;
    let full = root.join(label.trim_start_matches("//"));
    for dir in ["src", "proofs", "specs"] {
        emit::copy(&full.join(dir), &stage.path().join(dir))?;
    }
    // Ask the translator for the same target's scalar-only build
    // description. No scan module or vector dependency in this fixture.
    let base = tempfile::tempdir()?;
    let (label, _) = emit::generate(root, "octets", &locked(base.path())?, &BTreeMap::new(), resolver)?;
    let scalar = root.join(label.trim_start_matches("//"));
    for file in ["BUILD.bazel", "contract-env.json"] {
        fs::copy(scalar.join(file), stage.path().join(file))?;
    }
    let src = stage.path().join("src");
    fs::remove_file(src.join("ascii/rattle_byte_scan.rt"))?;
    let rt = src.join("utf8/rattle_byte_machine.rt");
    let text = fs::read_to_string(&rt)?;
    let (decoder, _) = text.split_once("pub fn validate(").context("missing validator")?;
    let routines = parts(&plan.language.context("missing validation")?.rust, Some(&text))?;
    let accessors = &text[text.rfind("impl Utf8Error {").context("missing validation error projections")?..];
    ensure!(accessors.matches("ensures { result ≡ self.now.").count() == 2, "missing accessor contract");
    fs::write(rt, format!("{}{routines}{accessors}", decoder.replace("use super::ascii;\n", "")))?;
    scope_proofs(stage.path())?;
    let scope = "mod utf8;\npub use utf8::{slow,find_valid_up_to,Utf8Error,decode,decode_step,decode_lossy};\n";
    for dir in [&src, &p.src] {
        fs::write(dir.join("lib.rs"), scope)?;
        fs::remove_file(dir.join("ascii.rs"))?;
        let path = dir.join("utf8.rs");
        let text = fs::read_to_string(&path)?.replace("use crate::ascii;\n", "");
        let subset = if dir == &src {
            text.replace(
                "pub use self::rattle_byte_machine::validate;",
                "pub use self::rattle_byte_machine::{slow,find_valid_up_to};",
            )
        } else {
            ensure!(text.contains(&lookup.original), "missing Rust reference");
            text.replace(&lookup.original, &parts(&lookup.original, None)?)
        };
        fs::write(path, subset)?;
    }
    Ok((p, emit::publish(root, "octets", stage)?))
}

#[test]
#[ignore = "strict stock proof and differential execution for selected scalar validation and recovery"]
fn strict_prefixes() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let resolver = Resolver::new(&g)?;
    let (p, label) = isolate(&root, tmp.path(), &resolver)?;
    let driver = Path::new(env!("CARGO_MANIFEST_DIR")).join("fixtures/byte_validation.rs");
    eprintln!("strict byte validation library {label}");
    crate::compare::run_units(
        &root,
        &[("octets".into(), &p, &label)],
        &driver,
        Default::default(),
        tmp.path(),
        &resolver,
    )?;
    let report: Value = serde_json::from_slice(&fs::read(tmp.path().join("comparison.json"))?)?;
    let client = report["client_label"].as_str().context("missing validation driver")?;
    let exe = root.join("bazel-bin").join(client.trim_start_matches("//")).join("driver_compare");
    ensure!(
        report["matched"] == true
            && report["runs"]["rattle"][0]["stdout"]["newlines"] == 68483
            && !exe.with_extension("unproved").try_exists()?
            && report["executables"]["rattle"]["sha256"] == crate::reports::digest(&exe.with_extension("verdict"))?,
        "missing strict validation verdict"
    );
    eprintln!("strict byte validation verdict {client}");
    Ok(())
}

#[test]
#[ignore = "stock proof must reject incorrect offsets, error lengths, classifier masks and false rejections"]
fn reject_incorrect_offsets() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let (root, _) = crate::staging::workspace()?;
    let g = graph::Graph::new();
    let resolver = Resolver::new(&g)?;
    let (_, label) = isolate(&root, tmp.path(), &resolver)?;
    let proof = fs::read_to_string(root.join(label.trim_start_matches("//")).join("proofs/ByteBounds.antt"))?;
    for (from, to, goal) in [
        ("err.valid_up_to += backup;", "err.valid_up_to += backup + 1;", "find_valid_up_to-returns"),
        ("rejected_at.saturating_add(1)", "rejected_at.saturating_add(2)", "find_valid_up_to-returns"),
        ("valid_up_to = i + 1;", "valid_up_to = i + 2;", "slow-loop-i-preserved"),
        ("1usize.max(i - valid_up_to)", "2usize.max(i - valid_up_to)", "slow-returns-then-state-eq0-clause-accurate"),
        ("error_len: None", "error_len: Some(1)", "slow-returns-clause-accurate"),
        ("0b1100_0000) !=", "0b0100_0000) !=", "is_leading_or_invalid_utf8_byte-returns"),
    ] {
        let log = reject_edit(&root, &label, "src/utf8/rattle_byte_machine.rt", from, to)?;
        // Type mismatches often report the proof line without naming
        // the declaration. Require a diagnostic in the expected goal.
        let expected = format!("pub utf8-rattle_byte_machine-{goal} ");
        let in_goal = log
            .lines()
            .filter_map(|line| {
                let (_, rest) = line.split_once("/proofs/ByteBounds.antt:")?;
                rest.split_once(':')?.0.parse::<usize>().ok()
            })
            .any(|n| {
                proof.lines().take(n).filter(|l| l.starts_with("pub ")).last().is_some_and(|s| s.starts_with(&expected))
            });
        ensure!(in_goal, "wrong failure for {goal}: {log}");
    }
    let log = reject_edit(
        &root,
        &label,
        "src/utf8/rattle_byte_machine.rt",
        "\n        self.error_len\n",
        "\n        None\n",
    )?;
    ensure!(
        log.contains("/proofs/ByteCasts.antt:") && log.contains("impl-Utf8Error-error_len-returns k = refl"),
        "unchecked error accessor: {log}"
    );
    // Reject ordinary ASCII. No bogus scalar can escape this transition,
    // so a check limited to the successful path would miss the defect.
    let log = reject_edit(&root, &label, "src/utf8.rs", "12, 0, 24, 36, 60, 96, 84,", "0, 0, 24, 36, 60, 96, 84,")?;
    ensure!(
        log.contains("/proofs/ByteFault.antt:") && log.contains("of_all_below 256 verify refl"),
        "missing rejection check: {log}"
    );
    Ok(())
}
