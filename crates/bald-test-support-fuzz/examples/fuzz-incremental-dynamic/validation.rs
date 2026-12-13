//! Replay actual prefixes from the dynamic campaign. Freeze the compiler
//! availability bit as well as the seed. Stop each prefix before any
//! interrupted link or re-placement. Check each scratch link separately.
use super::{LOADER, Program, Shape, build, check, link, provider};
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng};
use bald_validate::{Error, Options, validate_client_with_layout};
use bald_validate_client::{Dependency, Request};
use bald_validate_dynsym::HashStyle;
use bald_validate_invocation::Driver;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const PREFIXES: &[(u64, &[&str], &[usize])] = &[
    (41753, &["add_import", "skip+add_root", "drop_call+add_root", "add_call"], &[0, 1, 1, 1, 1]),
    (202548, &["add_import", "body+body", "add_call+skip", "body"], &[0, 1, 1, 1, 1]),
    (256557, &["constant+add_call", "add_import", "body+constant", "add_call"], &[0, 0, 1, 1, 1]),
    (490868, &["body", "skip+add_import", "add_import+skip", "drop_import+skip"], &[0, 0, 1, 2, 1]),
];

fn sequence(seed: u64, edits: &[&str], mut visit: impl FnMut(usize, &Program, &Shape) -> Result<()>) -> Result<()> {
    let mut rng = Rng::new(seed);
    let mut p = Program::generate(&mut rng);
    let shape = Shape::draw(&mut rng, true);
    // No reordering, dropping flags or adjusting compilation. The fixed
    // -ll before the direct objects is unconditional, even without imports.
    assert!(!shape.archived && matches!(shape.options.as_slice(), ["--incremental"] | ["--incremental", "-z", "now"]));
    let mut steps = std::iter::once("cold").chain(edits.iter().copied());
    let mut next = |n, edit: &str, p: &Program| {
        assert_eq!(steps.next(), Some(edit), "seed {seed}, step {n}");
        visit(n, p, &shape)
    };
    next(0, "cold", &p)?;
    let mut n = 0;
    for _ in 1..=rng.int(5, 13) {
        let batch: Vec<_> = (0..rng.choice(&[1, 1, 2])).map(|_| p.edit(&mut rng)).collect();
        if batch.iter().all(|edit| *edit == "skip") {
            continue;
        }
        assert!(!rng.chance(0.2), "interruption in seed {seed}");
        n += 1;
        next(n, &batch.join("+"), &p)?;
        if n == edits.len() {
            return Ok(());
        }
    }
    anyhow::bail!("short prefix for seed {seed}")
}

#[test]
fn saved_dynamic_edits_still_match() -> Result<()> {
    for &(seed, edits, counts) in PREFIXES {
        assert_eq!(edits.len() + 1, counts.len());
        sequence(seed, edits, |_, _, _| Ok(()))?;
    }
    Ok(())
}

fn replay(linker: &Path, seed: u64, edits: &[&str], counts: &[usize]) -> Result<bool> {
    let td = tempfile::tempdir()?;
    let c = Case::native_replay(td.path().to_owned(), linker.to_owned(), seed);
    provider(&c)?;
    let dso = fs::read(c.dir.join("libl.so"))?;
    let library = bald_validate_provider::read(&dso).map_err(|why| anyhow::anyhow!("{why}"))?;
    let deps = [Dependency { library: &library, as_needed: false }];
    let mut sources = BTreeMap::new();
    let mut previous: Option<Vec<u8>> = None;
    let mut patched = false;
    sequence(seed, edits, |step, p, shape| {
        let inputs = build(&c, shape, p, (&mut sources, step))?;
        let objects = inputs.iter().map(|name| fs::read(c.dir.join(name))).collect::<std::io::Result<Vec<_>>>()?;
        let bytes: Vec<_> = objects.iter().map(Vec::as_slice).collect();
        let route = link(&c, shape, &inputs)?.context("both links failed")?;
        ensure!(matches!(route, "full" | "null" | "patch"), "unexpected {route} for seed {seed} step {step}");
        patched |= route == "patch";
        ensure!(fs::read(c.dir.join("libl.so"))? == dso, "provider changed");
        let req = Request {
            libraries: &deps,
            interpreter: Some(LOADER.as_bytes()),
            search: None,
            hashes: HashStyle::Both,
            now: shape.options.contains(&"now"),
        };
        let opts = Options { driver: Some(Driver::Lld), reserved: true, ..Options::default() };
        let validate = |image: &[u8]| {
            validate_client_with_layout(&bytes, image, req, &opts)
                .map(|(cov, client)| (cov.dynamic_fields, client.imports().len(), client.needed().to_vec()))
        };
        let current = fs::read(c.dir.join("out"))?;
        let scratch = fs::read(c.dir.join("scratch.bin"))?;
        for image in [&current, &scratch] {
            let got = validate(image).with_context(|| format!("seed {seed} step {step} {route}"))?;
            assert_eq!(got, (counts[step], counts[step], vec![0]));
        }
        if let Some(old) = previous.replace(current) {
            let result = validate(&old);
            ensure!(matches!(result, Err(Error::Contradiction(_))), "stale seed {seed} stage {step}: {result:?}");
        }
        ensure!(check(&c, shape, p, false)?, "unusable scratch result");
        eprintln!("validated seed {seed}, step {step}, {route}, {} imports", counts[step]);
        Ok(())
    })?;
    Ok(patched)
}

#[test]
#[ignore = "requires Bald, GCC, clang and an executable temporary filesystem"]
fn validate_generated_dynamic_edits() -> Result<()> {
    let linker = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").context("set BALD_INTERNAL_TEST_GC_LINKER")?;
    let linker = fs::canonicalize(linker)?;
    let mut patched = false;
    for &(seed, edits, counts) in PREFIXES {
        patched |= replay(&linker, seed, edits, counts)?;
    }
    ensure!(patched, "no patch relink in saved dynamic histories");
    Ok(())
}
