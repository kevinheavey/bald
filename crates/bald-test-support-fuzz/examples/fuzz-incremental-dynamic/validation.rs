//! Replay actual prefixes from the dynamic campaign. Freeze the compiler
//! availability bit as well as the seed. Stop each prefix before any
//! interrupted link. Lean compares each link and each scratch link.
use super::{Image, Program, Shape, behaviour, build, check, link, link_command, provider, retains_layout};
use anyhow::{Context, Result, bail, ensure};
use bald_test_support_fuzz::{Case, Rng};
use bald_test_support_incremental::lean;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs;
use std::path::Path;

const PREFIXES: &[(u64, &[&str])] = &[
    (6210, &["constant+add_call", "add_call+binding", "add_tls_use+binding", "tls_init+skip", "add_import"]),
    (19721, &["tls_size", "tls_size", "add_import", "constant"]),
    (
        20277,
        &["drop_call+add_tls_use", "add_import+tls_size", "add_tls_use+add_tls_use", "add_tls_use+skip", "add_tls_use"],
    ),
    (29835, &["add_call+add_tls_use", "drop_tls", "add_tls+add_import", "add_tls_use+add_tls", "add_call+constant"]),
    (29667, &["body", "drop_call", "add_import"]),
    (184131, &["drop_call", "add_import+add_func", "add_import", "add_func+body"]),
    (184449, &["body", "add_func+add_import", "drop_call", "body+skip"]),
    (218707, &["skip+constant", "drop_call", "add_import+skip", "skip+drop_func"]),
    (249660, &["add_import", "skip+constant", "skip+body", "constant", "body+add_call"]),
    (351163, &["constant", "body", "body", "constant", "add_root+add_import"]),
    (1406606, &["add_func", "constant+drop_call", "drop_func", "drop_call"]),
    (1550462, &["body+drop_call", "body", "constant+constant", "body", "skip+drop_root"]),
    (1595132, &["add_call", "constant", "add_import+add_func", "add_call+drop_func", "add_call+constant"]),
    (2066336, &["binding+body", "constant", "skip+add_call", "body"]),
    (49454, &["drop_call", "add_func", "body+add_tls_use", "add_import", "skip+add_call"]),
    (51988, &["skip+add_pointer", "add_table_use", "add_import+skip", "skip+body"]),
    (62108, &["add_pointer+add_pointer", "add_import", "body+add_call", "constant", "skip+add_func"]),
    (92889, &["add_import+add_call", "drop_call", "add_pointer", "add_call", "add_pointer"]),
    (94653, &["add_import", "skip+add_pointer", "body"]),
    (145441, &["add_import", "binding", "add_pointer+skip", "drop_call"]),
    (63036, &["add_import", "constant", "body", "body+skip"]),
    (70003, &["constant+constant", "add_import", "body", "constant"]),
    (435882, &["add_import", "binding", "add_call", "constant"]),
    (101869, &["add_func", "skip+drop_func", "drop_call", "add_import+add_call"]),
    (150970, &["add_import", "body", "binding"]),
    (282935, &["add_import+add_call", "body", "drop_call"]),
    (301292, &["drop_func", "add_func", "constant", "add_import+constant"]),
    (365516, &["constant", "drop_root", "add_import"]),
    (41753, &["add_import", "skip+add_root", "drop_call+add_root", "add_call"]),
    (202548, &["add_import", "body+body", "add_call+skip", "body"]),
    (256557, &["constant+add_call", "add_import", "body+constant", "add_call"]),
    (490868, &["body", "skip+add_import", "add_import+skip", "drop_import+skip"]),
];

fn sequence(seed: u64, edits: &[&str], mut visit: impl FnMut(usize, &Program, &Shape) -> Result<()>) -> Result<()> {
    let mut rng = Rng::new(seed);
    let mut p = Program::generate(&mut rng);
    let shape = Shape::draw(&mut rng, true);
    // No reordering, dropping flags or adjusting compilation. The fixed
    // -ll before the direct objects is unconditional, even without imports.
    assert_eq!(shape.archived, matches!(seed, 351163 | 1406606 | 1550462 | 1595132 | 2066336));
    assert_eq!(shape.thin, matches!(seed, 1406606 | 1595132 | 2066336));
    let flags = shape.options.strip_prefix(&["--incremental"]).expect("explicit incremental mode");
    let flags = flags.strip_prefix(&["--gc-sections"]).unwrap_or(flags);
    let flags = flags.strip_prefix(&["-z", "pack-relative-relocs"]).unwrap_or(flags);
    let flags = flags.strip_prefix(&["-z", "now"]).unwrap_or(flags);
    assert!(flags.is_empty() || flags == ["--hash-style=gnu"]);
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
    for &(seed, edits) in PREFIXES {
        sequence(seed, edits, |_, _, _| Ok(()))?;
    }
    Ok(())
}

/// Every kind of damage below. Each has to be rejected in one of the replays at least.
const KINDS: [&str; 6] = [
    "TLS offset in the code",
    "entry address",
    "initial TLS value",
    "jump",
    "retired function",
    "size of the TLS block",
];

/// What happened in the replays, so that none of it is missing from all of them.
#[derive(Default)]
struct Seen {
    routes: BTreeSet<&'static str>,
    /// Kinds of wrong images that were rejected.
    rejected: BTreeSet<&'static str>,
    stale: usize,
}

fn replay(linker: &Path, seed: u64, edits: &[&str], seen: &mut Seen) -> Result<()> {
    let td = tempfile::tempdir()?;
    let c = Case::native_replay(td.path().to_owned(), linker.to_owned(), seed);
    provider(&c)?;
    let dso = fs::read(c.dir.join("libl.so"))?;
    let mut sources = BTreeMap::new();
    // The image and inputs of the previous step.
    let mut previous: Option<(Vec<u8>, BTreeMap<String, Vec<u8>>)> = None;
    let mut layout = false;
    sequence(seed, edits, |step, p, shape| {
        let inputs = build(&c, shape, p, (&mut sources, step))?;
        let route = link(&c, shape, &inputs)?.context("both links failed")?;
        layout = retains_layout(route, layout);
        seen.routes.insert(route);
        ensure!(fs::read(c.dir.join("libl.so"))? == dso, "provider changed");
        let command = link_command(&c, shape, &inputs, "out", true);
        // No library defines this function. Bald relaxes all calls of it away.
        let extra = [OsStr::new("--ignore-unresolved-symbol=__tls_get_addr")];
        let wrong = |file: &str| lean::compare(&c.dir, file, extra.into_iter().chain(command.get_args()));
        for file in ["out", "scratch.bin"] {
            if let Some(why) = wrong(file)? {
                bail!("seed {seed} step {step} {route}, {file}: {why}");
            }
        }
        // Neither link may agree with another version of an input.
        let other_input = |name: &str, data: &[u8], reason: &str| -> Result<()> {
            let path = c.dir.join(name);
            let good = fs::read(&path)?;
            fs::write(&path, data)?;
            for file in ["out", "scratch.bin"] {
                let why = wrong(file)?;
                ensure!(why.as_ref().is_some_and(|why| why.contains(reason)), "{file} with another {name}: {why:?}");
            }
            Ok(fs::write(&path, good)?)
        };
        let current = fs::read(c.dir.join("out"))?;
        // Often, the program never gets to the changed part. An accepted image has to act like a fresh one.
        let rejects = |what: &str, image: &[u8]| -> Result<bool> {
            let file = c.dir.join("other");
            fs::copy(c.dir.join("out"), &file)?;
            fs::write(&file, image)?;
            let accepted = wrong("other")?.is_none();
            if accepted {
                ensure!(
                    behaviour(&c, "other")? == behaviour(&c, "scratch.bin")?,
                    "seed {seed} step {step}: accepted a wrong {what}"
                );
            }
            Ok(!accepted)
        };
        let mut damage = |what: &'static str, change: &dyn Fn(&mut Vec<u8>)| -> Result<()> {
            let mut bad = current.clone();
            change(&mut bad);
            if rejects(what, &bad)? {
                seen.rejected.insert(what);
            }
            Ok(())
        };
        if (seed, step) == (1595132, 2) {
            // u1's constant changed without changing the thin archive.
            other_input("u1.o", &previous.as_ref().unwrap().1["u1.o"], "changed")?;
        }
        if step == 3 && matches!(seed, 184131 | 218707) {
            // The new import is in a discarded function. Set only SHF_GNU_RETAIN
            // to make its omission an error in both the relink and the scratch link.
            let (unit, name) = if seed == 184131 { ("u1.o", "f7") } else { ("u0.o", "f1") };
            let obj = Image::read(&c.dir.join(unit));
            let section = format!(".text.{name}");
            let index = obj.sections.iter().position(|s| s.name == section).context("missing function section")?;
            let mut retained = fs::read(c.dir.join(unit))?;
            let table = u64::from_le_bytes(retained[40..48].try_into().unwrap()) as usize;
            retained[table + 64 * index + 10] |= 0x20;
            other_input(unit, &retained, &section)?;
        }
        let image = Image::read(&c.dir.join("out"));
        if let Some(tls) = image.segments.iter().position(|p| p.kind == 7) {
            damage("size of the TLS block", &|bad| bad[64 + tls * 56 + 40] ^= 64)?;
            if let Some(data) = image.sections.iter().find(|s| s.name == ".tdata") {
                damage("initial TLS value", &|bad| bad[data.offset as usize] ^= 1)?;
            }
            let text = image.expect(".text");
            let code = &current[text.offset as usize..(text.offset + text.size) as usize];
            // mov %fs:0,%rax and what follows it
            if let Some(pc) = code.windows(9).position(|w| w == [0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0]) {
                damage("TLS offset in the code", &|bad| bad[text.offset as usize + pc + 12] ^= 1)?;
            }
        }
        if layout && (seed, step) == (365516, 2) {
            // Moving _start can preserve e_entry through a jump, but not an address inside it.
            damage("entry address", &|bad| bad[24] ^= 1)?;
        }
        // The relinked caller in this history still goes through the jump at the function's old place.
        if layout && seed == 63036 && step >= 3 {
            let pc = image.expect(".text").offset as usize;
            let jump = if current[pc..].starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) { pc + 4 } else { pc };
            assert_eq!(current[jump], 0xe9);
            damage("jump", &|bad| bad[jump + 1] ^= 1)?;
            damage("retired function", &|bad| bad[pc..jump + 5].fill(0xcc))?;
        }
        if let Some((old, _)) = &previous {
            seen.stale += usize::from(rejects("image from before the edit", old)?);
        }
        let mut files = BTreeMap::new();
        for name in (0..p.units()).map(|i| format!("u{i}.o")) {
            let data = fs::read(c.dir.join(&name))?;
            files.insert(name, data);
        }
        previous = Some((current.clone(), files));
        ensure!(check(&c, shape, p, layout)?, "unusable scratch result");
        eprintln!("compared seed {seed}, step {step}, {route}");
        Ok(())
    })
}

#[test]
#[ignore = "requires Bald, LinkReferenceCompare, GCC, clang and an executable temporary filesystem"]
fn validate_generated_dynamic_edits() -> Result<()> {
    let linker = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").context("set BALD_INTERNAL_TEST_GC_LINKER")?;
    let linker = fs::canonicalize(linker)?;
    let mut seen = Seen::default();
    for &(seed, edits) in PREFIXES {
        replay(&linker, seed, edits, &mut seen)?;
    }
    ensure!(seen.routes.is_superset(&["full", "patch", "replace"].into()), "missing routes: {:?}", seen.routes);
    ensure!(seen.rejected == KINDS.into(), "missing rejections: {:?}", seen.rejected);
    // Just over half of the edits change code or data that the program uses.
    ensure!(seen.stale >= 80, "only {} old images were wrong", seen.stale);
    Ok(())
}
