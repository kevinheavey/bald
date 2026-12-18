//! Replay actual prefixes from the dynamic campaign. Freeze the compiler
//! availability bit as well as the seed. Stop each prefix before any
//! interrupted link. Check each scratch link separately.
use super::{Image, LOADER, Program, Shape, build, check, link, provider, retains_layout};
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng};
use bald_validate::{Error, Options, validate_client_history};
use bald_validate_client::{Dependency, Request};
use bald_validate_dynsym::HashStyle;
use bald_validate_invocation::{Driver, Invocation, capture, select_dynamic};
use bald_validate_pie::Mode;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

const PREFIXES: &[(u64, &[&str], &[usize])] = &[
    (
        6210,
        &["constant+add_call", "add_call+binding", "add_tls_use+binding", "tls_init+skip", "add_import"],
        &[0, 0, 0, 0, 0, 1],
    ),
    (19721, &["tls_size", "tls_size", "add_import", "constant"], &[0, 0, 0, 1, 1]),
    (
        20277,
        &["drop_call+add_tls_use", "add_import+tls_size", "add_tls_use+add_tls_use", "add_tls_use+skip", "add_tls_use"],
        &[0, 0, 1, 1, 1, 1],
    ),
    (
        29835,
        &["add_call+add_tls_use", "drop_tls", "add_tls+add_import", "add_tls_use+add_tls", "add_call+constant"],
        &[0, 0, 0, 1, 1, 1],
    ),
    (29667, &["body", "drop_call", "add_import"], &[0, 0, 0, 1]),
    (184131, &["drop_call", "add_import+add_func", "add_import", "add_func+body"], &[0, 0, 1, 1, 1]),
    (184449, &["body", "add_func+add_import", "drop_call", "body+skip"], &[0, 0, 1, 1, 1]),
    (218707, &["skip+constant", "drop_call", "add_import+skip", "skip+drop_func"], &[0, 0, 0, 0, 0]),
    (249660, &["add_import", "skip+constant", "skip+body", "constant", "body+add_call"], &[0, 1, 1, 1, 1, 1]),
    (351163, &["constant", "body", "body", "constant", "add_root+add_import"], &[0, 0, 0, 0, 0, 1]),
    (1406606, &["add_func", "constant+drop_call", "drop_func", "drop_call"], &[0, 0, 0, 0, 0]),
    (1550462, &["body+drop_call", "body", "constant+constant", "body", "skip+drop_root"], &[0, 0, 0, 0, 0, 0]),
    (
        1595132,
        &["add_call", "constant", "add_import+add_func", "add_call+drop_func", "add_call+constant"],
        &[0, 0, 0, 1, 1, 1],
    ),
    (2066336, &["binding+body", "constant", "skip+add_call", "body"], &[0, 0, 0, 0, 0]),
    (49454, &["drop_call", "add_func", "body+add_tls_use", "add_import", "skip+add_call"], &[0, 0, 0, 0, 1, 1]),
    (51988, &["skip+add_pointer", "add_table_use", "add_import+skip", "skip+body"], &[0, 0, 0, 1, 1]),
    (
        62108,
        &["add_pointer+add_pointer", "add_import", "body+add_call", "constant", "skip+add_func"],
        &[0, 0, 1, 1, 1, 1],
    ),
    (92889, &["add_import+add_call", "drop_call", "add_pointer", "add_call", "add_pointer"], &[0, 1, 1, 1, 1, 1]),
    (94653, &["add_import", "skip+add_pointer", "body"], &[0, 1, 1, 1]),
    (145441, &["add_import", "binding", "add_pointer+skip", "drop_call"], &[0, 1, 1, 1, 1]),
    (63036, &["add_import", "constant", "body", "body+skip"], &[0, 1, 1, 1, 1]),
    (70003, &["constant+constant", "add_import", "body", "constant"], &[0, 0, 1, 1, 1]),
    (435882, &["add_import", "binding", "add_call", "constant"], &[0, 1, 1, 1, 1]),
    (101869, &["add_func", "skip+drop_func", "drop_call", "add_import+add_call"], &[0, 0, 0, 0, 1]),
    (150970, &["add_import", "body", "binding"], &[0, 1, 1, 1]),
    (282935, &["add_import+add_call", "body", "drop_call"], &[0, 1, 1, 1]),
    (301292, &["drop_func", "add_func", "constant", "add_import+constant"], &[0, 0, 0, 0, 1]),
    (365516, &["constant", "drop_root", "add_import"], &[0, 0, 0, 1]),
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
    for &(seed, edits, counts) in PREFIXES {
        assert_eq!(edits.len() + 1, counts.len());
        sequence(seed, edits, |_, _, _| Ok(()))?;
    }
    Ok(())
}

fn archive(c: &Case, shape: &Shape, inputs: &[String]) -> Result<Invocation> {
    let cmd = super::link_command(c, shape, inputs, "out", true);
    // The test binary uses the default Bald ELF personality, even when
    // the local build has been renamed.
    let argv: Vec<_> = std::iter::once("bald-elf".into()).chain(cmd.get_args().map(ToOwned::to_owned)).collect();
    let captured = capture(&c.dir, &argv)?;
    ensure!(captured.interpreter.as_deref() == Some(LOADER) && captured.pie && captured.incremental);
    ensure!(captured.entry.as_deref() == Some("_start") && captured.driver == Driver::Lld);
    ensure!(captured.inputs.last().is_some_and(|a| a.thin.is_empty() != shape.thin));
    Ok(captured)
}

fn selected(cmd: &Invocation, dso: &[u8]) -> Result<Vec<Vec<u8>>> {
    let result = select_dynamic(cmd).map_err(|why| anyhow::anyhow!("{why:?}"))?;
    ensure!(
        matches!(result.dsos.as_slice(), [provider] if !provider.state.as_needed && provider.bytes.as_ref() == dso)
    );
    Ok(result.objects.into_iter().map(<[u8]>::to_vec).collect())
}

fn replay(linker: &Path, seed: u64, edits: &[&str], counts: &[usize]) -> Result<(bool, bool)> {
    let td = tempfile::tempdir()?;
    let c = Case::native_replay(td.path().to_owned(), linker.to_owned(), seed);
    provider(&c)?;
    let dso = fs::read(c.dir.join("libl.so"))?;
    let library = bald_validate_provider::read(&dso).map_err(|why| anyhow::anyhow!("{why}"))?;
    let deps = [Dependency { library: &library, as_needed: false }];
    let mut sources = BTreeMap::new();
    let mut history: Vec<(Vec<u8>, Vec<Vec<u8>>)> = Vec::new();
    let mut layout = false;
    let mut patched = false;
    let mut replaced = false;
    sequence(seed, edits, |step, p, shape| {
        let inputs = build(&c, shape, p, (&mut sources, step))?;
        let archive = shape.archived.then(|| archive(&c, shape, &inputs)).transpose()?;
        let objects = if let Some(cmd) = &archive {
            let objects = selected(cmd, &dso)?;
            // Dropping the entry's call to f3 retires both the member
            // defining f3 and the one pulled transitively for f4.
            assert_eq!(objects.len(), if (seed, step) == (1550462, 5) { 2 } else { p.units() + 1 });
            objects
        } else {
            inputs.iter().map(|name| fs::read(c.dir.join(name))).collect::<std::io::Result<Vec<_>>>()?
        };
        let bytes: Vec<_> = objects.iter().map(Vec::as_slice).collect();
        let route = link(&c, shape, &inputs)?.context("both links failed")?;
        layout = retains_layout(route, layout);
        patched |= route == "patch";
        replaced |= route == "replace";
        ensure!(fs::read(c.dir.join("libl.so"))? == dso, "provider changed");
        let req = Request {
            libraries: &deps,
            interpreter: Some(LOADER.as_bytes()),
            search: None,
            hashes: if shape.options.contains(&"--hash-style=gnu") { HashStyle::Gnu } else { HashStyle::Both },
            now: shape.options.contains(&"now"),
            legacy_dtags: false,
        };
        let frames = !shape.flags.contains(&"-fno-asynchronous-unwind-tables");
        let packed = shape.options.contains(&"pack-relative-relocs");
        let opts = Options {
            driver: Some(Driver::Lld),
            gc_sections: shape.options.contains(&"--gc-sections"),
            reserved: !frames,
            replaced: frames,
            pie: Some(if packed { Mode::Relr } else { Mode::Rela }),
            ..Options::default()
        };
        let verify = |objects: &[&[u8]], image: &[u8], with_prior: bool| {
            let prior = history
                .iter()
                .filter(|_| with_prior && frames)
                .map(|(img, objs)| (img.as_slice(), objs.iter().map(Vec::as_slice).collect()));
            validate_client_history(prior, objects, image, req, &opts).map(|(cov, client)| {
                (cov.dynamic_fields, client.imports().len(), client.needed().to_vec(), cov.frames > 0)
            })
        };
        let validate = |image: &[u8], prior| verify(&bytes, image, prior);
        let current = fs::read(c.dir.join("out"))?;
        let scratch = fs::read(c.dir.join("scratch.bin"))?;
        for (image, prior) in [(&current, true), (&scratch, false)] {
            let got = validate(image, prior).with_context(|| format!("seed {seed} step {step} {route}"))?;
            // Fully relaxed GD pairs can leave an inert declaration.
            // One re-placement kept its prior declarations unchanged.
            let helper = matches!(seed, 6210 | 49454) && step >= 3
                || seed == 20277 && (step >= 2 || step == 1 && !prior)
                || seed == 29835 && (step >= 3 || step > 0 && !prior);
            assert_eq!(got, (counts[step] + p.pointers(), counts[step] + usize::from(helper), vec![0], frames));
        }
        if (seed, step) == (1595132, 2) {
            // u1's constant changed without changing the thin archive.
            // Swap in just the old external member. Selection still
            // succeeds but neither new image matches those bytes.
            let mut stale = archive.clone().context("missing archive")?;
            stale.inputs.last_mut().unwrap().thin[0] = history.last().unwrap().1[2].clone().into();
            let objs = selected(&stale, &dso)?;
            let changed: Vec<_> = objs.iter().map(Vec::as_slice).collect();
            for (image, prior) in [(&current, true), (&scratch, false)] {
                let result = verify(&changed, image, prior);
                ensure!(
                    matches!(&result, Err(Error::Contradiction(msg)) if msg.contains("unrelocated byte")),
                    "old thin member: {result:?}"
                );
            }
        }
        if step == 3 && matches!(seed, 184131 | 218707) {
            // The new import is in a discarded function. Set only SHF_GNU_RETAIN
            // to make its omission an error in both the relink and the scratch link.
            let (unit, name) = if seed == 184131 { (1, "f7") } else { (0, "f1") };
            let obj = Image::read(&c.dir.join(&inputs[unit]));
            let section = format!(".text.{name}");
            let index = obj.sections.iter().position(|s| s.name == section).context("missing function section")?;
            let mut retained = objects[unit].clone();
            let table = u64::from_le_bytes(retained[40..48].try_into().unwrap()) as usize;
            retained[table + 64 * index + 10] |= 0x20;
            let mut changed = bytes.clone();
            changed[unit] = &retained;
            for (image, prior) in [(&current, true), (&scratch, false)] {
                let result = verify(&changed, image, prior);
                ensure!(
                    matches!(&result,Err(Error::Contradiction(msg)) if msg.contains("missing live function") && msg.contains(name)),
                    "newly live {name}: {result:?}"
                );
            }
        }
        if (seed, step) == (29835, 2) {
            let image = Image::read(&c.dir.join("out"));
            let tls = image.expect(".tdata");
            let got = image.expect(".got");
            assert_eq!(route, "replace");
            assert_eq!(tls.addr, got.addr + got.size);
            assert!(got.size < 16384);
            ensure!(matches!(validate(&current,false),Err(Error::Unsupported(msg)) if msg.contains("prior")));
            let load = image.segments.iter().find(|p| p.kind == 0x6474_e552).context("no RELRO")?;
            let shoff = u64::from_le_bytes(current[40..48].try_into().unwrap());
            let header = |name| shoff + 64 * image.sections.iter().position(|s| s.name == name).unwrap() as u64;
            for (at, bit, reason) in [
                (load.offset, 1, "outside moved TLS template"),
                (tls.offset + tls.size, 1, "outside moved TLS template"),
                (tls.offset, 1, "unrelocated byte"),
                (header(".got") + 32, 8, "invalid transfer of GOT reserve"),
                (header(".tdata") + 18, 8, "unprotected incremental TLS template"),
            ] {
                let mut bad = current.clone();
                bad[at as usize] ^= bit;
                let result = validate(&bad, true);
                ensure!(
                    matches!(&result,Err(Error::Contradiction(msg)) if msg.contains(reason)),
                    "expected {reason}, got {result:?}"
                );
            }
        }
        if (seed, step) == (29835, 4) {
            // New t10 raises the template alignment. Restore just
            // sh_addralign from the prior stage, leaving PT_TLS valid.
            let image = Image::read(&c.dir.join("out"));
            let index = image.sections.iter().position(|s| s.name == ".tdata").context("no .tdata")?;
            let shoff = u64::from_le_bytes(current[40..48].try_into().unwrap()) as usize;
            let at = shoff + index * 64 + 48;
            let mut bad = current.clone();
            assert_eq!(route, "replace");
            assert_eq!(&bad[at..at + 8], &16_u64.to_le_bytes());
            bad[at..at + 8].copy_from_slice(&4_u64.to_le_bytes());
            let result = validate(&bad, true);
            ensure!(
                matches!(&result, Err(Error::Contradiction(msg)) if msg.contains("wrong TLS layout for section")),
                "stale TLS alignment: {result:?}"
            );
        }
        if (seed, step) == (29835, 5) {
            // Moving f2 leaves its jump immediately before the earlier
            // f3 slot. The old f3 jump now points to a valid entry of f2.
            let image = Image::read(&c.dir.join("out"));
            let text = image.expect(".text");
            let moved = image.expect(".bald.text");
            let start = text.offset as usize;
            let old = &history.last().context("missing prior")?.0;
            let at = (start..start + text.size as usize - 4)
                .find(|&at| {
                    let pc = text.addr + (at - start) as u64;
                    let delta = i32::from_le_bytes(old[at + 1..at + 5].try_into().unwrap());
                    old[at] == 0xe9 && (pc + 5).checked_add_signed(delta.into()) == Some(moved.addr)
                })
                .context("missing original f3 jump")?;
            let mut bad = current.clone();
            assert_eq!(bad[at], 0xe9);
            bad[at..at + 5].copy_from_slice(&old[at..at + 5]);
            ensure!(matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("forwarding jump")));
        }
        if (seed, step) == (6210, 4) {
            let image = Image::read(&c.dir.join("out"));
            let text = image.expect(".text");
            let code = &current[text.offset as usize..(text.offset + text.size) as usize];
            let pc = code
                .windows(9)
                .position(|w| w == [0x64, 0x48, 0x8b, 4, 0x25, 0, 0, 0, 0])
                .context("no thread-pointer load")?;
            let tls = image.segments.iter().position(|p| p.kind == 7).context("no TLS template")?;
            for (at, reason) in [
                (64 + tls * 56 + 40, "invalid PT_TLS"),
                (image.expect(".tdata").offset as usize, "unrelocated byte"),
                (text.offset as usize + pc + 12, "TLS rewrite"),
                (image.expect(".dynsym").offset as usize + 24 + 8, "wrong client symbol metadata"),
                (image.expect(".got").offset as usize, "nonzero incremental GOT spare"),
            ] {
                let mut bad = current.clone();
                bad[at] ^= 1;
                let result = validate(&bad, true);
                ensure!(
                    matches!(&result,Err(Error::Contradiction(msg)) if msg.contains(reason)),
                    "expected {reason}, got {result:?}"
                );
            }
        }
        if packed && p.pointers() > 0 {
            let image = Image::read(&c.dir.join("out"));
            let relr = image.expect(".relr.dyn");
            let mut bad = current.clone();
            let at = relr.offset as usize;
            bad[at] ^= 2;
            ensure!(matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("RELR site")));
            // Preserve all loader metadata while changing the unbiased
            // pointer. This must fail the ordinary relocation check.
            let mut bad = current.clone();
            bad[image.expect(".data.rel.ro").offset as usize] ^= 1;
            ensure!(matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("relocation type 1")));
        }
        if let Some((old, _)) = history.last() {
            let result = validate(old, true);
            // The edit moves source lines: with -g the old image's debug
            // information no longer describes the objects, its layout may.
            let legal = match &result {
                Ok(_) => true,
                Err(Error::Contradiction(msg)) => shape.flags.contains(&"-g") && msg.contains("DWARF"),
                Err(_) => false,
            };
            // Changing the only hidden definition of f3 from global
            // to weak leaves the old layout legal. LLD localizes both.
            if (seed, step) == (150970, 3) {
                ensure!(legal, "localized hidden binding changed: {result:?}");
            } else if matches!((seed, step), (184131, 1 | 3) | (218707, 3)) {
                // Only discarded code changes. At step 1 f4 loses a call.
                // At step 3 f7 or f1 gains a provider call.
                ensure!(legal, "dead code changed the client: {result:?}");
            } else {
                ensure!(matches!(result, Err(Error::Contradiction(_))), "stale seed {seed} stage {step}: {result:?}");
            }
        }
        if layout {
            let image = Image::read(&c.dir.join("out"));
            if (seed, step) == (365516, 2) {
                // Moving _start can preserve e_entry through a verified jump.
                // An interior address in that slot must still be rejected.
                let mut bad = current.clone();
                bad[24] ^= 1;
                let result = validate(&bad, true);
                ensure!(
                    matches!(&result, Err(Error::Contradiction(msg)) if msg.contains("wrong entry address")),
                    "{result:?}"
                );
            }
            // The relinked caller in this history still branches to
            // the retired entry. A moved body is insufficient evidence.
            if seed == 63036 && step >= 3 {
                let text = image.expect(".text");
                let pc = text.offset as usize;
                let jump = if current[pc..].starts_with(&[0xf3, 0x0f, 0x1e, 0xfa]) { pc + 4 } else { pc };
                assert_eq!(current[jump], 0xe9);
                ensure!(matches!(validate(&current,false),Err(Error::Unsupported(msg)) if msg.contains("prior")));
                let mut bad = current.clone();
                bad[jump + 1] ^= 1;
                ensure!(
                    matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("forwarding jump"))
                );
                bad[pc..jump + 5].fill(0xcc);
                ensure!(
                    matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("relocation type 4"))
                );
            }
            let hdr = image.expect(".eh_frame_hdr");
            let frame = image.expect(".eh_frame");
            let start = (hdr.offset + hdr.size) as usize;
            if current[start..frame.offset as usize].iter().any(|&v| v != 0) {
                ensure!(matches!(validate(&current,false),Err(Error::Unsupported(msg)) if msg.contains("prior")));
                let mut bad = current.clone();
                bad[start] ^= 1;
                ensure!(matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("retired unwind")));
            }
            let mut bad = current.clone();
            bad[(frame.offset + frame.size) as usize] = 1;
            ensure!(matches!(validate(&bad,true),Err(Error::Contradiction(msg)) if msg.contains("frame spare")));
        }
        history.push((current, objects));
        ensure!(check(&c, shape, p, layout)?, "unusable scratch result");
        eprintln!("validated seed {seed}, step {step}, {route}, {} imports", counts[step]);
        Ok(())
    })?;
    Ok((patched, replaced))
}

#[test]
#[ignore = "requires Bald, GCC, clang and an executable temporary filesystem"]
fn validate_generated_dynamic_edits() -> Result<()> {
    let linker = std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").context("set BALD_INTERNAL_TEST_GC_LINKER")?;
    let linker = fs::canonicalize(linker)?;
    let mut patched = false;
    let mut replaced = false;
    for &(seed, edits, counts) in PREFIXES {
        let routes = replay(&linker, seed, edits, counts)?;
        patched |= routes.0;
        replaced |= routes.1;
    }
    ensure!(replaced, "no re-placement in saved dynamic histories");
    ensure!(patched, "no patch relink in saved dynamic histories");
    Ok(())
}
