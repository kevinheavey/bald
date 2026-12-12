//! Compose symbol assignments, wrapping, archive selection, GC and exports.
mod options_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, FREESTANDING, RUNTIME_C, Rng, checked, ensure_candidate, finding, run, semantic};
use options_shared::{check_programs, fixtures, loader, symbols};
use serde_json::json;
use std::{collections::BTreeSet, fs};

fn build(c: &Case) -> Result<()> {
    let compile = |stem: &str, source: &str, pic: bool| -> Result<()> {
        let source = if stem.ends_with("-main") { format!("{RUNTIME_C}{source}\n") } else { source.to_owned() };
        c.write(format!("{stem}.c"), source)?;
        checked(
            c.cmd(c.target.cc()).arg("-O1").args(FREESTANDING).args(c.target.cflags).args([
                "-ffunction-sections",
                if pic { "-fPIC" } else { "-fno-pic" },
                "-c",
                "-o",
                &format!("{stem}.o"),
                &format!("{stem}.c"),
            ]),
            10,
            false,
        )?;
        Ok(())
    };
    let function = |stem: &str, name: &str, value: u32| {
        let body = c.target.asm_return(value);
        c.assemble(
            stem,
            &format!(
                r#".section .text.{name},"ax",@progbits
.p2align 2
.globl {name}
.type {name}, @function
{name}:
{body}.size {name}, .-{name}
.section .note.GNU-stack,"",@progbits
"#
            ),
        )
    };
    let archive = |file: &str, members: Vec<String>| -> Result<()> {
        checked(c.cmd(c.target.ar()).args(["rcs", file]).args(members), 10, false)?;
        Ok(())
    };
    compile("alias-main", "unsigned chain_0(void);\nu64 compute(void) { return chain_0(); }", false)?;
    function("alias-real", "real_target", 31)?;
    function("alias-shadow", "chain_1", 11)?;
    // Small absolute values are beyond LoongArch's PC-relative reach.
    let absolute = if c.target.name == "loongarch64" {
        r#"__asm__(".pushsection .text\n.globl compute\n.type compute,@function\ncompute:\n  la.abs $a0, value_0\n  jr $ra\n.popsection\n");"#
    } else {
        "extern char value_0[];\nu64 compute(void) { return (u64)value_0; }"
    };
    compile("absolute-main", absolute, false)?;
    compile("wrap-main", "unsigned alpha(void), beta(void);\nu64 compute(void) { return alpha() + beta(); }", false)?;
    let mut members = Vec::new();
    for (name, value, bonus) in [("alpha", 11, 40), ("beta", 23, 80)] {
        function(&format!("wrap-real-{name}"), name, value)?;
        compile(
            &format!("wrap-wrapper-{name}"),
            &format!(
                "unsigned __real_{name}(void);\nunsigned __wrap_{name}(void) {{ return __real_{name}() + {bonus}; }}\n"
            ),
            false,
        )?;
        members.extend([format!("wrap-real-{name}.o"), format!("wrap-wrapper-{name}.o")]);
    }
    archive("libwrap.a", members)?;
    compile("forced-main", "u64 compute(void) { return 7; }", false)?;
    let mut members = Vec::new();
    for i in 0..5 {
        function(&format!("forced-{i}"), &format!("forced_{i}"), 50 + i)?;
        function(&format!("forced-wrap-{i}"), &format!("__wrap_forced_{i}"), 100 + i)?;
        members.extend([format!("forced-{i}.o"), format!("forced-wrap-{i}.o")]);
    }
    archive("libforced.a", members)?;
    compile(
        "export-api",
        "unsigned helper_a(void), helper_b(void);\nunsigned api(void) { return helper_a() + helper_b(); }\n",
        true,
    )?;
    for (suffix, value) in [("a", 19), ("b", 23)] {
        function(&format!("helper-{suffix}"), &format!("helper_{suffix}"), value)?;
        function(&format!("extra-{suffix}"), &format!("extra_{suffix}"), 70 + value)?;
        archive(&format!("libh{suffix}.a"), vec![format!("helper-{suffix}.o"), format!("extra-{suffix}.o")])?;
    }
    loader(c, include_str!("options_shared/symbol-options-loader.c"))
}

const FAMILIES: [&str; 5] = ["defsym-alias", "defsym-absolute", "wrap", "forced-archive", "exclude-libs"];

fn option(args: &mut Vec<String>, flag: &str, value: &str, joined: bool) {
    if joined && flag != "-u" {
        args.push(format!("{flag}={value}"));
    } else {
        args.extend([flag.to_owned(), value.to_owned()]);
    }
}

fn generate(kind: &str, rng: &mut Rng) -> (Vec<String>, u64) {
    let mut args = vec!["-e".to_owned(), "_start".to_owned()];
    let expected = match kind {
        "defsym-alias" => {
            let shadow = rng.chance(0.5);
            let depth = if shadow { 1 } else { rng.int(1, 6) };
            args.extend(["alias-main.o".into(), "alias-real.o".into()]);
            let mut defs: Vec<_> = (0..depth).map(|i| format!("--defsym=chain_{i}=chain_{}", i + 1)).collect();
            defs.push(format!("--defsym=chain_{depth}=real_target"));
            // Forward aliases are executable only for this single shadow.
            if shadow {
                args.push("alias-shadow.o".into());
            } else {
                defs.reverse();
            }
            args.extend(defs);
            31
        }
        "defsym-absolute" => {
            let depth = rng.int(0, 4);
            let value = rng.int(1, 125);
            let literal = if rng.chance(0.5) { format!("{value:#x}") } else { value.to_string() };
            args.push("absolute-main.o".into());
            if depth == 0 && rng.chance(0.5) {
                args.push("--gc-sections".into());
            }
            args.extend((0..depth).map(|i| format!("--defsym=value_{i}=value_{}", i + 1)));
            args.push(format!("--defsym=value_{depth}={literal}"));
            value as u64
        }
        "wrap" => {
            let wrapped: Vec<_> = [("alpha", 40), ("beta", 80)].into_iter().filter(|_| rng.chance(0.5)).collect();
            args.extend(["wrap-main.o".into(), "libwrap.a".into()]);
            if rng.chance(0.5) {
                args.push("--gc-sections".into());
            }
            let mut expected = 34;
            for (name, bonus) in wrapped {
                option(&mut args, "--wrap", name, rng.below(2) == 0);
                expected += bonus;
            }
            expected
        }
        "forced-archive" => {
            let forced: Vec<_> = (0..5).filter(|_| rng.chance(0.4)).collect();
            let wrapped: Vec<_> = (0..5).filter(|_| rng.chance(0.3)).collect();
            let whole = rng.chance(0.3);
            args.push("forced-main.o".into());
            if rng.chance(0.5) {
                args.push("--gc-sections".into());
            }
            for i in forced {
                let flag = rng.choice(&["-u", "--undefined", "--require-defined"]);
                option(&mut args, flag, &format!("forced_{i}"), rng.chance(0.5));
            }
            for i in wrapped {
                option(&mut args, "--wrap", &format!("forced_{i}"), rng.chance(0.5));
            }
            if whole {
                args.push("--whole-archive".into());
            }
            args.push("libforced.a".into());
            if whole {
                args.push("--no-whole-archive".into());
            }
            7
        }
        "exclude-libs" => {
            let whole = rng.chance(0.4);
            args = ["-shared", "-soname", "case.so", "export-api.o"].map(str::to_owned).into();
            if rng.chance(0.5) {
                args.push("--gc-sections".into());
            }
            if whole {
                args.push("--whole-archive".into());
            }
            args.extend(["libha.a".into(), "libhb.a".into()]);
            if whole {
                args.push("--no-whole-archive".into());
            }
            let excluded: &[&str] =
                rng.choice(&[&[][..], &["ALL"], &["libha.a"], &["libhb.a"], &["libha.a", "libhb.a"]]);
            if !excluded.is_empty() {
                args.push(format!("--exclude-libs={}", excluded.join(rng.choice(&[",", ":"]))));
            }
            42
        }
        _ => unreachable!(),
    };
    (args, expected)
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let dir = fixtures(c, build)?;
    let kind = FAMILIES[c.index % FAMILIES.len()];
    let (args, expected) = generate(kind, rng);
    let shared = kind == "exclude-libs";
    let file = if shared { "case.so" } else { "program" };
    let mut common = ["--build-id=none", "-z", "noexecstack", "-o", file].map(str::to_owned).to_vec();
    common.extend(args);
    c.write("args.txt", format!("{} {}: {}\n", c.target.name, c.mode, common.join(" ")))?;
    c.write("manifest.json",serde_json::to_vec_pretty(&json!({"coverage":{kind:true},"gc_sections":common.iter().any(|s|s=="--gc-sections"),"args":common,"expected":expected}))?)?;
    let reference = format!("ref-{file}");
    let candidate = format!("bald-{file}");
    for (bald, name) in [(false, &reference), (true, &candidate)] {
        let mut cmd = c.cmd(c.linker(bald)?);
        cmd.current_dir(&dir);
        if bald {
            cmd.arg("--no-fork");
        }
        cmd.args(&common);
        if !bald && c.mode == "lld" {
            if !run(&mut cmd, 10)?.status.success() {
                c.skip();
                return Ok(());
            }
        } else {
            checked(&mut cmd, 10, bald)?;
        }
        fs::rename(dir.join(file), c.dir.join(name))?;
    }
    if !shared {
        check_programs(c, &reference, &candidate, (c.mode == "gnu").then_some(expected))?;
    }
    if shared || kind == "forced-archive" {
        let prefixes = if shared { ["helper_", "extra_"] } else { ["forced_", "__wrap_forced_"] };
        let names = |file: &str, bald: bool| -> Result<BTreeSet<_>> {
            Ok(symbols(c, file, shared, bald)?
                .into_keys()
                .filter(|s| prefixes.iter().any(|p| s.starts_with(p)))
                .collect())
        };
        let want = names(&reference, false)?;
        let got = names(&candidate, true)?;
        ensure_candidate(want == got, format!("{kind}: reference symbols {want:?}, Bald {got:?}"))?;
    }
    if shared {
        let load = |name: &str| run(c.program(dir.join("loader")).arg(c.dir.join(name)), 10);
        let want = load(&reference)?;
        ensure!(want.status.code() == Some(42), "reference DSO failed: {want:?}");
        let got = load(&candidate).map_err(finding)?;
        ensure_candidate(got.status == want.status, format!("Bald DSO failed: {got:?}"))?;
    }
    Ok(())
}

fn main() {
    semantic("symbol options", &["nm"], case);
}

#[test]
fn expected_values() {
    let mut rng = Rng::new(42);
    let mut values = vec![];
    for kind in FAMILIES {
        let (_, value) = generate(kind, &mut rng);
        values.push(value);
    }
    assert_eq!(values, [31, 32, 34, 7, 42]);
}
