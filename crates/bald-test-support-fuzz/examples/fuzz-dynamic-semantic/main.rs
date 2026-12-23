//! Check dynamic exports, interposition, copies and canonical PLTs in
//! freestanding programs linked by each library and executable producer.
mod model;
mod source;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_random};
use bald_test_support_fuzz_jobs::nothing_checked;
use model::{List, Names, Plan, Program};
use std::path::Path;

const SONAME: &str = "libprovider.so";
const LOADERS: [&str; 2] = ["/lib64/ld-linux-x86-64.so.2", "/lib/ld-linux-x86-64.so.2"];
fn loader(arch: &str) -> &'static str {
    match arch {
        "x86_64" => LOADERS.into_iter().find(|l| Path::new(l).exists()).unwrap(),
        "aarch64" => "/lib/ld-linux-aarch64.so.1",
        "riscv64" => "/lib/ld-linux-riscv64-lp64d.so.1",
        "loongarch64" => "/lib64/ld-linux-loongarch-lp64d.so.1",
        "ppc64le" => "/lib64/ld64.so.2",
        _ => unreachable!(),
    }
}
fn list_flags(c: &Case, spec: &List, stem: &str) -> Result<Vec<String>> {
    Ok(match spec.mode {
        "none" => vec![],
        "dynamic-list-data" => vec!["--dynamic-list-data".into()],
        "dynamic-list-cpp" => vec![spec.cpp_flag.unwrap().into()],
        "export-dynamic-symbol" => spec.names.iter().map(|name| format!("--export-dynamic-symbol={name}")).collect(),
        mode => {
            let names = spec.names.iter().map(|n| format!("  {n};\n")).collect::<String>();
            c.write(format!("{stem}.list"), format!("{{\n{names}}};\n"))?;
            vec![format!("--{mode}={stem}.list")]
        }
    })
}

fn link(c: &Case, p: &Plan, linker: &str, output: &str, producer: Option<&str>) -> Result<()> {
    let candidate = linker == "bald" || producer == Some("bald");
    let mut args = vec!["--build-id=none".to_owned()];
    let mut inputs = vec![];
    if let Some(dir) = producer {
        args.extend(["-e", "_start", "--dynamic-linker", loader(p.arch)].map(str::to_owned));
        if p.pie {
            args.push("-pie".into());
        }
        if p.export_dynamic {
            args.push("--export-dynamic".into());
        }
        args.extend(list_flags(c, &p.program_list, "program")?);
        inputs.extend(["main.o".to_owned(), format!("{dir}/{SONAME}")]);
    } else {
        args.extend(["-shared", "-soname", SONAME].map(str::to_owned));
        match p.bsymbolic {
            "all" => args.push("-Bsymbolic".into()),
            "functions" => args.push("-Bsymbolic-functions".into()),
            _ => (),
        }
        args.extend(list_flags(c, &p.library_list, "library")?);
        inputs.push("provider.o".into());
    }
    if linker == "bald" {
        args.push("--no-fork".into());
    }

    // GCC supplies the plugin's lto-wrapper arguments. Pass -shared/-pie
    // directly to the driver and forward everything else to the linker.
    let mut cmd = if p.lto {
        let mut cc = c.cmd(c.target.cc());
        cc.args(c.driver(linker == "bald")?).args(["-O2", "-nostdlib", "-ffreestanding", "-flto"]);
        if producer.is_none() {
            cc.args(["-shared", "-fpic"]);
        } else {
            cc.arg(if p.pie { "-pie" } else { "-no-pie" });
        }
        for a in args {
            if !matches!(a.as_str(), "-shared" | "-pie") {
                cc.arg(format!("-Wl,{a}"));
            }
        }
        cc
    } else {
        let mut ld = c.cmd(c.linker(linker == "bald")?);
        ld.args(args);
        ld
    };
    checked(cmd.args(["-o", output]).args(inputs), if p.lto { 90 } else { 10 }, candidate)?;
    Ok(())
}

fn parse_symbols(text: &str) -> (Names, Names) {
    let (mut exports, mut canonical) = (Names::new(), Names::new());
    for line in text.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if fields.len() < 8 || !fields[0].ends_with(':') {
            continue;
        }
        // POWER may print an extra [<localentry>: n] before the section.
        let name = fields.last().unwrap().split('@').next().unwrap();
        if !name.starts_with("sym_") && !name.starts_with("probe_") {
            continue;
        }
        if fields[fields.len() - 2] != "UND" {
            exports.insert(name.to_owned());
        } else if u64::from_str_radix(fields[1], 16).is_ok_and(|v| v != 0) {
            canonical.insert(name.to_owned());
        }
    }
    (exports, canonical)
}

fn dynamic_symbols(c: &Case, output: &str, candidate: bool) -> Result<(Names, Names)> {
    let result = checked(c.cmd(c.target.tool("readelf")).args(["--dyn-syms", "--wide", output]), 10, candidate)?;
    Ok(parse_symbols(&String::from_utf8_lossy(&result.stdout)))
}

fn observe(c: &Case, output: &str, producer: &str, candidate: bool) -> Result<Program> {
    let (program_exports, canonical_plts) = dynamic_symbols(c, output, candidate)?;
    let out = checked(c.cmd(c.target.tool("readelf")).args(["-rW", output]), 10, candidate)?;
    let mut copy_relocations = Names::new();
    for line in String::from_utf8_lossy(&out.stdout).lines().filter(|s| s.contains("_COPY")) {
        if let Some(name) = line.split_whitespace().find(|s| s.starts_with("sym_")) {
            copy_relocations.insert(name.split('@').next().unwrap().to_owned());
        }
    }
    let status = run(c.program(output).env("LD_LIBRARY_PATH", c.dir.join(producer)), 10)?.status;
    let expected_exit = status.code().with_context(|| format!("{output}: {status}"))?;
    Ok(Program { program_exports, copy_relocations, canonical_plts, expected_exit })
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let p = Plan::generate(rng, c.target.name, c.mode);
    c.write("manifest.json", serde_json::to_vec_pretty(&p)?)?;
    source::build(c, &p)?;
    // Only compare against predictions on measured targets. Elsewhere
    // the reference linker's own output supplies the expected observations.
    let calibrated = c.mode == "gnu" && matches!(c.target.name, "x86_64" | "aarch64" | "riscv64");
    let mut expected_library = calibrated.then_some(p.library_exports.clone());
    for dir in ["ref", "bald"] {
        std::fs::create_dir(c.dir.join(dir))?;
        let path = format!("{dir}/{SONAME}");
        link(c, &p, dir, &path, None)?;
        let (actual, _) = dynamic_symbols(c, &path, dir == "bald")?;
        if let Some(expected) = &expected_library {
            if &actual != expected {
                let msg = format!("{dir} library exports {actual:?}, expected {expected:?}");
                return Err(if dir == "bald" { finding(msg) } else { anyhow::anyhow!(msg) });
            }
        } else {
            expected_library = Some(actual);
        }
    }
    link(c, &p, "ref", "ref-ref", Some("ref"))?;
    let reference = observe(c, "ref-ref", "ref", false)?;
    if calibrated {
        let model = &p.program;
        ensure!(model == &reference, "reference {reference:?}, model {model:?}");
    }
    // A program Bald links gives canonical PLT entries only where pointer
    // equality needs them; GNU ld's RISC-V and LoongArch backends give every
    // imported function one ([`model`]'s RISC-V note).
    let bald_program = if matches!(c.target.name, "riscv64" | "loongarch64") && c.mode == "gnu" {
        Program { canonical_plts: p.pointer_equality_plts.clone(), ..reference.clone() }
    } else {
        reference.clone()
    };
    for (producer, linker) in [("ref", "bald"), ("bald", "ref"), ("bald", "bald")] {
        let output = format!("{producer}-{linker}");
        link(c, &p, linker, &output, Some(producer))?;
        let observed = observe(c, &output, producer, true).map_err(finding)?;
        let expected = if linker == "bald" { &bald_program } else { &reference };
        if &observed != expected {
            return Err(finding(format!("{output}: {observed:?}, expected {:?}", expected)));
        }
    }
    Ok(())
}

fn main() {
    if !LOADERS.iter().any(|s| Path::new(s).exists()) {
        nothing_checked("no x86-64 dynamic loader");
    }
    semantic_random("semantic dynamic", &["gcc", "readelf"], false, case);
}

#[test]
fn parses_power_localentry_and_undefined_canonical_symbols() {
    let (exports, canonical) = parse_symbols(
        "  1: 000044 12 FUNC GLOBAL DEFAULT [<localentry>: 8] 11 sym_0@v\n 2: 0123 0 FUNC GLOBAL DEFAULT UND probe_2\n 3: 0 0 FUNC GLOBAL DEFAULT UND probe_3\n",
    );
    assert_eq!(exports, Names::from(["sym_0".into()]));
    assert_eq!(canonical, Names::from(["probe_2".into()]));
}
