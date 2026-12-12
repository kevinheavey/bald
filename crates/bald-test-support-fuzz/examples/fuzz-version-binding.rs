//! Compare version definitions, requirements, static requests, dlsym and dlvsym.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, ensure_candidate, run, semantic};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

struct Symbol {
    name: String,
    versions: Vec<usize>,
    default: usize,
    hidden: bool,
    values: BTreeMap<usize, usize>,
}

fn generate(c: &Case, rng: &mut Rng) -> Result<Value> {
    let n = rng.int(2, 4);
    let versions: Vec<_> = (1..=n).map(|v| format!("VERS_{v}")).collect();
    let mut symbols = vec![];
    for i in 0..rng.int(2, 5) {
        let size = rng.int(1, n);
        let mut vv = rng.sample(&(0..n).collect::<Vec<_>>(), size);
        vv.sort_unstable();
        let default = *vv.last().unwrap();
        let values = vv.iter().map(|&v| (v, 1000 * i + v)).collect();
        symbols.push(Symbol { name: format!("sym_{i}"), versions: vv, default, hidden: rng.chance(0.2), values });
    }
    let mut lib = String::new();
    let mut map = String::new();
    for s in &symbols {
        for &v in &s.versions {
            writeln!(lib, "int {}_v{v}(void) {{ return {}; }}", s.name, s.values[&v])?;
        }
    }
    for s in &symbols {
        for &v in &s.versions {
            let at = if v == s.default { "@@" } else { "@" };
            writeln!(lib, "__asm__(\".symver {0}_v{v},{0}{at}{1}\");", s.name, versions[v])?;
        }
    }
    let visible: Vec<_> = symbols.iter().filter(|s| !s.hidden).collect();
    let mut explicit = vec![];
    for (i, version) in versions.iter().enumerate() {
        let names: Vec<_> =
            visible.iter().filter(|s| s.versions.contains(&i)).map(|s| format!("{};", s.name)).collect();
        let body = if names.is_empty() { String::new() } else { format!("global: {}", names.join(" ")) };
        let parent = if i == 0 { String::new() } else { format!(" {}", versions[i - 1]) };
        writeln!(map, "{version} {{ {body} local: *; }}{parent};")?;
    }
    let mut main = String::from("#include <stdio.h>\n");
    let mut needed = BTreeSet::new();
    for &s in &visible {
        needed.insert(&versions[s.default]);
        for &v in &s.versions {
            if v != s.default && rng.chance(0.7) {
                explicit.push((s, v));
                needed.insert(&versions[v]);
                writeln!(main, "__asm__(\".symver {0}_at_{v},{0}@{1}\");\nint {0}_at_{v}(void);", s.name, versions[v])?;
            }
        }
    }
    for s in &visible {
        writeln!(main, "int {}(void);", s.name)?;
    }
    main.push_str("int main(void) {\n  int bad = 0;\n");
    for s in &visible {
        writeln!(main, "  if ({}() != {}) bad |= 1;", s.name, s.values[&s.default])?;
    }
    for &(s, v) in &explicit {
        writeln!(main, "  if ({}_at_{v}() != {}) bad |= 2;", s.name, s.values[&v])?;
    }
    main.push_str("  if (bad) fprintf(stderr, \"bad=%d\\n\", bad);\n  return bad;\n}\n");
    let mut probe = String::from(
        r#"#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
int main(int argc, char **argv) {
  void *h = dlopen(argv[1], RTLD_NOW);
  if (!h) { fprintf(stderr, "%s\n", dlerror()); return 3; }
  int bad = 0; int (*fp)(void);
"#,
    );
    for s in &symbols {
        if s.hidden {
            writeln!(probe, "  if (dlsym(h, \"{}\")) bad |= 4;", s.name)?;
            continue;
        }
        writeln!(probe, "  fp = dlsym(h, \"{}\");\n  if (!fp || fp() != {}) bad |= 8;", s.name, s.values[&s.default])?;
        for &v in &s.versions {
            writeln!(
                probe,
                "  fp = dlvsym(h, \"{}\", \"{}\");\n  if (!fp || fp() != {}) bad |= 16;",
                s.name, versions[v], s.values[&v]
            )?;
        }
    }
    probe.push_str("  if (bad) fprintf(stderr, \"probe bad=%d\\n\", bad);\n  return bad;\n}\n");
    c.write("lib.c", lib)?;
    c.write("lib.map", map)?;
    c.write("main.c", main)?;
    c.write("probe.c", probe)?;
    let symbol_data: Vec<_> = symbols
        .iter()
        .map(|s| json!({"name":s.name,"versions":s.versions,"default":s.default,"hidden":s.hidden,"values":s.values}))
        .collect();
    Ok(json!({"versions":versions,"symbols":symbol_data,"needed_versions":needed,"arch":c.target.name,"mode":c.mode,
        "coverage":{format!("arch_{}",c.target.name):true,format!("mode_{}",c.mode):true,
        "multi_version_symbol":symbols.iter().any(|s|s.versions.len()>1),
        "single_version_symbol":symbols.iter().any(|s|s.versions.len()==1),
        "hidden_symbol":symbols.iter().any(|s|s.hidden),"explicit_request":!explicit.is_empty(),"deep_chain":n>2}}))
}

fn observe(c: &Case, candidate: bool) -> Result<Value> {
    let name = if candidate { "bald" } else { "reference" };
    let library = format!("lib{name}.so");
    let main = format!("main.{name}");
    let driver = c.driver(candidate)?;
    let build = |args: &[&str]| checked(c.cmd(c.target.cc()).args(&driver).arg("-O1").args(args), 60, candidate);
    build(&[
        "-fPIC",
        "-shared",
        "-o",
        &library,
        "lib.c",
        "-Wl,--version-script,lib.map",
        &format!("-Wl,-soname,{library}"),
    ])?;
    build(&["-o", &main, "main.c", &library, "-Wl,-rpath,$ORIGIN"])?;
    let table = |file: &str, definition: bool| -> Result<BTreeSet<String>> {
        let out = checked(c.cmd(c.target.tool("readelf")).args(["-VW", file]), 60, candidate)?;
        Ok(String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter_map(|line| {
                let version = line.split_once("Name: ")?.1.split_whitespace().next()?;
                let include = if definition {
                    line.contains("Rev:") && version != library
                } else {
                    line.contains("Flags:") && !line.contains("Rev:") && version.starts_with("VERS_")
                };
                include.then(|| version.to_owned())
            })
            .collect())
    };
    let observe_program = |prog: &str, args: &[&str]| -> Result<Value> {
        let out = run(c.program(prog).args(args), 60)?;
        let text = String::from_utf8_lossy(&out.stderr).trim().replace(&library, "LIBRARY").replace(&main, "MAIN");
        ensure!(out.status.code().is_some(), "{prog} failed: {}: {text}", out.status);
        Ok(json!([out.status.code(), text]))
    };
    Ok(json!([{"defined":table(&library,true)?,"needed":table(&main,false)?},
        {"main":observe_program(&main,&[])?, "probe":observe_program("probe",&[&format!("./{library}")])?}]))
}

fn save(c: &Case, model: &Value) -> Result<()> {
    c.write("model.json", serde_json::to_vec_pretty(model)?)
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let mut model = generate(c, rng)?;
    save(c, &model)?;
    checked(c.cmd(c.target.cc()).args(["-O1", "-o", "probe", "probe.c", "-ldl"]), 60, false)?;
    let reference = observe(c, false)?;
    let expected =
        json!([{"defined":model["versions"],"needed":model["needed_versions"]},{"main":[0,""],"probe":[0,""]}]);
    if c.mode == "gnu" {
        ensure!(reference == expected, "GNU ld: {reference}, expected {expected}");
    } else {
        model["coverage"]["lld_differs_from_model"] = json!(expected != reference);
        save(c, &model)?;
    }
    let observed = observe(c, true).map_err(bald_test_support_fuzz::finding)?;
    ensure_candidate(observed == reference, format!("Bald in {} mode: {observed}, expected {reference}", c.mode))
}

fn main() {
    semantic("version-binding", &["gcc", "readelf"], case);
}
