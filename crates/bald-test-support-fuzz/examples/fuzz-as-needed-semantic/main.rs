//! Test positional --as-needed decisions in all four producer/consumer pairs.
//! Model GNU's one-pass rule. In LLD mode compare against LLD's own behavior.
#![recursion_limit = "512"]
mod coverage;
mod graph;
mod model;
mod source;
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_random};
use bald_test_support_fuzz_jobs::nothing_checked;
use graph::Graph;
use model::Model;
use serde_json::json;
use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

const ORPHAN: &str = "liborphan-observer.so";
const LOADERS: [&str; 3] =
    ["/lib64/ld-linux-x86-64.so.2", "/lib/x86_64-linux-gnu/ld-linux-x86-64.so.2", "/lib/ld-linux-x86-64.so.2"];

fn linker(c: &Case, side: &str) -> Result<Command> {
    let mut cmd = c.cmd(c.linker(side == "bald")?);
    if side == "bald" {
        cmd.arg("--no-fork");
    }
    Ok(cmd)
}

fn needed(c: &Case, path: &Path) -> Result<Vec<String>> {
    let out = checked(c.cmd("readelf").arg("-dW").arg(path), 30, false)?;
    Ok(String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let (_, payload) = line.split_once("(NEEDED)")?;
            Some(payload.split_once('[')?.1.split_once(']')?.0.to_owned())
        })
        .collect())
}

fn libraries(c: &Case, g: &Graph, side: &str) -> Result<()> {
    let dir = c.dir.join(side);
    std::fs::create_dir(&dir)?;
    let candidate = side == "bald";
    for &i in &g.build_order {
        let d = &g.dsos[i];
        let output = dir.join(&d.soname);
        let mut cmd = linker(c, side)?;
        cmd.args(["-shared", "-soname", &d.soname, "-rpath", "$ORIGIN", "-o"]).arg(&output).arg(format!("dso_{i}.o"));
        let mut deps = vec![];
        for &t in &d.needed {
            let soname = &g.dsos[t].soname;
            cmd.arg("--no-as-needed").arg(dir.join(soname));
            deps.push(soname.as_str());
        }
        checked(&mut cmd, 30, candidate)?;
        let actual = needed(c, &output)?;
        ensure!(actual == deps, "{side} {} DT_NEEDED {actual:?}, expected {deps:?}", d.soname);
    }
    checked(
        linker(c, side)?.args(["-shared", "-soname", ORPHAN, "-o"]).arg(dir.join(ORPHAN)).arg("orphan-observer.o"),
        30,
        candidate,
    )?;
    Ok(())
}

#[derive(Debug, PartialEq)]
struct Observed {
    needed: Vec<String>,
    symbols: BTreeMap<String, [String; 3]>,
    exit: i32,
}
impl Observed {
    fn read(c: &Case, output: &Path) -> Result<Self> {
        let out = checked(c.cmd("readelf").args(["--dyn-syms", "-W"]).arg(output), 30, false)?;
        let mut symbols = BTreeMap::new();
        for line in String::from_utf8_lossy(&out.stdout).lines() {
            let fields: Vec<_> = line.split_whitespace().collect();
            if fields.len() < 8 || !fields[0].ends_with(':') {
                continue;
            }
            let name = fields[7].split('@').next().unwrap();
            if name.starts_with("root_") || name.starts_with("orphan_") {
                let state = if fields[6] == "UND" { "UND" } else { "defined" };
                symbols.insert(name.to_owned(), [fields[3].to_owned(), fields[4].to_owned(), state.to_owned()]);
            }
        }
        let status = run(&mut c.cmd(output), 30)?.status;
        let exit = status.code().with_context(|| format!("{}: {status}", output.display()))?;
        Ok(Self { needed: needed(c, output)?, symbols, exit })
    }
    fn validate(&self, g: &Graph, m: &Model) -> Result<()> {
        let mut deps: Vec<_> = m.retained.iter().map(|&i| g.dsos[i].soname.as_str()).collect();
        deps.push(ORPHAN);
        ensure!(self.needed == deps, "DT_NEEDED {:?}, expected {deps:?}", self.needed);
        let check = |name: &str, kind: Option<&str>| -> Result<()> {
            let expected = kind.map(|s| [s.to_owned(), "GLOBAL".to_owned(), "UND".to_owned()]);
            let got = self.symbols.get(name);
            ensure!(got == expected.as_ref(), "dynsym {name} is {got:?}, expected {expected:?}");
            Ok(())
        };
        check("orphan_naked", Some("FUNC"))?;
        for target in [g.naked_target, g.duplicate_naked_target] {
            if g.definition_target == Some(target) {
                continue;
            }
            let kind = if g.mentions(m.retained.iter().copied(), target) {
                Some("FUNC")
            } else if g.mentions(m.loaded.iter().copied(), target) {
                Some("OBJECT")
            } else {
                None
            };
            check(&format!("root_{target}"), kind)?;
        }
        ensure!(self.exit == m.expected_exit, "exit {}, expected {}", self.exit, m.expected_exit);
        Ok(())
    }
}

fn link(c: &Case, g: &Graph, producer: &str, consumer: &str, loader: &str) -> Result<Observed> {
    let output = c.dir.join(format!("{producer}-libs-{consumer}-link.out"));
    let dir = c.dir.join(producer);
    let mut cmd = linker(c, consumer)?;
    if c.mode == "lld" {
        cmd.arg("--allow-shlib-undefined");
    }
    cmd.args(["-pie", "-e", "_start", "--dynamic-linker", loader, "-rpath"])
        .arg(&dir)
        .arg("-o")
        .arg(&output)
        .arg("main.o");
    let inputs = [
        (Some(g.regular_position), if g.regular_archive { "libregular.a" } else { "regular.o" }),
        (Some(g.naked_position), "naked-reference.o"),
        (Some(g.duplicate_naked_position), "duplicate-naked-reference.o"),
        (g.weak_definition_position, "weak-definition.o"),
        (g.definition_position, "definition.o"),
        (Some(g.common_position), "common.o"),
        (g.common_override_position, "common-override.o"),
    ];
    for i in 0..=g.occurrences.len() {
        for (at, path) in inputs {
            if at == Some(i) {
                cmd.arg(path);
            }
        }
        if let Some(o) = g.occurrences.get(i) {
            cmd.arg(if o.as_needed { "--as-needed" } else { "--no-as-needed" }).arg(dir.join(&g.dsos[o.dso].soname));
        }
    }
    cmd.arg("--no-as-needed").arg(dir.join(ORPHAN)).arg("orphan-naked-reference.o");
    checked(&mut cmd, 30, producer == "bald" || consumer == "bald")?;
    Observed::read(c, &output)
}

fn case(c: &Case, rng: &mut Rng) -> Result<()> {
    let loader = LOADERS.into_iter().find(|s| Path::new(s).exists()).context("no x86-64 loader")?;
    let graph = Graph::generate(rng);
    let model = Model::predict(&graph);
    let mut plan = json!(graph);
    plan.as_object_mut().unwrap().extend(json!(model).as_object().unwrap().clone());
    plan["mode"] = json!(c.mode);
    plan["coverage"] = coverage::coverage(&graph, &model, c.mode);
    c.write("manifest.json", serde_json::to_vec_pretty(&plan)?)?;
    source::assemble(c, &graph)?;
    if graph.regular_archive {
        checked(c.cmd("ar").args(["rcs", "libregular.a", "regular.o"]), 30, false)?;
    }
    libraries(c, &graph, "gnu")?;
    libraries(c, &graph, "bald").map_err(finding)?;
    let reference = link(c, &graph, "gnu", "gnu", loader)?;
    if c.mode == "gnu" {
        reference.validate(&graph, &model)?;
    }
    for (producer, consumer) in [("gnu", "bald"), ("bald", "gnu"), ("bald", "bald")] {
        let observed = link(c, &graph, producer, consumer, loader).map_err(finding)?;
        if c.mode == "gnu" {
            observed
                .validate(&graph, &model)
                .map_err(|error| finding(format!("{producer}-libs/{consumer}-link: {error}")))?;
        } else if observed != reference {
            return Err(finding(format!("{producer}-libs/{consumer}-link: {observed:?}\nLLD: {reference:?}")));
        }
    }
    Ok(())
}

fn main() {
    if !cfg!(target_arch = "x86_64") || !LOADERS.iter().any(|s| Path::new(s).exists()) {
        nothing_checked("no x86-64 dynamic loader");
    }
    semantic_random("semantic --as-needed", &["gcc", "ar", "readelf"], true, case);
}

#[test]
fn direct_order_excludes_indirect_dependencies() {
    let g = Graph::generate(&mut Rng::new(1));
    let m = Model::predict(&g);
    assert_eq!(m.retained, [0, 7, 1, 5, 2, 4]);
    assert!(m.loaded.contains(&3));
    assert_eq!(m.expected_exit, 166);
}
