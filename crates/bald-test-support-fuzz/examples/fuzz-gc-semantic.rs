//! Model archive selection and live sections independently of the linkers.
use anyhow::{Result, ensure};
use bald_test_support_fuzz::{Case, FREESTANDING, RUNTIME_C, Rng, checked, ensure_candidate, finding, run, semantic};
use serde_json::json;
use std::{collections::BTreeSet, fmt::Write, process::Output};

type Nodes = BTreeSet<usize>;
type Edges = Vec<Vec<(usize, bool, bool)>>;
#[derive(Debug, PartialEq)]
struct Observed {
    nodes: Nodes,
    bridges: BTreeSet<String>,
    sum: u64,
}

// Strong references from any loaded object can extract members. Once loaded,
// both strong and weak edges propagate liveness from the GC roots.
fn walk(mut nodes: Nodes, edges: &Edges, loaded: Option<&Nodes>) -> Nodes {
    let mut pending = nodes.iter().copied().collect::<Vec<_>>();
    while let Some(i) = pending.pop() {
        for &(j, weak, _) in &edges[i] {
            let follows = loaded.map_or(!weak, |set| set.contains(&j));
            if follows && nodes.insert(j) {
                pending.push(j);
            }
        }
    }
    nodes
}

fn generate(c: &Case, r: &mut Rng) -> Result<(Vec<String>, Observed)> {
    let count = r.int(6, 18);
    let all = (0..count).collect::<Vec<_>>();
    let mut edges = Edges::new();
    for i in 0..count {
        let mut choices = all.clone();
        choices.remove(i);
        r.shuffle(&mut choices);
        edges.push(choices.into_iter().take(r.int(0, 4)).map(|j| (j, r.chance(0.25), r.chance(0.35))).collect());
    }
    let mut archived: Nodes = (0..count).filter(|_| r.chance(0.35)).collect();
    if archived.len() == count {
        archived.remove(&r.below(count));
    }
    let direct: Nodes = (0..count).filter(|i| !archived.contains(i)).collect();
    let k = r.int(1, 3);
    let entry: Nodes = r.sample(&all, k).into_iter().collect();
    let forced: Nodes = (0..count).filter(|_| r.chance(0.12)).collect();
    let retained: Nodes = direct.iter().copied().filter(|_| r.chance(0.12)).collect();
    let init: Nodes = (0..count).filter(|_| r.chance(0.10)).collect();
    let mut registry: Nodes = (0..count).filter(|_| r.chance(0.10)).collect();
    if r.chance(0.35) {
        registry.clear();
    }
    let roots = &(&entry | &forced) | &(&init | &registry);
    let loaded = walk(&direct | &roots, &edges, None);
    let nodes = walk(&roots | &retained, &edges, Some(&loaded));
    let mut bridges = BTreeSet::new();

    for (i, row) in edges.iter().enumerate() {
        let flags = if retained.contains(&i) { "axR" } else { "ax" };
        let mut source = format!(
            r#".section .text.node_{i},"{flags}",@progbits
.p2align 2
.globl node_{i}
.type node_{i}, @function
node_{i}:
{}.size node_{i}, .-node_{i}
.p2align 3
"#,
            c.target.asm_return(i as u32 + 1)
        );
        let mut extra = String::new();
        for (k, &(j, weak, bridge)) in row.iter().enumerate() {
            if weak {
                writeln!(source, ".weak node_{j}")?;
            }
            if bridge {
                let name = format!("bridge_{i}_{k}");
                writeln!(source, ".quad .L{name}")?;
                writeln!(extra, ".section {name},\"a\",@progbits\n.L{name}:\n.quad node_{j}")?;
                if nodes.contains(&i) {
                    bridges.insert(name);
                }
            } else {
                writeln!(source, ".quad node_{j}")?;
            }
        }
        c.assemble(&format!("node-{i}"), &(source + &extra))?;
    }
    let mut source = format!("{RUNTIME_C}\n");
    for i in &entry {
        writeln!(source, "unsigned int node_{i}(void);")?;
    }
    if !registry.is_empty() {
        source.push_str("extern char __start_registry[], __stop_registry[];\n");
    }
    source.push_str("u64 compute(void) {\n  u64 sum = 0;\n");
    for i in &entry {
        writeln!(source, "  sum += node_{i}();")?;
    }
    if !registry.is_empty() {
        source.push_str("  __asm__ volatile(\"\" :: \"r\"(__start_registry), \"r\"(__stop_registry));\n");
    }
    source.push_str("  return sum;\n}\n");
    c.write("entry.c", source)?;
    checked(
        c.cmd(c.target.cc()).arg("-O1").args(FREESTANDING).args(["-fno-pic", "-c", "-o", "entry.o", "entry.c"]),
        10,
        false,
    )?;

    let mut args = ["--gc-sections", "--build-id=none", "-e", "_start"].map(String::from).to_vec();
    for i in &forced {
        if r.chance(0.5) {
            args.push(format!("--undefined=node_{i}"));
        } else {
            args.extend(["-u".to_string(), format!("node_{i}")]);
        }
    }
    args.push("entry.o".into());
    if !init.is_empty() {
        let mut source = String::new();
        for (i, j) in init.iter().enumerate() {
            writeln!(source, ".section .init_array.{},\"aw\",@init_array\n.quad node_{j}", i + 101)?;
        }
        c.assemble("init-roots", &source)?;
        args.push("init-roots.o".into());
    }
    for (i, j) in registry.iter().enumerate() {
        c.assemble(&format!("registry-{i}"), &format!(".section registry,\"aw\",@progbits\n.quad node_{j}\n"))?;
        args.push(format!("registry-{i}.o"));
    }
    args.extend(direct.iter().map(|i| format!("node-{i}.o")));
    if !archived.is_empty() {
        checked(
            c.cmd(c.target.ar()).args(["rcs", "libnodes.a"]).args(archived.iter().map(|i| format!("node-{i}.o"))),
            10,
            false,
        )?;
        args.push("libnodes.a".into());
    }
    // Bald defaults to GNU ld's `-z nostart-stop-gc` in every personality,
    // ld.lld 13+ to `-z start-stop-gc`. Name the policy for both linkers.
    let start_stop_gc = c.mode == "lld" && r.chance(0.5);
    if c.mode == "lld" {
        args.extend(["-z".into(), if start_stop_gc { "start-stop-gc" } else { "nostart-stop-gc" }.into()]);
    }
    let manifest = json!({
        "arch":c.target.name,"mode":c.mode,"count":count,"edges":edges,"direct":direct,"archived":archived,
        "forced":forced,"retained":retained,"init_roots":init,"registry_roots":registry,"entry_roots":entry,
        "loaded":loaded,"expected":nodes,"expected_bridges":bridges,"args":args,
        "coverage":{"archive":!archived.is_empty(),"unloaded":loaded.len()<count,"collected":nodes!=loaded,
        "bridge":!bridges.is_empty(),"forced":!forced.is_empty(),"retained":!retained.is_empty(),
        "init":!init.is_empty(),"registry":!registry.is_empty(),"start_stop_gc":start_stop_gc}
    });
    c.write("manifest.json", serde_json::to_vec_pretty(&manifest)?)?;
    Ok((args, Observed { nodes, bridges, sum: entry.iter().map(|i| *i as u64 + 1).sum() }))
}

fn observe(c: &Case, path: &str, candidate: bool) -> Result<Observed> {
    let symbols = checked(c.cmd(c.target.tool("nm")).args(["--defined-only", "--format=posix", path]), 10, candidate)?;
    let nodes = String::from_utf8_lossy(&symbols.stdout)
        .lines()
        .filter_map(|l| l.strip_prefix("node_")?.split_whitespace().next()?.parse().ok())
        .collect();
    let sections = checked(c.cmd(c.target.tool("readelf")).args(["-SW", path]), 10, candidate)?;
    let bridges = String::from_utf8_lossy(&sections.stdout)
        .lines()
        .filter_map(|l| l.split_once(']')?.1.split_whitespace().next())
        .filter(|s| s.starts_with("bridge_"))
        .map(String::from)
        .collect();
    let result = run(&mut c.program(path), 10)?;
    ensure!(result.status.code() == Some(42) && result.stdout.len() == 8, "{path} failed: {}", result.status);
    Ok(Observed { nodes, bridges, sum: u64::from_le_bytes(result.stdout.try_into().unwrap()) })
}
fn markers(out: &Output) -> bool {
    let err = String::from_utf8_lossy(&out.stderr);
    !out.status.success() && (err.contains("__start_") || err.contains("__stop_"))
}
fn main() {
    semantic("semantic GC reachability", &["nm", "readelf"], |c, r| {
        let (args, model) = generate(c, r)?;
        let result = run(c.cmd(c.linker(false)?).args(["-o", "ref-program"]).args(&args), 10)?;
        let mut cmd = c.cmd(c.linker(true)?);
        cmd.env("BALD_CACHE", "0").args(["--no-fork", "-o", "bald-program"]).args(&args);
        if args.iter().any(|a| a == "start-stop-gc") && markers(&result) {
            ensure_candidate(
                markers(&run(&mut cmd, 10)?),
                "under -z start-stop-gc LLD rejects collected start/stop markers but Bald does not",
            )?;
            c.matched_rejection();
            return Ok(());
        }
        ensure!(result.status.success(), "reference: {}", String::from_utf8_lossy(&result.stderr));
        let reference = observe(c, "ref-program", false)?;
        ensure!(c.mode != "gnu" || reference == model, "GNU {reference:?}, model {model:?}");
        checked(&mut cmd, 10, true)?;
        let actual = observe(c, "bald-program", true).map_err(finding)?;
        ensure_candidate(actual == reference, format!("{} {reference:?}, Bald {actual:?}", c.mode))
    })
}
#[test]
fn weak_edges_only_keep_loaded_members() {
    let edges = vec![vec![(1, true, false), (2, true, true)], vec![], vec![], vec![(1, false, false)]];
    let loaded = walk(Nodes::from([0, 3]), &edges, None);
    assert_eq!(loaded, Nodes::from([0, 1, 3]));
    assert_eq!(walk(Nodes::from([0]), &edges, Some(&loaded)), Nodes::from([0, 1]));
}
