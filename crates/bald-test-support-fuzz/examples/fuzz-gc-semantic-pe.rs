//! PE archive extraction and /OPT:REF use different roots and different edges.
pub mod pe_shared;
use anyhow::{Result, ensure};
use bald_test_support_fuzz::Rng;
use pe_shared::{Case, ENTRY, Outcome, X64, pick_units};
use std::{collections::BTreeSet, process::ExitCode};

type Nodes = BTreeSet<usize>;
type Graph = Vec<Vec<(usize, bool, bool)>>;

fn closure(edges: &Graph, mut roots: Nodes, allowed: &Nodes, strong_only: bool) -> Nodes {
    roots.retain(|k| allowed.contains(k));
    let mut todo: Vec<_> = roots.iter().copied().collect();
    while let Some(index) = todo.pop() {
        for &(other, weak, _) in &edges[index] {
            if (!strong_only || !weak) && allowed.contains(&other) && roots.insert(other) {
                todo.push(other);
            }
        }
    }
    roots
}

fn source(c: &Case<'_>, index: usize, edges: &[(usize, bool, bool)], plain: bool) -> String {
    let sym = format!("node_{index}");
    let mut s = if plain { ".text\n".to_owned() } else { format!(".section .text,\"xr\",discard,{sym}\n") };
    s.push_str(&format!(".p2align 4\n.globl {sym}\n{sym}:\n"));
    s.push_str(&if c.arch == X64 {
        format!("movl ${}, %eax\nretq\n", index + 1)
    } else {
        format!("mov w0, #{}\nret\n", index + 1)
    });
    s.push_str(".p2align 3\n");
    let mut bridges = String::new();
    for (ord, &(other, weak, bridge)) in edges.iter().enumerate() {
        if weak {
            s.push_str(&format!(".weak node_{other}\n"));
        }
        if bridge {
            if !plain {
                bridges.push_str(&format!(".section .rdata,\"dr\",associative,{sym}\n"));
            } else if bridges.is_empty() {
                bridges.push_str(".section .rdata,\"dr\"\n");
            }
            let b = format!("bridge_{index}_{ord}");
            bridges.push_str(&format!(".p2align 3\n.globl {b}\n{b}:\n.quad node_{other}\n"));
        } else {
            s.push_str(&format!(".quad node_{other}\n"));
        }
    }
    s + &bridges
}

fn exercise(c: &Case<'_>, r: &mut Rng, out: &mut Outcome) -> Result<()> {
    let mingw = r.chance(0.4);
    out.mode = if mingw { "mingw" } else { "msvc" };
    let count = r.int(6, 18);
    let (direct, archived) = pick_units(count, r);
    let all: Vec<_> = (0..count).collect();
    let edges: Graph = all
        .iter()
        .map(|source| {
            let mut choices = all.clone();
            choices.remove(*source);
            r.shuffle(&mut choices);
            choices.truncate(r.choice(&[0, 0, 1, 1, 2, 3]));
            choices
                .into_iter()
                .map(|other| (other, mingw && !archived.contains(&other) && r.chance(0.25), r.chance(0.35)))
                .collect()
        })
        .collect();
    let num = r.int(1, 2);
    let roots: Nodes = r.sample(&all, num).into_iter().collect();
    let mut choose = |items: &[usize], p| -> Nodes { items.iter().copied().filter(|_| r.chance(p)).collect() };
    let forced = choose(&all, 0.06);
    let exported = choose(&all, 0.05);
    let plain = choose(&direct, 0.06);
    let initializers = choose(&all, 0.05);
    let strong = &(&(&roots | &forced) | &exported) | &initializers;
    let loaded = closure(&edges, &strong | &direct.iter().copied().collect(), &all.into_iter().collect(), true);
    let live = closure(&edges, &strong | &plain, &loaded, false);
    out.measured = loaded.len() - live.len();
    let mut expected: BTreeSet<_> = live.iter().map(|i| format!("node_{i}")).collect();
    let mut bridges = BTreeSet::new();
    for (i, row) in edges.iter().enumerate() {
        c.asm(&format!("node-{i}"), &source(c, i, row, plain.contains(&i)))?;
        if live.contains(&i) {
            for (j, (_, _, bridge)) in row.iter().enumerate() {
                if *bridge {
                    bridges.insert(format!("bridge_{i}_{j}"));
                }
            }
        }
    }
    let mut entry = ENTRY.to_owned();
    for i in &roots {
        entry.push_str(&format!("unsigned node_{i}(void);\n"));
    }
    entry.push_str("void mainCRTStartup(void) { unsigned sum = 0;\n");
    for i in &roots {
        entry.push_str(&format!("sum += node_{i}();\n"));
    }
    entry.push_str("ExitProcess(sum); }\n");
    let mut args = vec![];
    if mingw {
        args.push("/lldmingw".into());
    }
    args.extend(["/opt:ref".into(), "/opt:noicf".into()]);
    args.extend(forced.iter().map(|i| format!("/include:node_{i}")));
    args.extend(exported.iter().map(|i| format!("/export:node_{i}")));
    args.push(c.c("entry", &entry)?);
    if !initializers.is_empty() {
        let mut words = ".section .CRT$XCU,\"dr\"\n".to_owned();
        for i in &initializers {
            words.push_str(&format!(".quad node_{i}\n"));
        }
        args.push(c.asm("initializers", &words)?);
    }
    args.extend(direct.iter().map(|i| format!("node-{i}.obj")));
    if !archived.is_empty() {
        let members: Vec<_> = archived.iter().map(|i| format!("node-{i}.obj")).collect();
        args.push(c.archive("nodes.lib", &members, false)?);
    }
    args.push(c.kernel(&["ExitProcess"])?);
    c.manifest(serde_json::json!({"arch":c.arch,"mingw":mingw,"count":count,"edges":edges,"archived":archived,"entry_roots":roots,"forced":forced,"exported":exported,"plain":plain,"initializers":initializers,"loaded":loaded,"expected":live,"expected_bridges":bridges,"arguments":args}))?;
    expected.extend(bridges);
    let sum = roots.iter().map(|i| *i as u32 + 1).sum::<u32>();
    c.link_pair(&args, out, |image, _| {
        let names: BTreeSet<_> = c.symbols(image, r"(node_[0-9]+|bridge_[0-9]+_[0-9]+)")?.into_keys().collect();
        ensure!(names == expected, "expected {expected:?}, saw {names:?}");
        let (code, _) = c.execute(image)?;
        ensure!(code == sum, "expected {sum}, got {code}");
        Ok(())
    })
}
fn main() -> ExitCode {
    pe_shared::launch("gc-semantic-pe", exercise)
}

#[test]
fn extraction_precedes_collection() {
    let edges = vec![vec![(1, false, true), (2, true, false)], vec![], vec![]];
    let loaded = closure(&edges, Nodes::from([0]), &Nodes::from([0, 1, 2]), true);
    assert_eq!(loaded, Nodes::from([0, 1]));
    assert_eq!(closure(&edges, Nodes::from([1]), &loaded, false), Nodes::from([1]));
    assert_eq!(closure(&edges, Nodes::from([0]), &Nodes::from([0, 1, 2]), false), Nodes::from([0, 1, 2]));
}
