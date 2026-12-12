//! Compare GNU-mode identical code folding with a structural partition model.
use anyhow::{Context, Result, ensure};
use bald_test_support_fuzz::{Case, Rng, checked, finding, run, semantic_native};
use bald_test_support_lld::{Flavor, reference_lld_path};
use serde::Serialize;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    path::Path,
};

#[derive(Clone, Debug, Serialize)]
struct Spec {
    kind: &'static str,
    body: usize,
    edges: Vec<(usize, i32, &'static str)>,
    literal: Option<(&'static str, i32)>,
}
struct Graph {
    types: Vec<Spec>,
    items: Vec<Spec>,
    kinds: Vec<usize>,
    significant: BTreeSet<usize>,
}
impl Graph {
    fn new(r: &mut Rng, safe: bool) -> Self {
        let count = r.int(5, 9);
        let mut types = vec![];
        for kind in ["text", "data"] {
            types.push(Spec { kind, body: r.below(4), edges: vec![], literal: None });
        }
        types.push(Spec {
            kind: "text",
            body: r.below(4),
            edges: vec![(0, r.choice(&[-1, 0, 1, 4]), r.choice(&["abs64", "abs32", "pc32"]))],
            literal: Some(("equal-literal", 0)),
        });
        while types.len() < count {
            types.push(Spec {
                kind: if r.chance(0.7) { "text" } else { "data" },
                body: r.below(4),
                edges: (0..r.int(0, 3))
                    .map(|_| {
                        (r.below(count), r.choice(&[-1, 0, 0, 1, 4]), r.choice(&["abs64", "abs64", "abs32", "pc32"]))
                    })
                    .collect(),
                literal: r.chance(0.45).then(|| {
                    (r.choice(&["equal-literal", "other-literal", "third-literal"]), r.choice(&[-1, 0, 0, 1]))
                }),
            });
        }
        let mut groups = vec![];
        let mut items = vec![];
        let mut kinds = vec![];
        for (i, spec) in types.iter().enumerate() {
            let n = match i {
                0 => 3,
                1 | 2 => 2,
                _ => r.int(1, 3),
            };
            groups.push((items.len()..items.len() + n).collect::<Vec<_>>());
            items.extend(std::iter::repeat_n(spec.clone(), n));
            kinds.extend(std::iter::repeat_n(i, n));
        }
        let mut significant = BTreeSet::new();
        if safe {
            significant.insert(0);
            for (i, s) in items.iter().enumerate() {
                if kinds[i] != 0 && s.kind == "text" && r.chance(0.18) {
                    significant.insert(i);
                }
            }
        }
        for (i, item) in items.iter_mut().enumerate() {
            for (target, _, _) in &mut item.edges {
                let start = usize::from(safe && *target == 0 && kinds[i] == 2);
                *target = r.choice(&groups[*target][start..]);
            }
        }
        Self { types, items, kinds, significant }
    }
    fn name(&self, i: usize) -> String {
        let prefix = if self.items[i].kind == "text" { "node" } else { "data" };
        format!("{prefix}_{i}")
    }
    fn model(&self, safe: bool) -> Vec<usize> {
        // Assign a unique key to each ineligible symbol. Eligible symbols first
        // agree on bytes and relocation forms, then on their target classes.
        let bases = self
            .items
            .iter()
            .enumerate()
            .map(|(i, s)| {
                let unique = safe && (s.kind == "data" || self.significant.contains(&i));
                (unique.then_some(i), s.kind, s.body, s.edges.iter().map(|e| e.2).collect::<Vec<_>>(), s.literal)
            })
            .collect::<Vec<_>>();
        let mut ids = intern(bases.iter());
        loop {
            let next = intern(
                self.items
                    .iter()
                    .enumerate()
                    .map(|(i, s)| (&bases[i], s.edges.iter().map(|&(j, a, _)| (ids[j], a)).collect::<Vec<_>>())),
            );
            if ids == next {
                return ids;
            }
            ids = next;
        }
    }
    fn emit(&self, i: usize, out: &mut String) -> Result<()> {
        let name = self.name(i);
        let s = &self.items[i];
        if s.kind == "text" {
            writeln!(
                out,
                ".section .text.{name},\"ax\",@progbits\n.p2align 4\n.globl {name}\n.type {name}, @function\n{name}:\n  mov ${}, %eax\n  ret",
                s.body + 1
            )?;
        } else {
            writeln!(
                out,
                ".section .rodata.{name},\"a\",@progbits\n.p2align 3\n.globl {name}\n.type {name}, @object\n{name}:\n  .long {}\n  .long {}",
                s.body + 17,
                0x49cf0000 + s.body
            )?;
        }
        let add = |n: i32| if n == 0 { String::new() } else { format!("{n:+}") };
        for &(j, n, style) in &s.edges {
            let directive = match style {
                "abs64" => ".quad",
                "abs32" => ".long",
                "pc32" => ".long 0\n  .reloc .-4, R_X86_64_PC32,",
                _ => unreachable!(),
            };
            writeln!(out, "  {directive} {}{}", self.name(j), add(n))?;
        }
        if let Some((_, n)) = s.literal {
            writeln!(out, "  .quad .Lliteral_{i}{}", add(n))?;
        }
        writeln!(out, ".size {name}, .-{name}")?;
        if let Some((value, _)) = s.literal {
            writeln!(out, ".section .rodata.str1.1,\"aMS\",@progbits,1\n.Lliteral_{i}:\n  .asciz \"{value}\"")?;
        }
        if self.significant.contains(&i) {
            writeln!(out, ".addrsig_sym {name}")?;
        }
        Ok(())
    }
    fn entry(&self) -> Result<(String, i32)> {
        let mut src = String::from(
            ".addrsig\n.section .text.entry,\"ax\",@progbits\n.globl _start\n.type _start, @function\n_start:\n  xor %ebx, %ebx\n",
        );
        let mut sum = 0;
        for (i, s) in self.items.iter().enumerate() {
            let weight = i % 7 + 1;
            let name = self.name(i);
            let extra = if s.kind == "text" {
                writeln!(src, "  call {name}")?;
                1
            } else {
                writeln!(src, "  mov {name}(%rip), %eax")?;
                17
            };
            sum += weight * (s.body + extra);
            writeln!(src, "  imul ${weight}, %eax\n  add %eax, %ebx")?;
        }
        src.push_str("  mov %ebx, %edi\n  mov $60, %eax\n  syscall\n.size _start, .-_start\n");
        Ok((src, (sum & 255) as i32))
    }
}
fn intern<T: Ord>(keys: impl Iterator<Item = T>) -> Vec<usize> {
    let mut ids = BTreeMap::new();
    keys.map(|key| {
        let next = ids.len();
        *ids.entry(key).or_insert(next)
    })
    .collect()
}
fn assemble(c: &Case, stem: &str, source: &str) -> Result<String> {
    let obj = format!("{stem}.o");
    let src = format!("{stem}.s");
    c.write(&src, source)?;
    checked(c.cmd("clang").args(["-c", &src, "-o", &obj]), 10, false)?;
    Ok(obj)
}
fn case(c: &Case, r: &mut Rng) -> Result<()> {
    let safe = c.index % 2 == 1;
    let mode = if safe { "safe" } else { "all" };
    let graph = Graph::new(r, safe);
    let mut groups = vec![String::from(".addrsig\n"); r.int(1, 3)];
    let mut order = (0..graph.items.len()).collect::<Vec<_>>();
    r.shuffle(&mut order);
    for (g, i) in (0..groups.len()).cycle().zip(order) {
        graph.emit(i, &mut groups[g])?;
    }
    let (src, exit) = graph.entry()?;
    let mut inputs = vec![assemble(c, "entry", &src)?];
    for (i, group) in groups.iter().enumerate() {
        inputs.push(assemble(c, &format!("items-{i}"), group)?);
    }
    let model = graph.model(safe);
    let names = (0..graph.items.len()).map(|i| graph.name(i)).collect::<Vec<_>>();
    let mut partition = BTreeMap::<usize, Vec<_>>::new();
    for (name, &id) in names.iter().zip(&model) {
        partition.entry(id).or_default().push(name);
    }
    let mut partition = partition.into_values().collect::<Vec<_>>();
    partition.sort();
    let items=graph.items.iter().enumerate().map(|(i,s)|json!({
        "index":i,"type":graph.kinds[i],"kind":s.kind,"body":s.body,"literal":s.literal,
        "edges":s.edges.iter().map(|&(target,addend,style)|json!({"target":target,"addend":addend,"style":style})).collect::<Vec<_>>()
    })).collect::<Vec<_>>();
    c.write(
        "manifest.json",
        serde_json::to_vec_pretty(&json!({
            "types":graph.types,"items":items,"mode":mode,"significant":graph.significant,
            "expected_partition":partition,"expected_exit":exit,"inputs":inputs,"coverage":{(mode):true}
        }))?,
    )?;
    let link = |tool: &Path, name: &str, flags: &[&str], candidate: bool| -> Result<()> {
        checked(
            c.cmd(tool)
                .arg(format!("--icf={mode}"))
                .args(["--build-id=none", "-e", "_start"])
                .args(flags)
                .args(["-o", name])
                .args(&inputs),
            10,
            candidate,
        )?;
        let report = checked(c.cmd("readelf").args(["-sW", name]), 10, candidate)?;
        let text = String::from_utf8_lossy(&report.stdout);
        let addresses = text
            .lines()
            .filter_map(|line| {
                let fields = line.split_whitespace().collect::<Vec<_>>();
                if fields.len() < 8 {
                    return None;
                }
                Some((*fields.last()?, u64::from_str_radix(fields[1], 16).ok()?))
            })
            .collect::<BTreeMap<_, _>>();
        let values = names
            .iter()
            .map(|key| addresses.get(key.as_str()).with_context(|| format!("missing {key} in {name}")))
            .collect::<Result<Vec<_>>>()?;
        if candidate {
            let actual = intern(values.into_iter());
            ensure!(actual == model, "partition mismatch for {names:?}: Bald {actual:?}, model {model:?}");
        }
        let status = run(&mut c.program(name), 10)?.status;
        ensure!(status.code() == Some(exit), "{name} exited {status}, expected {exit}");
        Ok(())
    };
    link(&reference_lld_path(Flavor::LdLld), "lld-program", &[], false)?;
    if !safe {
        link(Path::new("ld.gold"), "gold-program", &["--icf-iterations=16"], false)?;
    }
    link(&c.linker(true)?, "bald-program", &["--no-fork", "--emit-relocs"], true).map_err(finding)
}
fn main() {
    semantic_native("semantic ICF", &["clang", "ld.gold", "readelf"], case)
}
#[test]
fn safe_keeps_significant_functions_and_data_separate() {
    for safe in [false, true] {
        let g = Graph::new(&mut Rng::new(42), safe);
        let ids = g.model(safe);
        assert_eq!(ids[0] == ids[1], !safe);
        assert_eq!(ids[1], ids[2]);
        assert_eq!(ids[3] == ids[4], !safe);
    }
}
