#![cfg(target_os = "linux")]

use bald_test_support_drivers::write_fixture;
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::io::{Seek, Write};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

use bald_test_support_drivers::output_with_timeout;
use bald_test_support_relink_program::rng::Rng;
use serde_json::{Value, json};

type Node = (&'static str, Vec<Option<usize>>);

fn oracle(code: &str, input: Value) -> Option<Value> {
    if Command::new("python3").arg("--version").output().is_err() {
        eprintln!("skipping native CTF oracle: python3 unavailable");
        return None;
    }
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/native_ctf_oracle.py");
    let mut stdin = tempfile::tempfile().unwrap();
    serde_json::to_writer(&mut stdin, &input).unwrap();
    stdin.flush().unwrap();
    stdin.rewind().unwrap();
    let driver = format!(
        r#"
import importlib.util, json, sys
from pathlib import Path
path = Path(sys.argv[1])
sys.path.insert(0, str(path.parent))
spec = importlib.util.spec_from_file_location("native_ctf_oracle", path)
oracle = importlib.util.module_from_spec(spec)
spec.loader.exec_module(oracle)
data = json.load(sys.stdin)
try:
{code}
except oracle.Unavailable as error:
    result = {{"unavailable": str(error)}}
print(json.dumps(result))
"#
    );
    let mut command = Command::new("python3");
    command.args(["-B", "-c", &driver]).arg(script).stdin(stdin);
    let (out, timed_out) = output_with_timeout(&mut command, Duration::from_secs(120));
    assert!(!timed_out && out.status.success(), "CTF oracle: {}\n{}", out.status, String::from_utf8_lossy(&out.stderr));
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    if let Some(reason) = result.get("unavailable") {
        eprintln!("skipping native CTF oracle: {reason}");
        return None;
    }
    Some(result)
}

fn chain(depth: usize, leaf: &'static str, reverse: bool) -> Vec<Node> {
    let mut nodes = vec![(leaf, vec![])];
    nodes.extend((0..depth).map(|i| ("pointer", vec![Some(i)])));
    if reverse {
        nodes.reverse();
        for (_, edges) in &mut nodes {
            for edge in edges.iter_mut().flatten() {
                *edge = depth - *edge;
            }
        }
    }
    nodes
}

fn refine(nodes: &[Node], colors: &[usize]) -> Vec<usize> {
    let mut intern = HashMap::new();
    nodes
        .iter()
        .map(|(shape, references)| {
            let key = (*shape, references.iter().map(|r| r.map(|r| colors[r])).collect::<Vec<_>>());
            let next = intern.len();
            *intern.entry(key).or_insert(next)
        })
        .collect()
}

fn slow_partition(nodes: &[Node]) -> Vec<usize> {
    let mut colors = vec![0; nodes.len()];
    loop {
        let refined = refine(nodes, &colors);
        if refined == colors {
            return refined;
        }
        colors = refined;
    }
}

fn graph(nodes: &[Node], root: usize) -> Value {
    json!({
        "nodes": nodes,
        "roots": (0..nodes.len()).map(|node| (node == root, node)).collect::<Vec<_>>(),
        "bindings": [("objects", "head", root)],
    })
}

#[test]
fn random_graphs_match_an_independent_fixed_point() {
    let mut rng = Rng::new(20261103);
    let mut graphs = Vec::new();
    for _ in 0..1200 {
        let nodes = rng.range(1, 65);
        graphs.push(
            (0..nodes)
                .map(|_| {
                    let shape = ["shape:0", "shape:1", "shape:2", "shape:3"][rng.range(0, 4) as usize];
                    let refs = (0..rng.range(0, 4))
                        .map(|_| rng.range(0, nodes + 1).checked_sub(1).map(|value| value as usize))
                        .collect();
                    (shape, refs)
                })
                .collect::<Vec<_>>(),
        );
    }
    let Some(actual) = oracle("    result = [oracle.exact_partition(nodes) for nodes in data]", json!(graphs)) else {
        return;
    };
    let classes: Vec<Vec<usize>> = serde_json::from_value(actual).unwrap();
    assert_eq!(classes.len(), graphs.len());
    for (trial, (nodes, classes)) in graphs.iter().zip(classes).enumerate() {
        assert_eq!(classes, slow_partition(nodes), "trial {trial}");
    }
}

fn signed_and_unsigned(depth: usize) -> Vec<Node> {
    let mut nodes = chain(depth, "signed int", false);
    let base = nodes.len();
    nodes.extend(chain(depth, "unsigned int", false).into_iter().map(|(shape, mut refs)| {
        for edge in refs.iter_mut().flatten() {
            *edge += base;
        }
        (shape, refs)
    }));
    nodes
}

#[test]
fn exact_classes_propagate_beyond_sixty_four_unfoldings() {
    let depth = 20000;
    let nodes = signed_and_unsigned(depth);
    let Some(result) = oracle("    result = oracle.exact_partition(data)", json!(nodes)) else { return };
    let colors: Vec<usize> = serde_json::from_value(result).unwrap();
    assert_ne!(colors[depth], colors[2 * depth + 1]);
    assert_eq!(colors.into_iter().collect::<BTreeSet<_>>().len(), 2 * (depth + 1));
}

#[test]
fn deep_root_and_binding_changes_are_detected() {
    let depth = 256;
    let nodes = signed_and_unsigned(depth);
    let (signed, unsigned) = (depth, 2 * depth + 1);
    let mut old = vec![0; nodes.len()];
    for _ in 0..64 {
        old = refine(&nodes, &old);
    }
    assert_eq!(old[signed], old[unsigned]);
    let left = graph(&nodes, signed);
    let right = graph(&nodes, unsigned);
    let Some(facts) = oracle("    result = oracle.joint_facts(data)", json!([left, right])) else { return };
    for key in ["types", "type_multiplicity"] {
        assert_eq!(facts[0][key], facts[1][key]);
    }
    for key in ["roots", "bindings"] {
        assert_ne!(facts[0][key], facts[1][key]);
    }
}

#[test]
fn duplicate_counts_cannot_hide_missing_classes_roots_or_bindings() {
    let graph = |count: usize, bind, root| {
        json!({
            "nodes": vec![("int", Vec::<usize>::new()); count],
            "roots": (0..count).map(|i| (root, i)).collect::<Vec<_>>(),
            "bindings": if bind && count > 0 { json!([["objects", "anchor", 0]]) } else { json!([]) },
        })
    };
    let temp = tempfile::tempdir().unwrap();
    let Some(result) = oracle(
        r#"
    class MemoryOracle:
        def graph(self, name):
            return data[0] if name == "expected" else self.actual
    reader = MemoryOracle()
    result = []
    for reader.actual in data[1]:
        try:
            oracle.compare(reader, "expected", "actual", Path(data[2]))
            result.append(None)
        except AssertionError as error:
            result.append(str(error))
"#,
        json!([
            graph(4, true, true),
            [
                graph(1, true, true),
                graph(5, true, true),
                graph(0, true, true),
                graph(1, false, true),
                graph(1, true, false)
            ],
            temp.path().join("counts"),
        ]),
    ) else {
        return;
    };
    assert_eq!(result[0], Value::Null);
    for index in 1..5 {
        assert!(result[index].is_string(), "{result}");
    }
}

#[test]
fn bisimilar_cycles_may_have_different_lengths() {
    let mut nodes = vec![("pointer", vec![Some(0)])];
    nodes.extend((0..10000).map(|i| ("pointer", vec![Some(1 + (i + 1) % 10000)])));
    let Some(result) = oracle("    result = sorted(set(oracle.exact_partition(data)))", json!(nodes)) else { return };
    assert_eq!(result, json!([0]));
}

#[test]
fn cycles_and_ordered_reference_slots_distinguish_types() {
    let size = 512;
    let mut nodes: Vec<_> = (0..2 * size)
        .map(|i| {
            let start = i / size * size;
            ("pointer", vec![Some(start + (i + 1) % size)])
        })
        .collect();
    nodes[size - 1].0 = "signed pointer";
    nodes[2 * size - 1].0 = "unsigned pointer";
    let Some(result) = oracle(
        "    result = [oracle.exact_partition(nodes) for nodes in data]",
        json!([
            nodes,
            [
                ("int", Vec::<usize>::new()),
                ("float", Vec::<usize>::new()),
                ("function", vec![0, 1]),
                ("function", vec![1, 0])
            ]
        ]),
    ) else {
        return;
    };
    assert_ne!(result[0][0], result[0][size]);
    assert_ne!(result[1][2], result[1][3]);
}

#[test]
fn a_hash_collision_does_not_establish_equality() {
    let Some(result) = oracle(
        r#"
    class Collision(str):
        def __hash__(self):
            return 0
    result = sorted(set(oracle.exact_partition([(Collision(shape), refs) for shape, refs in data])))
"#,
        json!([
            ("int", Vec::<usize>::new()),
            ("float", Vec::<usize>::new()),
            ("pointer", vec![0]),
            ("pointer", vec![1])
        ]),
    ) else {
        return;
    };
    assert_eq!(result, json!([0, 1, 2, 3]));
}

#[test]
fn joint_summaries_ignore_physical_type_order() {
    let left = chain(256, "int", false);
    let right = chain(256, "int", true);
    let make_graph = |nodes: Vec<Node>, root| {
        json!({"nodes": nodes, "roots": [(true, root)],
                                                   "bindings": [("objects", "head", root)]})
    };
    let Some(result) =
        oracle("    result = oracle.joint_facts(data)", json!([make_graph(left, 256), make_graph(right, 0)]))
    else {
        return;
    };
    assert_eq!(result[0], result[1]);
}

fn dictionary(records: &[u8], strings: &[u8]) -> Vec<u8> {
    let mut out = vec![0xf2, 0xdf, 4, 2];
    out.extend([0; 40]);
    out.extend_from_slice(&(records.len() as u32).to_le_bytes());
    out.extend_from_slice(&(strings.len() as u32).to_le_bytes());
    out.extend_from_slice(records);
    out.extend_from_slice(strings);
    out
}

fn words(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|word| word.to_le_bytes()).collect()
}

fn ctf_chain(depth: usize, reverse: bool) -> Vec<u8> {
    let mut records = Vec::new();
    for (i, (name, refs)) in chain(depth, "int", reverse).into_iter().enumerate() {
        let leaf = name == "int";
        let root = leaf || i == if reverse { 0 } else { depth };
        let kind = if leaf { 1 } else { 3 };
        let value = if leaf { 4 } else { refs[0].unwrap() as u32 + 1 };
        records.extend(words(&[u32::from(leaf), kind << 26 | u32::from(root) << 25, value]));
        if leaf {
            records.extend(words(&[0x01000020]));
        }
    }
    dictionary(&records, b"\0int\0")
}

fn enumeration(size: u32, slice: Option<(u16, u16)>) -> Vec<u8> {
    let mut records = words(&[1, 8 << 26 | 1 << 25 | 2, size, 6, 1, 8, 3]);
    if let Some((offset, width)) = slice {
        records.extend(words(&[0, 14 << 26 | 1 << 25, 2, 1]));
        records.extend(offset.to_le_bytes());
        records.extend(width.to_le_bytes());
    }
    dictionary(&records, b"\0enum\0A\0B\0")
}

fn archive(dictionary: &[u8], model: u64) -> Vec<u8> {
    let member = dictionary.len() + 8;
    let end = 56 + member.next_multiple_of(8);
    let mut bytes: Vec<_> = [0x8b47_f2a4_d762_3eeb, model, 1, end as u64, 56, 0, 0, member as u64]
        .into_iter()
        .flat_map(u64::to_le_bytes)
        .collect();
    bytes.extend_from_slice(dictionary);
    bytes.resize(end, 0);
    bytes.extend_from_slice(b".ctf\0");
    bytes
}

fn zlib_stored(payload: &[u8]) -> Vec<u8> {
    let len = u16::try_from(payload.len()).unwrap();
    let mut bytes = vec![0x78, 1, 1];
    bytes.extend(len.to_le_bytes());
    bytes.extend((!len).to_le_bytes());
    bytes.extend(payload);
    let (a, b) = payload.iter().fold((1u32, 0u32), |(a, b), &byte| {
        let a = (a + u32::from(byte)) % 65521;
        (a, (b + a) % 65521)
    });
    bytes.extend(((b << 16) | a).to_be_bytes());
    bytes
}

fn elf(payload: &[u8], elf32: bool, compressed: bool) -> Vec<u8> {
    let (header_size, section_size) = if elf32 { (52, 40) } else { (64, 64) };
    let mut data = vec![0; header_size];
    data[..7].copy_from_slice(&[0x7f, b'E', b'L', b'F', if elf32 { 1 } else { 2 }, 1, 1]);
    let mut put = |at: usize, width: usize, value: u64| {
        data[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
    };
    put(16, 2, 1);
    put(18, 2, if elf32 { 3 } else { 62 });
    put(20, 4, 1);
    for (at, value) in
        [(header_size - 12, header_size), (header_size - 6, section_size), (header_size - 4, 3), (header_size - 2, 2)]
    {
        put(at, 2, value as u64);
    }
    if compressed {
        if elf32 {
            data.extend(words(&[1, payload.len() as u32, 1]));
        } else {
            data.extend(words(&[1, 0, payload.len() as u32, 0, 1, 0]));
        }
        data.extend(zlib_stored(payload));
    } else {
        data.extend_from_slice(payload);
    }
    let names_at = data.len();
    let names = b"\0.ctf\0.shstrtab\0";
    data.extend_from_slice(names);
    let section_at = data.len().next_multiple_of(8);
    data.resize(section_at + 3 * section_size, 0);
    let mut put = |at: usize, width: usize, value: u64| {
        data[at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
    };
    let word = if elf32 { 4 } else { 8 };
    put(if elf32 { 32 } else { 40 }, word, section_at as u64);
    for (index, name, kind, flags, offset, size) in [
        (1, 1, 1, if compressed { 0x800 } else { 0 }, header_size, names_at - header_size),
        (2, 6, 3, 0, names_at, names.len()),
    ] {
        let at = section_at + index * section_size;
        put(at, 4, name);
        put(at + 4, 4, kind);
        put(at + 8, word, flags);
        put(at + 8 + 2 * word, word, offset as u64);
        put(at + 8 + 3 * word, word, size as u64);
        put(at + 16 + 4 * word, word, 1);
    }
    data
}

fn graph_of(path: &Path) -> Option<Value> {
    oracle("    result = oracle.Oracle().graph(Path(data))", json!(path))
}

fn shape(graph: &Value, index: usize) -> Value {
    serde_json::from_str(graph["nodes"][index][0].as_str().unwrap()).unwrap()
}

fn comparison(left: &Path, right: &Path, report: &Path) -> Option<Value> {
    oracle(
        r#"
    try:
        oracle.compare(oracle.Oracle(), Path(data[0]), Path(data[1]), Path(data[2]))
        result = None
    except AssertionError as error:
        result = str(error)
"#,
        json!([left, right, report]),
    )
}

#[test]
fn plain_enum_uses_the_int_model_size() {
    let temp = tempfile::tempdir().unwrap();
    let small = temp.path().join("small.ctf");
    let normal = temp.path().join("normal.ctf");
    for (path, size) in [(&small, 2), (&normal, 4)] {
        fs::write(path, enumeration(size, None)).unwrap();
        let Some(graph) = graph_of(path) else { return };
        assert_eq!(shape(&graph, 0), json!([8, "enum", 4, [["A", 1], ["B", 3]]]));
    }
    assert_eq!(comparison(&small, &normal, &temp.path().join("canonical")), Some(Value::Null));
}

#[test]
fn enum_slice_width_and_offset_are_observable() {
    let temp = tempfile::tempdir().unwrap();
    let base = write_fixture(temp.path().join("baseline.ctf"), enumeration(4, Some((2, 9))));
    let Some(graph) = graph_of(&base) else { return };
    let shape = shape(&graph, 1);
    assert_eq!(shape[3], json!([["A", 1], ["B", 3]]));
    let shape = shape.as_array().unwrap();
    assert_eq!(&shape[shape.len() - 4..], json!([1, 2, 9, "slice"]).as_array().unwrap());
    assert_eq!(graph["nodes"][1][1], json!([0]));
    for (offset, width) in [(2, 10), (3, 9)] {
        let path = write_fixture(
            temp.path().join(format!("slice-{offset}-{width}.ctf")),
            enumeration(4, Some((offset, width))),
        );
        assert!(comparison(&base, &path, &temp.path().join("mutation")).unwrap().is_string());
    }
}

#[test]
fn pointer_width_distinguishes_identical_target_graphs() {
    let temp = tempfile::tempdir().unwrap();
    let left = temp.path().join("ilp32.ctf");
    let right = temp.path().join("lp64.ctf");
    for (path, model) in [(&left, 1), (&right, 2)] {
        fs::write(path, archive(&ctf_chain(1, false), model)).unwrap();
    }
    let (Some(a), Some(b)) = (graph_of(&left), graph_of(&right)) else { return };
    assert_eq!(a["nodes"][0], b["nodes"][0]);
    assert_eq!(a["nodes"][1][1], b["nodes"][1][1]);
    assert_eq!(shape(&a, 1), json!([3, "", 4]));
    assert_eq!(shape(&b, 1), json!([3, "", 8]));
    assert!(comparison(&left, &right, &temp.path().join("mutation")).unwrap().is_string());
}

#[test]
fn elf_model_inference_rejects_contradictory_archives() {
    let temp = tempfile::tempdir().unwrap();
    let mut raw = ctf_chain(1, false);
    raw[3] |= 8;
    for (elf32, model, width) in [(true, 1, 4), (false, 2, 8)] {
        let path = write_fixture(temp.path().join(format!("raw-{model}.o")), elf(&raw, elf32, false));
        let Some(graph) = graph_of(&path) else { return };
        assert_eq!(shape(&graph, 1), json!([3, "", width]));
        for compressed in [false, true] {
            let good = temp.path().join(format!("good-{model}-{compressed}.o"));
            let bad = temp.path().join(format!("bad-{model}-{compressed}.o"));
            fs::write(&good, elf(&archive(&raw, model), elf32, compressed)).unwrap();
            fs::write(&bad, elf(&archive(&raw, 3 - model), elf32, compressed)).unwrap();
            let Some(result) = oracle(
                r#"
    result = [oracle.elf_ctf_model(Path(data[0]))]
    try:
        oracle.Oracle().graph(Path(data[1]))
        result.append(None)
    except AssertionError as error:
        result.append(str(error))
"#,
                json!([good, bad]),
            ) else {
                return;
            };
            assert_eq!(result[0], model);
            assert!(result[1].as_str().unwrap().contains("contradicts ELF model"), "{result}");
        }
    }
}

#[test]
fn dictionary_scopes_keep_private_associations() {
    let temp = tempfile::tempdir().unwrap();
    let fixture = write_fixture(
        temp.path().join("gnu-conflicts.ctf"),
        include_bytes!("../../../bald-ctf-read/tests/fixtures/gnu-conflicts.ctf"),
    );
    let Some(graph) = graph_of(&fixture) else { return };
    let scopes = graph["scopes"].as_array().unwrap();
    assert_eq!(scopes.len(), 3);
    let parents: Vec<_> = scopes.iter().enumerate().filter(|(_, scope)| scope["parent_name"].is_null()).collect();
    let [(parent, parent_scope)] = parents.as_slice() else { panic!("{parents:?}") };
    let mut private = HashMap::new();
    for scope in scopes.iter().filter(|scope| !scope["parent_name"].is_null()) {
        assert_eq!(scope["parent"], *parent);
        assert_eq!(scope["parent_name"], parent_scope["name"]);
        for binding in scope["bindings"].as_array().unwrap() {
            let node = &binding[2];
            assert_eq!(binding[0], "objects");
            assert!(scope["roots"].as_array().unwrap().contains(&json!([true, node])));
            private.insert(binding[1].as_str().unwrap(), (scope["cuname"].as_str().unwrap(), node));
        }
    }
    assert_eq!(private.len(), 2);
    assert!(private["a"].0.ends_with("a.c"));
    assert!(private["b"].0.ends_with("b.c"));
    assert_ne!(private["a"].1, private["b"].1);
    for key in ["roots", "bindings"] {
        let combined =
            scopes.iter().flat_map(|scope| scope[key].as_array().unwrap().iter().cloned()).collect::<Vec<_>>();
        assert_eq!(graph[key], json!(combined));
    }
}

#[test]
fn deep_reordered_gnu_ctf_decodes_without_python_recursion() {
    let temp = tempfile::tempdir().unwrap();
    let left = temp.path().join("ordered.ctf");
    let right = temp.path().join("reordered.ctf");
    fs::write(&left, ctf_chain(4096, false)).unwrap();
    fs::write(&right, ctf_chain(4096, true)).unwrap();
    let report = temp.path().join("deep");
    let Some(result) = comparison(&left, &right, &report) else { return };
    assert_eq!(result, Value::Null);
    let facts: Value = serde_json::from_slice(&fs::read(report.with_extension("gnu.json")).unwrap()).unwrap();
    assert_eq!(facts["types"].as_array().unwrap().len(), 4097);
}
