//! Enumerate all partitions, including non-maximal folds. A node has a
//! two-valued label and either no edge or a call to any node with delta 0/1.
use bald_validate_bindings::Bindings;
use bald_validate_elf::{Elf, ReadError, Rela, Section, Symbol};
use bald_validate_icf::locate;
use bald_validate_invocation::Icf;

const NAMES: [&[u8]; 3] = [b"a", b"b", b"c"];
const PARTITIONS: [[usize; 3]; 5] = [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Node {
    label: u8,
    edge: Option<(usize, i64)>,
}

// Follow each folded pair in lockstep. After nine steps a pair must
// repeat. This uses no ELF addresses, relocation parsing or byte masking.
fn compatible(graph: [Node; 3], class: [usize; 3], pins: usize) -> bool {
    for i in 0..3 {
        for j in 0..i {
            if class[i] != class[j] {
                continue;
            }
            let (mut a, mut b) = (i, j);
            for _ in 0..9 {
                if a == b {
                    break;
                }
                if pins & ((1 << a) | (1 << b)) != 0 || class[a] != class[b] || graph[a].label != graph[b].label {
                    return false;
                }
                match (graph[a].edge, graph[b].edge) {
                    (None, None) => break,
                    (Some((x, d)), Some((y, e))) if d == e => (a, b) = (x, y),
                    _ => return false,
                }
            }
        }
    }
    true
}

fn elf(kind: u16) -> Elf<'static> {
    let section = Section {
        name: b"",
        kind: 0,
        flags: 0,
        addr: 0,
        offset: 0,
        size: 0,
        align: 0,
        entsize: 0,
        link: 0,
        info: 0,
        data: &[],
    };
    let symbol = Symbol { name: b"", bind: 0, kind: 0, vis: 0, section: 0, value: 0, size: 0 };
    Elf { kind, entry: 0, phoff: 0, sections: vec![section], segments: vec![], symbols: vec![symbol], relas: vec![] }
}

#[test]
fn three_function_call_graphs() {
    let dead = Default::default();
    for code in 0..14usize.pow(3) {
        let graph = std::array::from_fn(|i| {
            let n = code / 14usize.pow(i as u32) % 14;
            Node { label: (n % 2) as u8, edge: (n < 12).then_some((n / 4, (n / 2 % 2) as i64)) }
        });
        let bodies = [0, 1, 2].map(|i| {
            // RELA overwrites the four poison bytes when a call is present.
            let p = if graph[i].edge.is_some() { i as u8 } else { 0 };
            [0xe8, p, p, p, p, 0x90 + graph[i].label]
        });
        let mut obj = elf(1);
        let text = Section { name: b".text", kind: 1, flags: 6, align: 1, size: 6, ..obj.sections[0] };
        for (i, node) in graph.iter().enumerate() {
            let section = i + 1;
            obj.sections.push(Section { data: &bodies[i], ..text });
            obj.symbols.push(Symbol { name: NAMES[i], bind: 1, kind: 2, section, size: 6, ..obj.symbols[0] });
            if let Some((target, delta)) = node.edge {
                obj.relas.push(Rela { section, offset: 1, kind: 4, symbol: target + 1, addend: delta - 4 });
            }
        }
        let mut bindings = Bindings::default();
        bindings.add(0, &obj, &dead).unwrap();
        let objects = [obj];
        for class in PARTITIONS {
            let count = class[2].max(class[1]) + 1;
            let mut image = elf(2);
            image.sections.push(Section { addr: 4096, size: count as u64 * 6, data: &[0; 18][..count * 6], ..text });
            for (i, &slot) in class.iter().enumerate() {
                image.symbols.push(Symbol { section: 1, value: 4096 + 6 * slot as u64, ..objects[0].symbols[i + 1] });
            }
            for pins in 0..8 {
                let unique: Vec<_> = (0..3).filter(|i| pins & (1 << i) != 0).map(|i| NAMES[i]).collect();
                let result =
                    locate(&objects, &image, &bindings, &dead, Icf::All, &unique, bald_validate_icf::Layout::Packed);
                if compatible(graph, class, pins) {
                    let map = result.unwrap();
                    assert_eq!(map.folded.len(), 3 - count);
                    for (i, &slot) in class.iter().enumerate() {
                        assert_eq!(map.locations[&(0, i + 1)].address, 4096 + 6 * slot as u64);
                    }
                } else {
                    assert!(matches!(result, Err(ReadError::Malformed(_))), "{graph:?} {class:?} {pins}: {result:?}");
                }
            }
        }
    }
}
