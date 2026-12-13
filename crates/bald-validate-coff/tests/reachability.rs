//! One entry and three COMDATs. The independent oracle only enumerates
//! paths of length at most three, sufficient even with cycles or self-edges.
use bald_validate_coff::{Id, Inputs};

fn graph(edges: usize) -> Vec<u8> {
    // Four section headers, four 16-byte bodies, then REL32 records.
    let mut raw = vec![0; 244];
    raw[..4].copy_from_slice(&[0x64, 0x86, 4, 0]);
    for i in 0..4 {
        let h = 20 + 40 * i;
        raw[h..h + 5].copy_from_slice(b".text");
        raw[h + 16] = 16;
        raw[h + 20] = (180 + 16 * i) as u8;
        let start = raw.len() as u32;
        raw[h + 24..h + 28].copy_from_slice(&start.to_le_bytes());
        let flags = if i == 0 { 0x60500020u32 } else { 0x60501020 };
        raw[h + 36..h + 40].copy_from_slice(&flags.to_le_bytes());
        for j in 0..3 {
            if edges & (1 << (3 * i + j)) != 0 {
                raw[h + 32] += 1;
                raw.extend((4 * j as u32).to_le_bytes());
                raw.extend((3 * j as u32 + 3).to_le_bytes());
                raw.extend(4u16.to_le_bytes());
            }
        }
    }
    let offset = raw.len() as u32;
    raw[8..12].copy_from_slice(&offset.to_le_bytes());
    raw[12] = 10;
    for i in 0..4 {
        if i != 0 {
            raw.extend(*b".text\0\0\0");
            raw.extend([0, 0, 0, 0, i + 1, 0, 0, 0, 3, 1]);
            raw.extend([16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, i + 1, 0, 1, 0, 0, 0]);
            raw.push(b'a' + i);
            raw.extend([0; 7]);
        } else {
            raw.extend([0, 0, 0, 0, 4, 0, 0, 0]);
        }
        raw.extend([0, 0, 0, 0, i + 1, 0, 0x20, 0, 2, 0]);
    }
    raw.extend(19u32.to_le_bytes());
    raw.extend(b"mainCRTStartup\0");
    raw
}

#[test]
fn every_three_node_dependency_graph_and_root_subset() {
    for edges in 0..4096usize {
        let data = [graph(edges)];
        let mut inputs = Inputs::parse(&data).unwrap();
        let (dead, folded) = inputs.optimize(false).unwrap();
        assert_eq!(folded, 0);
        assert_eq!(dead + inputs.parts.len(), 4);
        let edge = |i: usize, j: usize| edges & (1usize << (3 * i + j - 1)) != 0;
        for t in 1..=3 {
            let reachable =
                edge(0, t) || (1..=3).any(|a| edge(0, a) && (edge(a, t) || (1..=3).any(|b| edge(a, b) && edge(b, t))));
            assert_eq!(inputs.parts.iter().any(|p| p.id == Id(0, t + 1)), reachable, "edges {edges:#x}, node {t}");
        }
    }
}

#[test]
fn equal_bytes_with_distinct_relocations_must_stay_separate() {
    let data = [graph(0b100_010_001_111)];
    let mut inputs = Inputs::parse(&data).unwrap();
    assert_eq!(inputs.optimize(true).unwrap(), (0, 0));
    let data = [graph(7)];
    let mut inputs = Inputs::parse(&data).unwrap();
    assert_eq!(inputs.optimize(true).unwrap(), (0, 2));
}
