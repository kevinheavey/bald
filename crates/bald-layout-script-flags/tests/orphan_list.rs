use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_flags::list::{Entry, List, START};

#[test]
fn insertions_match_a_vector() {
    for seed in 1..200u32 {
        let commands = seed as usize % 5;
        let mut list = List::new(commands);
        let mut nodes: Vec<usize> = (0..commands).map(List::command).collect();
        let mut state = seed;
        for index in 0..40 {
            state = state.wrapping_mul(1_103_515_245).wrapping_add(12345);
            let at = (state >> 16) as usize % (nodes.len() + 1);
            let place = if at == 0 { START } else { nodes[at - 1] };
            nodes.insert(at, list.insert(place, OutputSectionId::from_u32(index)));
        }
        assert_eq!(list.nodes().collect::<Vec<_>>(), nodes);
        for (at, &node) in nodes.iter().enumerate() {
            assert!(list.after(node).eq(nodes[at + 1..].iter().copied()));
            assert!(list.before(node).eq(nodes[..at].iter().rev().copied()));
            assert_eq!(matches!(list.entry(node), Entry::Command(_)), node <= commands);
            let command = nodes[..=at].iter().rfind(|&&node| node <= commands).copied();
            for &end in nodes.iter().filter(|&&end| end <= commands) {
                let expected = if command.unwrap_or(START) <= end { node } else { end };
                assert_eq!(list.earlier(node, end), expected);
            }
        }
    }
}
