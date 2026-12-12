use super::{Node, lookup};

// Double-array transitions for -a, -ab, -abc and --a. An exact or
// longer match in one grammar must leave the other short matches intact.
const fn fixture() -> [Node; 104] {
    let mut nodes = [(0, 0, 0, 0, 0, 0); 104];
    nodes[45] = (1, 1, 0, 0, 0, 0);
    nodes[46] = (46, 2, 0, 0, 0, 0);
    nodes[98] = (46, 3, 0b0001, 0b1111, 0, 0);
    nodes[99] = (47, 0, 0b0110, 0, 0b1001, 0);
    nodes[101] = (99, 4, 0b0010, 0b0101, 0, 0);
    nodes[103] = (102, 0, 0b1010, 0, 0, 0);
    nodes
}

#[kani::proof]
#[kani::unwind(9)]
fn lookup_matches_each_grammar_independently() {
    const NODES: [Node; 104] = fixture();
    let input = kani::any::<[u8; 6]>().map(|b| b & 127);
    let n = kani::any_where(|n: &usize| *n <= 6);
    let coff: bool = kani::any();
    let arg = std::str::from_utf8(&input[..n]).unwrap();
    let (matched, short) = lookup(&NODES, arg, coff);
    let canonical = input.map(|b| if coff && b.is_ascii_uppercase() { b + 32 } else { b });
    let word = &canonical[..n];
    for bit in [1u8, 2, 4, 8] {
        let exact = (word == b"-a" && bit == 1)
            || (word == b"-ab" && bit == 2)
            || (word == b"-abc" && matches!(bit, 2 | 8))
            || (word == b"--a" && matches!(bit, 2 | 4));
        let joined = word.starts_with(b"-a") && n > 2;
        let longer = word.starts_with(b"-ab") && n > 3 && matches!(bit, 1 | 4);
        let equals = word.starts_with(b"--a=") && matches!(bit, 1 | 8);
        assert!((matched & bit != 0) == (exact || joined || equals));
        assert!((short & bit != 0) == (joined && !exact && !longer));
    }
    assert!((matched | short) < 16);
    kani::cover!(word == b"-abc" && short == 0, "exact supersedes joined");
    kani::cover!(word == b"-abx" && short == 10, "only two grammars have longer joined prefixes");
    kani::cover!(coff && arg == "--A=x" && matched == 9, "case folded equals");
}
