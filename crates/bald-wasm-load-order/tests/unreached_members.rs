//! Members the link selected that wasm-ld would not extract.
use bald_wasm_load_order::load_order::order;
use bald_wasm_load_order_types::Input;
use bald_wasm_load_symbols::{Symbol, Symbols};

fn table(files: &[&[(usize, bool)]]) -> Symbols {
    let mut symbols = Symbols::default();
    for (file, list) in files.iter().enumerate() {
        let mut file = symbols.start(file);
        for &(id, definition) in *list {
            file.push(Symbol::new(id, 0, definition));
        }
    }
    symbols
}

#[test]
fn members_another_member_supersedes_are_unreached() {
    // Names: 0 x, 1 y. Object 0 needs y, then x. Member 0 (object 1),
    // selected for x, defines x; member 1 (object 2) defines y and x.
    let symbols = table(&[&[(1, false), (0, false)], &[(0, true)], &[(1, true), (0, true)]]);
    let definitions: [&[usize]; 2] = [&[0], &[1, 0]];
    let input = Input {
        trace: false,
        eager: 1,
        positions: &[0, 0],
        definitions: &definitions,
        provider: &|id| Some(id),
        members: &[Some(1), Some(2)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        met: &[],
        met_names: &std::collections::HashSet::new(),
        groups: None,
        bitcode_members: &[None, None],
        selected_for: &[Some(0), Some(1)],
        roots: &[],
        complete: false,
        generated: &[],
        active: &[true; 3],
        names: 2,
        libraries: &[],
        variants: &[],
    };
    for input in [Input { complete: true, ..input }, input] {
        let order = order(&input);
        assert_eq!(order.unreached, [0]);
        assert_eq!(order.list.0, [2, 0, 1]);
    }
}

#[test]
fn members_only_unreached_members_need_are_unreached() {
    // Names: 0 f, 1 g, 2 h, 3 x. Object 0 needs f; -u g follows. The
    // link selected member 0 (object 1) for g, member 1 (object 2) for
    // the h it needs and member 2 (object 3) for f, which defines g
    // too. wasm-ld extracts only member 2; member 3 (object 4), selected
    // for a name nothing refers to, such as an LTO runtime call, stays.
    let symbols = table(&[
        &[(0, false)],
        &[(1, true), (2, false)],
        &[(2, true), (3, true)],
        &[(0, true), (1, true), (3, true)],
        &[(4, true)],
    ]);
    let definitions: [&[usize]; 4] = [&[1], &[2, 3], &[0, 1, 3], &[4]];
    let input = Input {
        trace: false,
        eager: 1,
        positions: &[1, 1, 1, 1],
        definitions: &definitions,
        provider: &|id| [Some(2), Some(0), Some(1), Some(1), Some(3)][id],
        members: &[Some(1), Some(2), Some(3), Some(4)],
        symbols: &symbols,
        bitcode: &Symbols::default(),
        bitcode_positions: &[],
        met: &[],
        met_names: &std::collections::HashSet::new(),
        groups: None,
        bitcode_members: &[None; 4],
        selected_for: &[Some(1), Some(2), Some(0), Some(4)],
        roots: &[1],
        complete: false,
        generated: &[],
        active: &[true; 5],
        names: 5,
        libraries: &[],
        variants: &[],
    };
    assert_eq!(order(&input).unreached, [0, 1]);
}

#[test]
fn unreached_members_can_refer_to_each_other() {
    // Names: 0 f, 1 g, 2 h, 3 i. Object 0 needs f; -u g follows. Member 0
    // (object 1), selected for g, needs h. Members 1 and 2 (objects 2 and 3)
    // define h and i, and each needs the other's. Member 3 (object 4), for f,
    // defines g too, so wasm-ld extracts only that one.
    let definitions: [&[usize]; 4] = [&[1], &[2], &[3], &[0, 1]];
    let unreached = |object: &[(usize, bool)]| {
        let symbols = table(&[
            object,
            &[(1, true), (2, false)],
            &[(2, true), (3, false)],
            &[(3, true), (2, false)],
            &[(0, true), (1, true)],
        ]);
        order(&Input {
            trace: false,
            eager: 1,
            positions: &[1; 4],
            definitions: &definitions,
            provider: &|id| [Some(3), Some(0), Some(1), Some(2)][id],
            members: &[Some(1), Some(2), Some(3), Some(4)],
            symbols: &symbols,
            bitcode: &Symbols::default(),
            bitcode_positions: &[],
            met: &[],
            met_names: &std::collections::HashSet::new(),
            groups: None,
            bitcode_members: &[None; 4],
            selected_for: &[Some(1), Some(2), Some(3), Some(0)],
            roots: &[1],
            complete: false,
            generated: &[],
            active: &[true; 5],
            names: 4,
            libraries: &[],
            variants: &[],
        })
        .unreached
    };
    assert_eq!(unreached(&[(0, false)]), [0, 1, 2]);
    // One reference from outside keeps both.
    assert_eq!(unreached(&[(0, false), (3, false)]), [0]);
}
