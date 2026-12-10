use std::collections::{BTreeMap, BTreeSet};

const LLVM: &str = include_str!("data/llvm-options.txt");
const ROLES: &str = include_str!("data/input-roles.txt");
const EFFECTS: &str = include_str!("data/option-effects.txt");

// Keep additions explicit so a name lost from either inventory fails this comparison.
const BALD_ONLY: &str = "--cache --dependency-file --fork --help-all --help-hidden --incremental --lto-adapter \
    --lto-backend --lto-library --no-fork --no-incremental --no-threads --no-warnings --output --perf --repro \
    --stats --time --time-trace -dependency-file -fork -h -mwasm32 -mwasm64 -no-fork -perf -repro";
const EXTRA_SEPARATE: &str = "--allow-undefined-file --features --global-base --lto-CGO --lto-O --lto-obj-path \
    --lto-partitions --thinlto-cache-dir --thinlto-object-suffix-replace --thinlto-prefix-replace -features";

fn lines(text: &str) -> impl Iterator<Item = &str> {
    text.lines().filter(|line| !line.starts_with('#'))
}

#[test]
fn pinned_llvm_operands_and_aliases_match_the_reviewed_wasm_inventory() {
    let mut exact = BTreeSet::new();
    let mut llvm = BTreeMap::new();
    let mut aliases = BTreeMap::new();
    let effects: BTreeMap<_, _> = lines(EFFECTS)
        .flat_map(|line| {
            let (family, words) = line.split_once(' ').unwrap();
            words.split_whitespace().map(move |word| (word, family))
        })
        .collect();
    for line in lines(LLVM) {
        let mut fields = line.split_whitespace();
        let target = fields.next().unwrap();
        let separate = match fields.next().unwrap() {
            "separate" | "joined-or-separate" => true,
            "flag" | "joined" | "commajoined" => false,
            form => panic!("unknown LLVM operand form {form}"),
        };
        for spelling in fields {
            assert!(exact.insert(spelling), "duplicate LLVM spelling {spelling}");
            let name = spelling.strip_suffix('=').unwrap_or(spelling);
            *llvm.entry(name).or_insert(false) |= separate;
            if let Some(&family) = effects.get(name)
                && let Some(prior) = aliases.insert(target, family)
            {
                assert_eq!(prior, family, "LLVM alias {spelling} for {target}");
            }
        }
    }
    let roles: BTreeMap<_, _> = lines(ROLES)
        .map(|line| {
            let (role, name) = line.split_once(' ').unwrap();
            (name, role == "value")
        })
        .collect();
    let extras: BTreeSet<_> = roles.keys().copied().filter(|name| !llvm.contains_key(name)).collect();
    assert_eq!(extras, BALD_ONLY.split_whitespace().collect());
    let missing: Vec<_> = llvm.keys().copied().filter(|name| !roles.contains_key(name)).collect();
    assert_eq!(missing, ["-i"]);
    let mut extra_separate = BTreeSet::new();
    for (name, upstream_separate) in llvm {
        let Some(&bald_separate) = roles.get(name) else { continue };
        assert!(!upstream_separate || bald_separate, "missing separate operand for {name}");
        if !upstream_separate && bald_separate {
            extra_separate.insert(name);
        }
    }
    assert_eq!(extra_separate, EXTRA_SEPARATE.split_whitespace().collect());
    let err = bald_wasm_args::parse(&["--no-entry", "-i", "anchor.o"], false).err().unwrap();
    assert_eq!(err.to_string(), "unsupported WebAssembly option: -i");
}
