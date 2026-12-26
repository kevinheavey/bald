use bald_macho_aliases::targets;
use rustc_hash::FxHashMap;

fn aliases(pairs: impl Iterator<Item = (usize, usize)>) -> Vec<(String, String)> {
    pairs.map(|(real, alias)| (real.to_string(), alias.to_string())).collect()
}

#[test]
fn targets_are_those_of_a_plain_walk() {
    let mut state = 1u32;
    for size in 1..200usize {
        let mut random = |below: usize| {
            state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
            (state >> 16) as usize % below
        };
        // Mostly long chains, which only lead to higher numbers. Of two
        // aliases with one name, the last counts.
        let aliases = aliases((0..size + 9).map(|_| {
            let alias = random(size);
            (alias + 1 + if random(4) == 0 { random(size) } else { 0 }, alias)
        }));
        let next: FxHashMap<&str, &str> = aliases.iter().map(|(real, alias)| (alias.as_str(), real.as_str())).collect();
        let targets = targets(&aliases);
        assert_eq!(targets.len(), next.len());
        for (alias, &target) in &targets {
            let mut plain = *alias;
            while let Some(real) = next.get(plain) {
                plain = real;
            }
            assert_eq!(target, plain);
        }
    }
}

#[test]
fn a_long_chain_is_followed_once() {
    // Following it from every alias takes minutes.
    const COUNT: usize = 200_000;
    let end = COUNT.to_string();
    for step in [1, COUNT - 1] {
        let aliases = aliases((0..COUNT).map(|at| at * step % COUNT).map(|alias| (alias + 1, alias)));
        assert!(targets(&aliases).values().all(|&target| target == end));
    }
}

#[test]
fn cycles_end() {
    let aliases = aliases([(1, 0), (2, 1), (0, 2), (4, 4)].into_iter());
    assert_eq!(targets(&aliases)["4"], "4");
}

#[test]
fn what_leads_to_a_cycle_stands_for_its_entry() {
    let aliases = aliases([(1, 0), (2, 1), (3, 2), (4, 3), (2, 4), (3, 5), (5, 6)].into_iter());
    let targets = targets(&aliases);
    let found: Vec<&str> = (0..7).map(|alias| targets[alias.to_string().as_str()]).collect();
    assert_eq!(found, ["2", "2", "2", "3", "4", "3", "3"]);
}

#[test]
fn a_long_cycle_is_followed_once() {
    const COUNT: usize = 200_000;
    let aliases = aliases((0..COUNT).map(|alias| ((alias + 1) % COUNT, alias)));
    assert!(targets(&aliases).iter().all(|(alias, target)| alias == target));
}
