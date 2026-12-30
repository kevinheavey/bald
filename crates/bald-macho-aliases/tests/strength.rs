use bald_macho_aliases::strength::{Rule, select};
use rustc_hash::{FxHashMap, FxHashSet};

type Pairs = Vec<(String, String)>;

/// What `select` chooses, with the strength of each name found by a plain
/// walk that remembers only the names with a definition.
fn plain(
    aliases: &Pairs,
    positions: &[usize],
    definitions: &FxHashMap<String, (bool, usize)>,
    rule: Rule,
) -> Result<Vec<usize>, String> {
    let strong = |index: usize| rule == Rule::Apple && positions[index] > 0;
    // An alias that counts as a strong definition is one for what leads to it.
    let mut definitions = definitions.clone();
    let own = definitions.clone();
    for (index, (_, alias)) in aliases.iter().enumerate() {
        if strong(index) {
            definitions.insert(alias.clone(), (false, positions[index]));
        }
    }
    fn weak<'a>(
        name: &'a str,
        aliases: &'a Pairs,
        definitions: &FxHashMap<String, (bool, usize)>,
        memo: &mut FxHashMap<&'a str, bool>,
        active: &mut FxHashSet<&'a str>,
    ) -> Option<bool> {
        if let Some(&value) = memo.get(name) {
            return Some(value);
        }
        let mut answer = definitions.get(name).map(|definition| definition.0);
        if answer != Some(false) {
            if !active.insert(name) {
                return None;
            }
            for (real, _) in aliases.iter().filter(|(_, alias)| alias == name) {
                match weak(real, aliases, definitions, memo, active) {
                    Some(false) => {
                        answer = Some(false);
                        break;
                    }
                    Some(true) => answer = Some(true),
                    None => {}
                }
            }
            active.remove(name);
        }
        if let Some(value) = answer {
            memo.insert(name, value);
        }
        answer
    }
    let (mut memo, mut active) = (FxHashMap::default(), FxHashSet::default());
    let mut chosen: FxHashMap<&str, (usize, bool)> = FxHashMap::default();
    for (index, (real, alias)) in aliases.iter().enumerate() {
        let incoming =
            !strong(index) && weak(real, aliases, &definitions, &mut memo, &mut active).unwrap_or(false);
        let taken = match (chosen.get(alias.as_str()), own.get(alias)) {
            (Some(&(_, old)), _) => Some((old, incoming)),
            (None, Some(&(old, position))) => Some((old, !old || incoming && (positions[index] > 0 || position == 0))),
            (None, None) => None,
        };
        if let Some((old, keeps)) = taken {
            if !old && !incoming {
                return Err(format!("duplicate symbol: {alias}"));
            }
            if keeps {
                continue;
            }
        }
        chosen.insert(alias, (index, incoming));
    }
    let mut result: Vec<_> = chosen.into_values().map(|(index, _)| index).collect();
    result.sort_unstable();
    Ok(result)
}

#[test]
fn choices_are_those_of_a_plain_walk() {
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(0x41c6_4e6d).wrapping_add(0x3039);
        (state >> 16) as usize % below
    };
    let (mut chosen, mut refused) = (0, 0);
    // Few names, so that most lists have cycles and repeated aliases.
    for _ in 0..60_000 {
        let names = 2 + random(7);
        let count = 1 + random(12);
        let aliases: Pairs =
            (0..count).map(|_| (format!("_{}", random(names)), format!("_{}", random(names)))).collect();
        let positions: Vec<usize> = (0..count).map(|_| random(4)).collect();
        let strong = random(3);
        let mut definitions: FxHashMap<String, (bool, usize)> = FxHashMap::default();
        for name in 0..names {
            if random(3) == 0 {
                definitions.insert(format!("_{name}"), (random(4) >= strong, 1 + random(3)));
            }
        }
        let rule = if random(2) == 0 { Rule::Apple } else { Rule::Lld };
        let found = select(&aliases, &positions, |name| definitions.get(name).copied(), rule, false);
        let found = found.map_err(|error| format!("{error:#}"));
        assert_eq!(found, plain(&aliases, &positions, &definitions, rule), "{rule:?} {aliases:?} {definitions:?}");
        *if found.is_ok() { &mut chosen } else { &mut refused } += 1;
    }
    assert!(chosen > 10_000 && refused > 10_000, "{chosen} {refused}");
}

/// Two ways on from each of 100 aliases, to a name without a definition: a
/// walk of every way does not end.
#[test]
fn undefined_ends_are_remembered() {
    for end in ["_100", "_0", "_50"] {
        let aliases: Pairs = (0..100)
            .flat_map(|at| {
                let real = if at == 99 { end.to_string() } else { format!("_{}", at + 1) };
                [(real.clone(), format!("_{at}")), (real, format!("_{at}"))]
            })
            .collect();
        assert!(select(&aliases, &[0; 200], |_| None, Rule::Lld, false).is_err());
        // Aliases of a weak definition may repeat.
        let weak = |name: &str| (name == end).then_some((true, 1));
        assert!(select(&aliases, &[0; 200], weak, Rule::Lld, false).is_ok());
    }
}

#[test]
fn a_long_undefined_chain_is_walked_once() {
    // Following it from every alias takes minutes.
    const COUNT: usize = 200_000;
    for end in ["_none", "_0"] {
        let aliases: Pairs = (0..COUNT)
            .map(|at| (if at + 1 == COUNT { end.into() } else { format!("_{}", at + 1) }, format!("_{at}")))
            .collect();
        let chosen = select(&aliases, &vec![0; COUNT], |_| None, Rule::Lld, false).unwrap();
        assert_eq!(chosen.len(), COUNT);
    }
}
