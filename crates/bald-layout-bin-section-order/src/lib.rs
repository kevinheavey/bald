//! Section-order files applied within script input runs, preserving commands.
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_script_claim::Claim;
use rustc_hash::FxHashMap;
use std::borrow::Cow;

/// Wildcards in order, for finding the first that matches a name.
struct Globs {
    ranks: Vec<usize>,
    /// Many wildcards, by the plain bytes each starts with. Empty for a few.
    prefixes: FxHashMap<Vec<u8>, Vec<usize>>,
    /// The lengths of those prefixes, ascending.
    lengths: Vec<usize>,
}
impl Globs {
    /// Fewer wildcards than this are quicker to try in turn.
    const INDEXED: usize = 32;

    /// Wildcards as written, each with its rank, in ascending order.
    fn new(globs: &[(usize, Cow<'_, [u8]>)]) -> Self {
        let mut prefixes: FxHashMap<Vec<u8>, Vec<usize>> = FxHashMap::default();
        if globs.len() >= Self::INDEXED {
            for (rank, glob) in globs {
                let end = glob.iter().position(|b| matches!(b, b'*' | b'?' | b'[' | b'\\')).unwrap_or(glob.len());
                prefixes.entry(glob[..end].to_vec()).or_default().push(*rank);
            }
        }
        let mut lengths: Vec<usize> = prefixes.keys().map(Vec::len).collect();
        lengths.sort_unstable();
        lengths.dedup();
        Self { ranks: globs.iter().map(|&(rank, _)| rank).collect(), prefixes, lengths }
    }

    /// The first rank whose wildcard `matches` says fits `name`.
    fn first(&self, name: &[u8], matches: impl Fn(usize) -> bool) -> Option<usize> {
        let first = |ranks: &[usize]| ranks.iter().copied().find(|&rank| matches(rank));
        if self.prefixes.is_empty() {
            return first(&self.ranks);
        }
        let lengths = self.lengths.iter().take_while(|&&length| length <= name.len());
        lengths.filter_map(|&length| first(self.prefixes.get(&name[..length])?)).min()
    }
}

pub struct Ranks<'a> {
    lines: &'a [Vec<u8>],
    exact: FxHashMap<&'a [u8], usize>,
    globs: Globs,
}
impl<'a> Ranks<'a> {
    pub fn new(lines: &'a [Vec<u8>]) -> Self {
        let glob = |line: &[u8]| line.iter().any(|b| matches!(b, b'*' | b'?' | b'['));
        let globs: Vec<_> = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| glob(line) && std::str::from_utf8(line).is_ok())
            .map(|(i, line)| (i, Cow::Borrowed(line.as_slice())))
            .collect();
        Self {
            lines,
            exact: lines
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, line)| !glob(line))
                .map(|(i, line)| (line.as_slice(), i))
                .collect(),
            globs: Globs::new(&globs),
        }
    }
    pub fn get(&self, name: &[u8]) -> Option<usize> {
        self.exact
            .get(name)
            .copied()
            .or_else(|| self.globs.first(name, |line| bald_symbol_pattern::matches_glob_bytes(&self.lines[line], name)))
    }
}

/// Stably sorts each run of consecutive input items of a plan by `key` of
/// the input section, leaving every other item, and so each run, in place.
/// Keys come from name lookups, so each is made once.
fn sort_input_runs<K: Ord>(items: &mut [ScriptItem], mut key: impl FnMut(&InputSectionId) -> K) {
    let mut start = 0;
    while start < items.len() {
        if !matches!(items[start], ScriptItem::Input { .. }) {
            start += 1;
            continue;
        }
        let end = start + items[start..].iter().take_while(|item| matches!(item, ScriptItem::Input { .. })).count();
        items[start..end].sort_by_cached_key(|item| {
            let ScriptItem::Input { section, .. } = item else { unreachable!() };
            key(section)
        });
        start = end;
    }
}

pub fn apply(files: &[FileRef], lines: &[Vec<u8>], plans: &mut [ScriptSecPlan]) {
    if lines.is_empty() {
        return;
    }
    let ranks = Ranks::new(lines);
    for plan in plans {
        sort_input_runs(&mut plan.items, |section| {
            let file = files[section.file().index()];
            ranks
                .get(file.section_name(&file.sections[section.section().index()]))
                .map_or((false, 0), |rank| (true, rank))
        });
    }
}

/// The section patterns of one input statement.
struct SpecPatterns<'a> {
    patterns: &'a [bald_symbol_pattern::Pattern],
    /// Many patterns' exact names and wildcards, each to its position.
    index: Option<(FxHashMap<&'a [u8], usize>, Globs)>,
}
impl<'a> SpecPatterns<'a> {
    fn new(patterns: &'a [bald_symbol_pattern::Pattern]) -> Self {
        let index = (patterns.len() >= Globs::INDEXED).then(|| {
            let mut exact = FxHashMap::default();
            let mut globs = Vec::new();
            for (at, pattern) in patterns.iter().enumerate() {
                match pattern.exact_name() {
                    Some(name) => _ = exact.entry(name).or_insert(at),
                    None => globs.push((at, pattern.expression_bytes())),
                }
            }
            (exact, Globs::new(&globs))
        });
        Self { patterns, index }
    }
    /// The position of the first pattern that matches `name`.
    fn position(&self, name: &[u8]) -> Option<usize> {
        let Some((exact, globs)) = &self.index else {
            return self.patterns.iter().position(|pattern| pattern.matches(name));
        };
        let glob = globs.first(name, |at| self.patterns[at].matches(name));
        exact.get(name).copied().into_iter().chain(glob).min()
    }
}

struct FragmentRanks<'a> {
    script: &'a bald_script_sections::Sections,
    specs: FxHashMap<bald_script_sections::InputSpecId, SpecPatterns<'a>>,
}
impl<'a> FragmentRanks<'a> {
    fn new(script: &'a bald_script_sections::Sections) -> Self {
        let specs = script
            .commands()
            .iter()
            .filter_map(|command| command.output())
            .flat_map(|output| &output.body)
            .filter_map(|command| match command {
                bald_script_sections::SecCommand::Input(spec) => Some((spec.rank, SpecPatterns::new(spec.sections()))),
                bald_script_sections::SecCommand::Assign(_)
                | bald_script_sections::SecCommand::Data(_)
                | bald_script_sections::SecCommand::Fill(_) => None,
            })
            .collect();
        Self { script, specs }
    }
    fn get(&self, file: FileRef<'_>, section: usize, output: &[u8]) -> Option<(usize, usize)> {
        let header = &file.sections[section];
        let name = file.section_name(header);
        let Some(bald_script_sections::Place::Into { name: target, rank, .. }) =
            self.script.place(file.origin.source(file.name), name, header.sh_flags)
        else {
            return None;
        };
        if target != output {
            return None;
        }
        Some((rank.index(), self.specs.get(&rank)?.position(name)?))
    }
}

#[expect(clippy::too_many_arguments, reason = "the placement state and the Par its pass runs on")]
pub fn fragment(
    par: &bald_par::Par,
    files: &[FileRef],
    script: &bald_script_sections::Sections,
    deletions: &bald_layout_placement::Deletions,
    outputs: &mut bald_layout_script_types::OutSecs,
    placements: &mut [&mut [bald_layout_placement::Placement]],
    incremental: bool,
    base: Option<&bald_script_sections::Sections>,
) -> anyhow::Result<()> {
    for output in script.commands().iter().filter_map(|command| command.output()) {
        anyhow::ensure!(
            outputs.by_name.contains_key(output.name.as_bytes())
                || base.is_some_and(|s| s.commands().iter().filter_map(|c| c.output()).any(|o| o.name == output.name))
                || base.is_none_or(|s| s.insert().is_some() || s.default_precedes)
                    && bald_script_decls::default_script_section(output.name.as_bytes()),
            "section-ordering-file: output section {} must already exist",
            String::from_utf8_lossy(output.name.as_bytes())
        );
    }
    let ranks = FragmentRanks::new(script);
    let mut wanted = Vec::new();
    for (fi, file) in files.iter().enumerate() {
        for (si, placement) in placements[fi].iter().enumerate() {
            let Some(out) = placement.out_sec.output_section() else {
                continue;
            };
            if let Some(rank) = ranks.get(file, si, &outputs.secs[out].name) {
                wanted.push((rank, bald_input_types::InputSectionId::from_usize_unchecked(fi, si)));
            }
        }
    }
    wanted.sort_by_key(|&(rank, _)| rank);
    let wanted: Vec<_> = wanted.into_iter().map(|(_, section)| section).collect();
    bald_layout_bin_order::place_first(par, &wanted, files, deletions, placements, &mut outputs.secs, incremental)
}

pub fn fragment_plans(
    files: &[FileRef],
    script: &bald_script_sections::Sections,
    outputs: &bald_layout_script_types::OutSecs,
    plans: &mut [ScriptSecPlan],
) {
    let ranks = FragmentRanks::new(script);
    for plan in plans {
        let output = &outputs.secs[plan.out_sec].name;
        sort_input_runs(&mut plan.items, |section| {
            ranks.get(files[section.file().index()], section.section().index(), output).unwrap_or((usize::MAX, 0))
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_symbol_pattern::Pattern;

    /// Overlapping wildcards and names, `count` lines of them, in a mixed order.
    fn lines(count: usize) -> Vec<Vec<u8>> {
        let shapes =
            ["a*", "ab*", "abc", "a?c", "*c", "abc*", "[ab]b*", "a*c", "*", "abcd", "ab[c-d]*", "b*d", "ab\\c*"];
        (0..count)
            .map(|i| match i * 7 % 17 {
                shape if i + 40 > count && shape < shapes.len() => shapes[shape].into(),
                _ => format!("ab{i}*").into_bytes(),
            })
            .collect()
    }
    const NAMES: [&[u8]; 14] =
        [b"", b"a", b"ab", b"abc", b"abcd", b"abd", b"b", b"bb", b"bc", b"bxd", b"ab12", b"ab123", b"xc", b"ab\\c"];

    #[test]
    fn the_first_matching_line_wins_with_and_without_an_index() {
        for count in 1..90 {
            let lines = lines(count);
            let glob = |line: &[u8]| line.iter().any(|b| b"*?[".contains(b));
            let ranks = Ranks::new(&lines);
            for name in NAMES {
                let exact = lines.iter().position(|line| !glob(line) && line == name);
                let expected = exact.or_else(|| {
                    lines.iter().position(|line| glob(line) && bald_symbol_pattern::matches_glob_bytes(line, name))
                });
                assert_eq!(ranks.get(name), expected, "{count} {}", name.escape_ascii());
            }
        }
    }

    #[test]
    fn the_first_matching_section_pattern_wins_with_and_without_an_index() {
        for lld in [false, true] {
            for count in 1..90 {
                let patterns: Vec<_> =
                    lines(count).iter().map(|line| Pattern::parse_section_bytes(line, lld).unwrap()).collect();
                let index = SpecPatterns::new(&patterns);
                for name in NAMES {
                    let expected = patterns.iter().position(|pattern| pattern.matches(name));
                    assert_eq!(index.position(name), expected, "{count} {}", name.escape_ascii());
                }
            }
        }
    }
}
