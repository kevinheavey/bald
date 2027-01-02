//! Section-order files applied within script input runs, preserving commands.
use bald_input_types::{FileRef, InputSectionId};
use bald_layout_placement::Placements;
use bald_layout_script_types::{ScriptItem, ScriptSecPlan};
use bald_script_claim::Claim;
use bald_symbol_pattern::Pattern;
use bald_version_wildcards::rules::Rules;
use rustc_hash::FxHashMap;

/// The lines of an order file. A plain name's line outranks any wildcard.
pub struct Ranks<'a> {
    exact: FxHashMap<&'a [u8], usize>,
    globs: Rules,
    /// The line of each wildcard.
    lines: Vec<usize>,
}
impl<'a> Ranks<'a> {
    pub fn new(lines: &'a [Vec<u8>]) -> Self {
        let glob = |line: &[u8]| line.iter().any(|b| matches!(b, b'*' | b'?' | b'['));
        let (globs, lines_of_globs): (Vec<_>, _) = lines
            .iter()
            .enumerate()
            .filter(|(_, line)| glob(line))
            .filter_map(|(i, line)| Some((Pattern::parse(std::str::from_utf8(line).ok()?), i)))
            .unzip();
        Self {
            exact: lines
                .iter()
                .enumerate()
                .rev()
                .filter(|(_, line)| !glob(line))
                .map(|(i, line)| (line.as_slice(), i))
                .collect(),
            globs: Rules::first(&globs),
            lines: lines_of_globs,
        }
    }
    pub fn get(&self, name: &[u8]) -> Option<usize> {
        self.exact.get(name).copied().or_else(|| self.globs.find(name).map(|glob| self.lines[glob]))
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

struct FragmentRanks<'a> {
    script: &'a bald_script_sections::Sections,
    specs: FxHashMap<bald_script_sections::InputSpecId, Rules>,
}
impl<'a> FragmentRanks<'a> {
    fn new(script: &'a bald_script_sections::Sections) -> Self {
        let specs = script
            .commands()
            .iter()
            .filter_map(|command| command.output())
            .flat_map(|output| &output.body)
            .filter_map(|command| match command {
                bald_script_sections::SecCommand::Input(spec) => Some((spec.rank, Rules::first(spec.sections()))),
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
        Some((rank.index(), self.specs.get(&rank)?.find(name)?))
    }
}

#[expect(clippy::too_many_arguments, reason = "the placement state and the Par its pass runs on")]
pub fn fragment(
    par: &bald_par::Par,
    files: &[FileRef],
    script: &bald_script_sections::Sections,
    deletions: &bald_layout_placement::Deletions,
    outputs: &mut bald_layout_script_types::OutSecs,
    placements: &mut [Placements],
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
                let index = Rules::first(&patterns);
                for name in NAMES {
                    let expected = patterns.iter().position(|pattern| pattern.matches(name));
                    assert_eq!(index.find(name), expected, "{count} {}", name.escape_ascii());
                }
            }
        }
    }
}
