//! Which description claims an input section: the script's matching rules,
//! kept apart from the script's data so that changing them rebuilds only
//! the crates that place sections.
use bald_input_origin::Source;
use bald_script_linker_made::default_input;
use bald_script_sections::{Command, InputSpec, OutputSection, Place, Sections};
use bald_script_sort_kind::SortKind;
use bald_script_spec_index::{SpecAt, SpecIndex, SpecIndexBuilder, name_bit, pattern_bits};
use bald_symbol_pattern::Pattern;

const SHF_WRITE: u64 = 0x1;

/// Input-section claims of a linker script.
pub trait Claim {
    /// Which output section an input section belongs to, or None when the
    /// script names nothing that matches it (an orphan, placed by the
    /// linker's own rules).
    fn place<'f>(&self, file: impl Into<Source<'f>>, section: &[u8], flags: u64) -> Option<Place<'_>>;
    /// Where a section the linker makes itself goes when a pattern of this
    /// script claims it for another output section or for
    /// `/DISCARD/`, as ld's patterns claim the sections of its internal input.
    /// None when nothing claims it, or a description of its own name does.
    fn claim_linker_made(&self, name: &[u8]) -> Option<Place<'_>>;
    /// Matching `ONLY_IF_RO`/`ONLY_IF_RW` descriptions before an unconditional claim, in order.
    /// Feed each matching input's indices to `Frozen::decide_constraints`.
    fn constrained_matches<'f>(&self, file: impl Into<Source<'f>>, section: &[u8], flags: u64) -> Option<Vec<u32>>;
    fn common_place(&self) -> Option<Place<'_>> {
        self.common_place_for(None)
    }
    /// Output filters see zero flags; discard filters are ignored.
    fn common_place_for(&self, file: Option<Source<'_>>) -> Option<Place<'_>>;
    /// Where the common symbols of `file` go: to the description that names
    /// the file, or else where the script puts those of every other file.
    fn common_home(&self, file: Source<'_>) -> Option<Place<'_>> {
        self.common_place_for(Some(file)).or_else(|| self.common_place())
    }
    /// The same when the link itself knows which output descriptions, by
    /// command index, are not there.
    fn common_home_without(&self, file: Source<'_>, gone: &dyn Fn(usize) -> bool) -> Option<Place<'_>>;
}

impl Claim for Sections {
    #[inline]
    fn place<'f>(&self, file: impl Into<Source<'f>>, section: &[u8], flags: u64) -> Option<Place<'_>> {
        claim(self, file.into(), section, flags).or_else(|| unclaimed(self))
    }
    #[expect(clippy::wildcard_enum_match_arm)]
    fn claim_linker_made(&self, name: &[u8]) -> Option<Place<'_>> {
        let flags = bald_script_linker_made::input_flags(name)?;
        match claim(self, self.linker_file(), name, flags)? {
            // GNU generated inputs have per-source names, never the pooled output's name.
            Place::Discard if !self.lld && matches!(name, b".rela.dyn" | b".rel.dyn") => None,
            Place::Into { name: out, .. } if out == name => None,
            place => Some(place),
        }
    }
    fn constrained_matches<'f>(&self, file: impl Into<Source<'f>>, section: &[u8], flags: u64) -> Option<Vec<u32>> {
        let file = file.into();
        let state = self.claim_state();
        if !state.constrained || skipped(self, section) {
            return None;
        }
        let mut met: Vec<u32> = Vec::new();
        for at in index(self).candidates(section) {
            let Some((spec, os)) = spec_at(self, at) else {
                continue;
            };
            if !spec.matches(file, section, flags) {
                continue;
            }
            match os {
                Some(os) if os.only_if_write.is_some() => {
                    let index = at.cmd_index;
                    if met.last() != Some(&index) {
                        met.push(index);
                    }
                }
                _ => break,
            }
        }
        (!met.is_empty()).then_some(met)
    }
    fn common_place_for(&self, file: Option<Source<'_>>) -> Option<Place<'_>> {
        common_place_without(self, file, &|ci| self.dropped(ci))
    }
    fn common_home_without(&self, file: Source<'_>, gone: &dyn Fn(usize) -> bool) -> Option<Place<'_>> {
        common_place_without(self, Some(file), gone).or_else(|| common_place_without(self, None, gone))
    }
}

fn common_place_without<'s>(
    script: &'s Sections,
    file: Option<Source<'_>>,
    gone: &dyn Fn(usize) -> bool,
) -> Option<Place<'s>> {
    if !script.claim_state().has_common || script.default_precedes && !script.common_before_default {
        return None;
    }
    // GNU ld puts commons that no pattern takes with the first pattern
    // spelled `COMMON`, whatever flags that one asks for.
    let leftover = || {
        file.is_none()
            && !script.lld
            && !script.commands().iter().enumerate().any(|(ci, command)| {
                !gone(ci)
                    && command.input_specs().any(|spec| {
                        spec.common && spec.file.is_any() && spec.exclude.is_empty() && spec.matches_flags(0)
                    })
            })
    };
    let leftover = &leftover;
    let candidates = script.commands().iter().enumerate().flat_map(|(ci, command)| {
        command.input_specs().filter_map(move |spec| {
            if !spec.common || !file.map_or_else(|| spec.takes_other_commons(), |file| spec.matches_common_file(file)) {
                return None;
            }
            let place = match command {
                Command::Discard(_) => Place::Discard,
                Command::Output(output)
                    if !gone(ci)
                        && (spec.matches_flags(script.common_flags()) || spec.common_default && leftover()) =>
                {
                    Place::Into { name: output.name.as_bytes(), rank: spec.rank, sort: SortKind::None, keep: spec.keep }
                }
                Command::Assign(_) | Command::Output(_) | Command::Assert(..) => return None,
            };
            Some((!command.output().is_some_and(|output| output.overwrite), spec.rank, place))
        })
    });
    if script.classes.is_some() || script.match_source_order {
        candidates.min_by_key(|&(ordinary, rank, _)| (ordinary, rank))
    } else {
        candidates.min_by_key(|&(ordinary, ..)| ordinary)
    }
    .map(|(.., place)| place)
}

/// Names some input specs could match, from the first bytes of each pattern.
/// Most sections share those with few specs, so asking this first spares
/// them the full search.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NameFilter(u64);

impl NameFilter {
    pub const ANY: Self = Self(u64::MAX);

    pub fn of<'s>(specs: impl IntoIterator<Item = &'s InputSpec>) -> Self {
        let patterns = specs.into_iter().flat_map(InputSpec::sections);
        Self(patterns.fold(0, |bits, pattern| bits | pattern_bits(pattern)))
    }

    /// The specs whose descriptions only [`Claim::constrained_matches`] asks for.
    pub fn constrained(script: &Sections) -> Self {
        let outputs = script.commands().iter().filter_map(Command::output);
        let constrained = outputs.filter(|output| output.only_if_write.is_some());
        Self::of(constrained.flat_map(|output| output.body.iter().filter_map(|item| item.input())))
    }

    #[inline]
    pub fn may_match(self, section: &[u8]) -> bool {
        self.0 & name_bit(section) != 0
    }
}

/// Asks whether any of a set of input specs matches a section.
pub struct AnySpec<'s> {
    specs: Vec<&'s InputSpec>,
    names: NameFilter,
    /// Finds the specs that a name can match, once there are many.
    index: Option<SpecIndex>,
}

impl<'s> AnySpec<'s> {
    /// So few specs are tried in turn.
    const FEW: usize = 32;

    pub fn new(specs: Vec<&'s InputSpec>) -> Self {
        let names = NameFilter::of(specs.iter().copied());
        let index = (specs.len() > Self::FEW).then(|| {
            let mut index = SpecIndexBuilder::default();
            for (at, spec) in specs.iter().enumerate() {
                index.add(SpecAt { ordinary: true, priority: at, cmd_index: 0, item_index: at }, spec.sections());
            }
            index.finish()
        });
        Self { specs, names, index }
    }

    /// Whether one could match a section of this name.
    #[inline]
    pub fn may_match(&self, section: &[u8]) -> bool {
        self.names.may_match(section)
    }

    pub fn matches(&self, file: Source<'_>, section: &[u8], flags: u64) -> bool {
        match &self.index {
            None => self.specs.iter().any(|spec| spec.matches(file, section, flags)),
            Some(index) => index.candidates(section).any(|at| self.specs[at.item_index].matches(file, section, flags)),
        }
    }
}

/// The sections a script throws away: `/DISCARD/`'s, and every orphan under
/// `--orphan-handling=discard`.
#[derive(Clone, Copy)]
pub struct Discards<'s> {
    script: &'s Sections,
    names: NameFilter,
}

impl<'s> Discards<'s> {
    /// `None` if the script discards nothing.
    pub fn new(script: &'s Sections) -> Option<Self> {
        if script.discards_orphans() {
            return Some(Self { script, names: NameFilter::ANY });
        }
        let specs = script.commands().iter().filter_map(|command| match command {
            Command::Discard(specs) => Some(specs),
            Command::Output(_) | Command::Assign(_) | Command::Assert(..) => None,
        });
        specs.clone().next()?;
        Some(Self { script, names: NameFilter::of(specs.flat_map(|specs| specs.iter())) })
    }

    #[inline]
    pub fn contains<'f>(&self, file: impl Into<Source<'f>>, section: &[u8], flags: u64) -> bool {
        self.names.may_match(section) && self.script.place(file, section, flags) == Some(Place::Discard)
    }
}

/// What happens to a section no description named: nothing, or — under
/// `--orphan-handling=discard` — the same as `/DISCARD/`.
#[inline]
fn unclaimed(script: &Sections) -> Option<Place<'_>> {
    script.discards_orphans().then_some(Place::Discard)
}

/// Nothing in the script names anything like this section.
#[inline]
fn skipped(script: &Sections, section: &[u8]) -> bool {
    let state = script.claim_state();
    state.bloom & name_bit(section) == 0
        || script.default_precedes && !script.lld && !state.has_ordering_fragments && default_input(section)
}

/// The claims of one input file's sections.
///
/// A script for firmware can have thousands of rules that name a file, and
/// each section of a file would try the rules of all others. Once a file has
/// tried as many as there are, the rest of its sections ask only those that
/// can name it.
pub struct FileClaims<'s, 'f> {
    script: &'s Sections,
    file: Source<'f>,
    tried: usize,
    own: Option<SpecIndex>,
}

impl<'s, 'f> FileClaims<'s, 'f> {
    /// Below this a file is not worth an index of its own.
    const FEW: usize = 256;

    pub fn new(script: &'s Sections, file: Source<'f>) -> Self {
        Self { script, file, tried: 0, own: None }
    }

    /// As [`Claim::place`] for this file.
    #[inline]
    pub fn place(&mut self, section: &[u8], flags: u64) -> Option<Place<'s>> {
        let Self { script, file, .. } = *self;
        if !script.file_sensitive() {
            return script.place(file, section, flags);
        }
        if self.own.is_none() && self.tried >= Self::FEW && self.tried >= index(script).entries() {
            let names_file = |at| spec_at(script, at).is_some_and(|(spec, _)| spec.matches_file(file));
            self.own = Some(index(script).narrowed(names_file));
        }
        let specs = self.own.as_ref().unwrap_or_else(|| index(script));
        claim_from::<true>(script, specs, &file, section, flags, &mut self.tried).or_else(|| unclaimed(script))
    }

    pub fn script(&self) -> &'s Sections {
        self.script
    }

    /// Specs tried for the sections placed so far.
    pub fn tried(&self) -> usize {
        self.tried
    }
}

/// The description whose pattern claims a section, if any.
#[inline]
fn claim<'s>(script: &'s Sections, file: Source<'_>, section: &[u8], flags: u64) -> Option<Place<'s>> {
    if script.file_sensitive() {
        claim_impl::<true>(script, &file, section, flags)
    } else {
        claim_impl::<false>(script, &file, section, flags)
    }
}

fn claim_impl<'s, const FILE_SENSITIVE: bool>(
    script: &'s Sections,
    file: &Source<'_>,
    section: &[u8],
    flags: u64,
) -> Option<Place<'s>> {
    claim_from::<FILE_SENSITIVE>(script, index(script), file, section, flags, &mut 0)
}

fn claim_from<'s, const FILE_SENSITIVE: bool>(
    script: &'s Sections,
    specs: &SpecIndex,
    file: &Source<'_>,
    section: &[u8],
    flags: u64,
    tried: &mut usize,
) -> Option<Place<'s>> {
    if skipped(script, section) {
        return None;
    }
    let writable = flags & SHF_WRITE != 0;
    let dropped = script.claim_state().decision;
    for at in specs.candidates(section) {
        if FILE_SENSITIVE {
            *tried += 1;
        }
        let Some((spec, os)) = spec_at(script, at) else {
            continue;
        };
        // Until the link decides the description as a whole, each
        // section answers for itself.
        if let Some(os) = os
            && match dropped {
                Some(dropped) => dropped.dropped[at.cmd_index as usize],
                None => os.only_if_write.is_some_and(|w| w != writable),
            }
        {
            continue;
        }
        // Candidates arrive in document order, so the first spec that
        // really matches is the one that claims the section. Only that
        // one builds a `Place`.
        if if FILE_SENSITIVE {
            spec.matches(*file, section, flags)
        } else {
            spec.matches_flags(flags) && spec.sections().iter().any(|pattern| pattern.matches(section))
        } {
            if os.is_some_and(|os| os.ordering_fragment && !fragment_takes(os, spec, section, flags)) {
                continue;
            }
            return Some(match os {
                None => Place::Discard,
                Some(os) => Place::Into { name: os.name.as_bytes(), rank: spec.rank, sort: spec.sort, keep: spec.keep },
            });
        }
    }
    None
}

/// Whether an ordering fragment's output takes a section that its spec matches.
fn fragment_takes(os: &OutputSection, spec: &InputSpec, section: &[u8], flags: u64) -> bool {
    use bald_gnu_default_order::default_order;
    use bald_layout_default_names::{gnu_extra_output_name, output_name};
    let original = output_name(gnu_extra_output_name(section));
    let target = os.name.as_bytes();
    if is_fallback(os, spec) {
        return original == target;
    }
    default_order(target, flags, 0) <= default_order(original, flags, 0)
}

/// Whether it is the spec that follows a fragment's own, for the rest of the output's sections.
fn is_fallback(os: &OutputSection, spec: &InputSpec) -> bool {
    os.body.last().and_then(|item| item.input()).is_some_and(|last| last.rank == spec.rank)
}

/// The input spec a candidate names, and its output section description
/// (None for `/DISCARD/`).
#[inline(always)]
fn spec_at(script: &Sections, at: SpecAt) -> Option<(&InputSpec, Option<&OutputSection>)> {
    match &script.commands()[at.cmd_index as usize] {
        Command::Discard(specs) => Some((&specs[at.item_index], None)),
        Command::Output(os) => Some((os.body[at.item_index].input()?, Some(os))),
        Command::Assign(_) | Command::Assert(..) => None,
    }
}

#[inline]
fn index(script: &Sections) -> &SpecIndex {
    let state = script.claim_state();
    state.index.get_or_init(|| build_index(script.commands(), state.index_source_order))
}

/// Candidates in first-match order. With section classes every reference of
/// a class shares its specs' ranks: each is indexed once per flag filter, so
/// a narrowed reference leaves the members it refuses to a later one.
fn build_index(commands: &[Command], source_order: bool) -> SpecIndex {
    let classes = commands.iter().filter_map(Command::output).any(|output| output.class_reference);
    let mut index = SpecIndexBuilder::default();
    let mut unconditional = rustc_hash::FxHashSet::default();
    let mut wildcards = rustc_hash::FxHashMap::default();
    for (ci, cmd) in commands.iter().enumerate() {
        let output = cmd.output();
        let overwrite = output.is_some_and(|os| os.overwrite);
        let dedup = classes && output.is_some_and(|os| os.only_if_write.is_none());
        for (item_index, spec) in cmd.indexed_specs() {
            if dedup && !unconditional.insert((overwrite, spec.rank, spec.want_flags, spec.reject_flags)) {
                continue;
            }
            // lld tries OVERWRITE_SECTIONS descriptions first, in the order
            // written there, wherever the ones they replace stood.
            let priority = if classes || source_order || overwrite { spec.rank.index() } else { ci };
            let at = SpecAt { ordinary: !overwrite, priority, cmd_index: ci as u32, item_index };
            // The first of two that accept the same sections claims them. A
            // generated script can repeat a wildcard in all its descriptions.
            let fragment = output.is_some_and(|os| os.ordering_fragment);
            if classes
                || output.is_some_and(|os| os.only_if_write.is_some() || fragment && is_fallback(os, spec))
                || spec.file_sensitive()
            {
                index.add(at, spec.sections());
                continue;
            }
            for pattern in spec.sections() {
                if !matches!(pattern, Pattern::Exact(_) | Pattern::Raw(_)) {
                    let kind = std::mem::discriminant(pattern);
                    let key = (kind, pattern.text(), spec.want_flags, spec.reject_flags, fragment.then_some(ci));
                    if *wildcards.entry(key).or_insert(at) < at {
                        continue;
                    }
                }
                index.add(at, std::slice::from_ref(pattern));
            }
        }
    }
    index.finish()
}
