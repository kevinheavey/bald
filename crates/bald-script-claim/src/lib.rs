//! Which description claims an input section: the script's matching rules,
//! kept apart from the script's data so that changing them rebuilds only
//! the crates that place sections.
use bald_input_origin::Source;
use bald_script_file_match::index::FileIndex;
use bald_script_file_match::{FilePattern, excludes};
use bald_script_linker_made::default_input;
use bald_script_sections::{Command, InputSpec, OutputSection, Place, Sections};
use bald_script_sort_kind::SortKind;
use bald_script_spec_index::{
    ByFile, Commons, Merged, ScriptIndex, SpecAt, SpecIndex, SpecIndexBuilder, name_bit, pattern_bits,
};
use bald_symbol_pattern::Pattern;
use rustc_hash::FxHashMap;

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
        constrained_from(self, (&index(self).all, None), file.into(), section, flags, &mut Work::default())
    }
    fn common_place_for(&self, file: Option<Source<'_>>) -> Option<Place<'_>> {
        common_place(self, &common_takers(self, common_specs(self, file), &|ci| self.dropped(ci)), file)
    }
}

/// A description that common symbols can go to.
#[derive(Clone, Copy)]
struct CommonTaker<'s> {
    spec: &'s InputSpec,
    place: Place<'s>,
    ordinary: bool,
    /// It takes them only if no other description takes those of all files.
    leftover: bool,
}

/// In document order, the specs with a `COMMON` that can take those of `file`,
/// or with none those of files no description names.
fn common_specs(script: &Sections, file: Option<Source<'_>>) -> Vec<SpecAt> {
    if !script.claim_state().has_common {
        return Vec::new();
    }
    let Some(Commons { files, others, all }) = &index(script).commons else { return Vec::new() };
    let Some(file) = file else { return all.clone() };
    let mut specs = files.candidates(file);
    specs.extend_from_slice(others);
    specs.sort_unstable();
    specs
}

/// `specs` without those in the output descriptions, by command index, that
/// are `gone`.
fn common_takers<'s>(script: &'s Sections, specs: Vec<SpecAt>, gone: &dyn Fn(usize) -> bool) -> Vec<CommonTaker<'s>> {
    if script.default_precedes && !script.common_before_default {
        return Vec::new();
    }
    let takers = specs.into_iter().filter_map(|at| {
        let (spec, output) = spec_at(script, at)?;
        let (place, leftover) = match output {
            None => (Place::Discard, false),
            Some(_) if gone(at.cmd_index as usize) => return None,
            Some(output) => {
                let taken = spec.matches_flags(script.common_flags());
                if !taken && !spec.common_default {
                    return None;
                }
                let name = output.name.as_bytes();
                (Place::Into { name, rank: spec.rank, sort: SortKind::None, keep: spec.keep }, !taken)
            }
        };
        let ordinary = !output.is_some_and(|output| output.overwrite);
        Some(CommonTaker { spec, place, ordinary, leftover })
    });
    takers.collect()
}

/// Where the commons of `file` go, or with none those of files no description names.
fn common_place<'s>(script: &'s Sections, takers: &[CommonTaker<'s>], file: Option<Source<'_>>) -> Option<Place<'s>> {
    // GNU ld puts commons that no pattern takes with the first pattern
    // spelled `COMMON`, whatever flags that one asks for.
    let mut leftover = None;
    let mut is_leftover = || {
        file.is_none()
            && !script.lld
            && *leftover.get_or_insert_with(|| {
                !takers.iter().any(|CommonTaker { spec, .. }| {
                    spec.file.is_any() && spec.exclude.is_empty() && spec.matches_flags(0)
                })
            })
    };
    let candidates = takers.iter().filter(|taker| {
        file.map_or_else(|| taker.spec.takes_other_commons(), |file| taker.spec.matches_common_file(file))
            && (!taker.leftover || is_leftover())
    });
    if script.classes.is_some() || script.match_source_order {
        candidates.min_by_key(|taker| (taker.ordinary, taker.spec.rank))
    } else {
        candidates.min_by_key(|taker| taker.ordinary)
    }
    .map(|taker| taker.place)
}

/// [`Claim::common_home`] for many files, when the link itself knows which
/// output descriptions, by command index, are not there.
pub struct CommonHomes<'s, 'g> {
    script: &'s Sections,
    gone: &'g dyn Fn(usize) -> bool,
    /// Those of files no description names.
    others: Option<Place<'s>>,
}

impl<'s, 'g> CommonHomes<'s, 'g> {
    pub fn new(script: &'s Sections, gone: &'g dyn Fn(usize) -> bool) -> Self {
        let others = common_place(script, &common_takers(script, common_specs(script, None), gone), None);
        Self { script, gone, others }
    }

    pub fn of(&self, file: Source<'_>) -> Option<Place<'s>> {
        let takers = common_takers(self.script, common_specs(self.script, Some(file)), self.gone);
        common_place(self.script, &takers, Some(file)).or(self.others)
    }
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
    /// Finds those that can name a file, and the rest, once there are many.
    by_file: Option<(FileIndex<usize>, Box<AnySpec<'s>>)>,
}

/// [`AnySpec`] for the sections of one file.
pub struct AnyOfFile<'a, 's, 'f> {
    file: Source<'f>,
    /// Those that name the file, unless `others` holds them too.
    named: Option<AnySpec<'s>>,
    others: &'a AnySpec<'s>,
}

impl AnyOfFile<'_, '_, '_> {
    /// As [`AnySpec::matches`] for this file.
    #[inline]
    pub fn matches(&self, section: &[u8], flags: u64) -> bool {
        self.named.as_ref().is_some_and(|named| named.matches(self.file, section, flags))
            || self.others.matches(self.file, section, flags)
    }
}

impl<'s> AnySpec<'s> {
    /// So few specs are tried in turn.
    const FEW: usize = 32;

    pub fn new(specs: Vec<&'s InputSpec>) -> Self {
        let mut all = Self::by_section(specs);
        if all.specs.len() > Self::FEW {
            let (files, rest) = FileIndex::new(all.specs.iter().enumerate().map(|(at, spec)| (&spec.file, at)));
            all.by_file = (files.len() > Self::FEW)
                .then(|| (files, Box::new(Self::by_section(rest.into_iter().map(|at| all.specs[at]).collect()))));
        }
        all
    }

    /// Those to try for each section of `file`.
    pub fn of_file<'f>(&self, file: Source<'f>) -> AnyOfFile<'_, 's, 'f> {
        let Some((files, others)) = &self.by_file else { return AnyOfFile { file, named: None, others: self } };
        let named = files.candidates(file).into_iter().map(|at| self.specs[at]).filter(|spec| spec.matches_file(file));
        AnyOfFile { file, named: Some(Self::by_section(named.collect())), others }
    }

    fn by_section(specs: Vec<&'s InputSpec>) -> Self {
        let names = NameFilter::of(specs.iter().copied());
        let index = (specs.len() > Self::FEW).then(|| {
            let mut index = SpecIndexBuilder::default();
            for (at, spec) in specs.iter().enumerate() {
                index.add(SpecAt { ordinary: true, priority: at, cmd_index: 0, item_index: at }, spec.sections());
            }
            index.finish()
        });
        Self { specs, names, index, by_file: None }
    }

    /// Whether one could match a section of this name.
    #[inline]
    pub fn may_match(&self, section: &[u8]) -> bool {
        self.names.may_match(section)
    }

    pub fn matches(&self, file: Source<'_>, section: &[u8], flags: u64) -> bool {
        if !self.may_match(section) {
            return false;
        }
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

    /// As [`Self::contains`] for the file of `claims`, which are this script's.
    #[inline]
    pub fn contains_in(&self, claims: &mut FileClaims<'_, '_>, section: &[u8], flags: u64) -> bool {
        self.names.may_match(section) && claims.place(section, flags) == Some(Place::Discard)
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

/// What placing some sections of one file did and found out.
#[derive(Default)]
struct Work {
    /// Specs tried.
    tried: usize,
    /// Whether each long list of exclusions, by its address in the script, names the file.
    excluded: FxHashMap<usize, bool>,
}

impl Work {
    /// [`InputSpec::matches`], remembering what the long lists of exclusions said.
    #[inline]
    fn matches(&mut self, spec: &InputSpec, file: Source<'_>, section: &[u8], flags: u64) -> bool {
        let scopes = spec.file.scopes();
        spec.matches_flags(flags)
            && spec.sections().iter().enumerate().any(|(at, pattern)| {
                pattern.matches(section)
                    && !scopes
                        .and_then(|scopes| scopes.of_section(at))
                        .is_some_and(|patterns| self.excluded(patterns, file))
            })
            && !self.excluded(&spec.exclude, file)
            && spec.file.matches(file)
    }

    /// Whether `patterns`, a list of the script's exclusions, names `file`.
    /// A generated script can exclude thousands of files from a rule that
    /// takes thousands of sections of each other one.
    #[inline]
    fn excluded(&mut self, patterns: &[FilePattern], file: Source<'_>) -> bool {
        const MANY: usize = 8;
        if patterns.len() < MANY {
            return excludes(patterns, file);
        }
        *self.excluded.entry(patterns.as_ptr() as usize).or_insert_with(|| excludes(patterns, file))
    }
}

/// The claims of one input file's sections.
///
/// A script for firmware can have thousands of rules that name a file, and
/// each section of a file would try the rules of all others: it asks only
/// those that the text they need may let name the file. Once a file has tried
/// as many of the rest as there are, its other sections ask only those that
/// can name it.
pub struct FileClaims<'s, 'f> {
    script: &'s Sections,
    file: Source<'f>,
    work: Work,
    /// The specs that name this file, of those the script has by file.
    named: Option<SpecIndex>,
    /// Of the rest, those that can take its sections.
    own: Option<SpecIndex>,
}

/// The specs to try, each in one of the two.
type Specs<'a> = (&'a SpecIndex, Option<&'a SpecIndex>);

impl<'s, 'f> FileClaims<'s, 'f> {
    /// Below this a file is not worth an index of its own.
    const FEW: usize = 256;

    pub fn new(script: &'s Sections, file: Source<'f>) -> Self {
        Self { script, file, work: Work::default(), named: None, own: None }
    }

    /// As [`Claim::place`] for this file.
    #[inline]
    pub fn place(&mut self, section: &[u8], flags: u64) -> Option<Place<'s>> {
        self.claim(section, flags).map(|(place, _)| place)
    }

    /// The place, and the output description that claims the section there.
    #[inline]
    pub fn claim(&mut self, section: &[u8], flags: u64) -> Option<(Place<'s>, Option<&'s OutputSection>)> {
        let Self { script, file, .. } = *self;
        let claimed = if script.file_sensitive() {
            let (specs, work) = self.specs();
            claim_from::<true>(script, specs, &file, section, flags, work)
        } else {
            claim_from::<false>(script, (&index(script).all, None), &file, section, flags, &mut Work::default())
        };
        claimed.or_else(|| Some((unclaimed(script)?, None)))
    }

    /// As [`Claim::constrained_matches`] for this file.
    pub fn constrained_matches(&mut self, section: &[u8], flags: u64) -> Option<Vec<u32>> {
        let Self { script, file, .. } = *self;
        let (specs, work) = self.specs();
        constrained_from(script, specs, file, section, flags, work)
    }

    /// The specs to try for the next section, and the work done so far.
    fn specs(&mut self) -> (Specs<'_>, &mut Work) {
        let Self { script, file, .. } = *self;
        let index = index(script);
        let by_file = index.by_file.as_ref();
        if self.named.is_none()
            && let Some(by_file) = by_file
        {
            let mut named = SpecIndexBuilder::default();
            for at in by_file.files.candidates(file) {
                if let Some((spec, _)) = spec_at(script, at).filter(|(spec, _)| spec.matches_file(file)) {
                    named.add(at, spec.sections());
                }
            }
            self.named = Some(named.finish());
        }
        let others = by_file.map_or(&index.all, |by_file| &by_file.others);
        let slow = self.own.is_none() && self.work.tried >= Self::FEW && script.file_sensitive();
        if slow && self.work.tried >= others.entries() {
            let names_file = |at| spec_at(script, at).is_some_and(|(spec, _)| spec.matches_file(file));
            self.own = Some(others.narrowed(names_file));
        }
        ((self.own.as_ref().unwrap_or(others), self.named.as_ref()), &mut self.work)
    }

    pub fn script(&self) -> &'s Sections {
        self.script
    }

    /// Specs tried for the sections placed so far.
    pub fn tried(&self) -> usize {
        self.work.tried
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
    claim_from::<FILE_SENSITIVE>(script, (&index(script).all, None), file, section, flags, &mut Work::default())
        .map(|(place, _)| place)
}

fn claim_from<'s, const FILE_SENSITIVE: bool>(
    script: &'s Sections,
    specs: Specs<'_>,
    file: &Source<'_>,
    section: &[u8],
    flags: u64,
    work: &mut Work,
) -> Option<(Place<'s>, Option<&'s OutputSection>)> {
    if skipped(script, section) {
        return None;
    }
    match specs {
        (specs, None) => claim_among::<FILE_SENSITIVE>(script, specs.candidates(section), file, section, flags, work),
        (first, second) => {
            let specs = Merged::new(section, first, second);
            claim_among::<FILE_SENSITIVE>(script, specs, file, section, flags, work)
        }
    }
}

#[inline]
fn claim_among<'s, const FILE_SENSITIVE: bool>(
    script: &'s Sections,
    specs: impl Iterator<Item = SpecAt>,
    file: &Source<'_>,
    section: &[u8],
    flags: u64,
    work: &mut Work,
) -> Option<(Place<'s>, Option<&'s OutputSection>)> {
    let writable = flags & SHF_WRITE != 0;
    let dropped = script.claim_state().decision;
    for at in specs {
        if FILE_SENSITIVE {
            work.tried += 1;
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
            work.matches(spec, *file, section, flags)
        } else {
            spec.matches_flags(flags) && spec.sections().iter().any(|pattern| pattern.matches(section))
        } {
            if os.is_some_and(|os| os.ordering_fragment && !fragment_takes(os, spec, section, flags)) {
                continue;
            }
            let place = match os {
                None => Place::Discard,
                Some(os) => Place::Into { name: os.name.as_bytes(), rank: spec.rank, sort: spec.sort, keep: spec.keep },
            };
            return Some((place, os));
        }
    }
    None
}

/// The conditional descriptions that match before one that claims the section
/// in any case.
fn constrained_from(
    script: &Sections,
    specs: Specs<'_>,
    file: Source<'_>,
    section: &[u8],
    flags: u64,
    work: &mut Work,
) -> Option<Vec<u32>> {
    if !script.claim_state().constrained || skipped(script, section) {
        return None;
    }
    let mut met: Vec<u32> = Vec::new();
    for at in Merged::new(section, specs.0, specs.1) {
        work.tried += 1;
        let Some((spec, os)) = spec_at(script, at) else {
            continue;
        };
        if !work.matches(spec, file, section, flags) {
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
fn index(script: &Sections) -> &ScriptIndex {
    let state = script.claim_state();
    state.index.get_or_init(|| build_index(script.commands(), state.index_source_order))
}

/// Candidates in first-match order. With section classes every reference of
/// a class shares its specs' ranks: each is indexed once per flag filter, so
/// a narrowed reference leaves the members it refuses to a later one.
fn build_index(commands: &[Command], source_order: bool) -> ScriptIndex {
    /// So few rules that name files are tried in turn.
    const FEW: usize = 64;
    let classes = commands.iter().filter_map(Command::output).any(|output| output.class_reference);
    let mut index = SpecIndexBuilder::default();
    // Specs that depend on the file, and what of the others `index` holds.
    let (mut sensitive, mut others) = (Vec::new(), Vec::new());
    let mut commons = Vec::new();
    let mut unconditional = rustc_hash::FxHashSet::default();
    let mut wildcards = rustc_hash::FxHashMap::default();
    for (ci, cmd) in commands.iter().enumerate() {
        let output = cmd.output();
        let overwrite = output.is_some_and(|os| os.overwrite);
        let dedup = classes && output.is_some_and(|os| os.only_if_write.is_none());
        for (item_index, spec) in cmd.indexed_specs() {
            if spec.common {
                commons.push((&spec.file, SpecAt { ordinary: true, priority: ci, cmd_index: ci as u32, item_index }));
            }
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
                if spec.file_sensitive() {
                    sensitive.push((spec, at));
                } else {
                    others.push((at, spec.sections()));
                }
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
                others.push((at, std::slice::from_ref(pattern)));
            }
        }
    }
    let by_file = (sensitive.len() > FEW).then(|| {
        let (files, rest) = FileIndex::new(sensitive.iter().map(|(spec, at)| (&spec.file, *at)));
        (files.len() > FEW).then(|| {
            let mut index = SpecIndexBuilder::default();
            others.iter().for_each(|&(at, sections)| index.add(at, sections));
            let rest: rustc_hash::FxHashSet<_> = rest.into_iter().collect();
            sensitive.iter().filter(|(_, at)| rest.contains(at)).for_each(|&(spec, at)| index.add(at, spec.sections()));
            ByFile { files, others: index.finish() }
        })
    });
    let (files, others) = FileIndex::new(commons.iter().copied());
    let commons = Some(Commons { files, others, all: commons.into_iter().map(|(_, at)| at).collect() });
    ScriptIndex { all: index.finish(), by_file: by_file.flatten(), commons }
}
