use bald_input_origin::Source;
use bald_script_decls::{AddressOverrides, Insert, MemoryRegion, PhdrDecl};
use bald_script_expr::{Assign, AssignId, Expr};
use bald_script_file_match::FilePattern;
use bald_script_name::Name;
use bald_script_spec_index::{SpecIndex, pattern_bits};
use bald_symbol_pattern::Pattern;
bald_id::define_u32_id! {
    /// Document-order identity of an input-section specification.
    pub struct InputSpecId;
}
use bald_script_sort_kind::{FileSort, SortKind};
/// Only append patterns with their own sort and exclusions.
/// ```compile_fail,E0616
/// fn swap(spec: &mut bald_script_sections::InputSpec) { spec.sections.swap(0, 1); }
/// ```
#[derive(Clone, Debug)]
pub struct InputSpec {
    /// Script-wide encounter order across files, preserving hot/cold pattern order.
    pub rank: InputSpecId,
    pub file: FilePattern,
    /// `EXCLUDE_FILE(...)`: files this spec skips.
    pub exclude: Vec<FilePattern>,
    sections: Vec<Pattern>,
    /// `*(COMMON)`: this spec also claims allocated common symbols.
    pub common: bool,
    /// Whether it also claims the common symbols of files no spec matches:
    /// GNU ld puts those in the first section that names `COMMON`.
    pub common_default: bool,
    /// `KEEP(...)`: the sections it matches survive `--gc-sections`.
    pub keep: bool,
    /// `SORT...(...)`: how the matched sections are ordered.
    pub sort: SortKind,
    pattern_sorts: Vec<(SortKind, bool)>,
    /// `SORT(file)(...)`: how the files they come from are ordered.
    pub file_sort: FileSort,
    /// Required and forbidden (`!`) flags from `INPUT_SECTION_FLAGS(...)`.
    pub want_flags: u64,
    pub reject_flags: u64,
}
impl InputSpec {
    #[inline]
    pub fn new(rank: InputSpecId, file: FilePattern) -> Self {
        Self {
            rank,
            file,
            exclude: vec![],
            sections: vec![],
            common: false,
            common_default: false,
            keep: false,
            sort: SortKind::None,
            pattern_sorts: vec![],
            file_sort: FileSort::None,
            want_flags: 0,
            reject_flags: 0,
        }
    }
    /// Default selector for an ordering fragment. Only .bss also claims COMMON.
    #[inline(always)]
    pub fn wildcard(rank: InputSpecId, common: bool) -> Self {
        Self {
            rank,
            file: FilePattern::any(),
            exclude: vec![],
            sections: vec![Pattern::Any],
            common,
            common_default: common,
            keep: false,
            sort: SortKind::None,
            pattern_sorts: vec![(SortKind::None, false)],
            file_sort: FileSort::None,
            want_flags: 0,
            reject_flags: 0,
        }
    }
    pub fn sections(&self) -> &[Pattern] {
        &self.sections
    }
    /// Pattern sort and SORT_NONE flag. The omitted tail inherits the description's sort.
    pub fn pattern_sorts(&self) -> &[(SortKind, bool)] {
        &self.pattern_sorts
    }
    #[inline]
    pub fn update_sorts(&mut self, mut update: impl FnMut(&Pattern, &mut SortKind, &bool)) {
        if self.pattern_sorts.len() < self.sections.len() {
            self.pattern_sorts.resize(self.sections.len(), (self.sort, false));
        }
        for (pattern, (kind, none)) in self.sections.iter().zip(&mut self.pattern_sorts) {
            update(pattern, kind, none);
        }
    }
    #[inline]
    pub fn matches(&self, file: Source<'_>, section: &[u8], flags: u64) -> bool {
        let Some(scope) = self.file.scopes().filter(|s| s.has_file_exclusions()) else {
            return self.matches_flags(flags)
                && self.sections.iter().any(|p| p.matches(section))
                && self.matches_file(file);
        };
        self.matches_flags(flags)
            && self.matches_file(file)
            && self.sections.iter().enumerate().any(|(i, p)| p.matches(section) && scope.section_matches(i, file))
    }
    #[inline]
    pub fn matches_file<'f>(&self, file: impl Into<Source<'f>>) -> bool {
        if self.file.is_any() && self.exclude.is_empty() {
            return true;
        }
        let file = file.into();
        !self.exclude.iter().any(|p| p.matches_exclusion(file)) && self.file.matches(file)
    }
    pub fn matches_flags(&self, flags: u64) -> bool {
        flags & self.want_flags == self.want_flags && flags & self.reject_flags == 0
    }
    #[inline]
    pub fn file_sensitive(&self) -> bool {
        !self.file.is_any() || !self.exclude.is_empty() || self.file.scopes().is_some_and(|s| s.has_file_exclusions())
    }
    pub fn add_section(&mut self, name: &str, exclusions: Vec<FilePattern>) {
        self.add_pattern(Pattern::parse(name), exclusions, Some((SortKind::None, false)));
    }
    /// An omitted sort inherits from the description until the next explicit sort or edit.
    pub fn add_pattern(&mut self, pattern: Pattern, exclusions: Vec<FilePattern>, sort: Option<(SortKind, bool)>) {
        if pattern.matches(b"COMMON") {
            self.add_common(exclusions.clone());
        }
        if !exclusions.is_empty() {
            self.file.scopes_mut().add_section(self.sections.len(), exclusions);
        }
        if let Some(sort) = sort {
            self.pattern_sorts.resize(self.sections.len(), (self.sort, false));
            self.pattern_sorts.push(sort);
        }
        self.sections.push(pattern);
    }
    pub fn add_common(&mut self, exclusions: Vec<FilePattern>) {
        if !exclusions.is_empty() || self.file.scopes().is_some() {
            self.file.scopes_mut().add_common(self.common, exclusions);
        }
        self.common = true;
    }
    #[inline]
    pub fn matches_common_file(&self, file: Source<'_>) -> bool {
        self.matches_file(file) && self.file.scopes().is_none_or(|scope| scope.common_matches(file))
    }
    /// Whether it claims the common symbols of every file, or of those left over.
    pub fn takes_other_commons(&self) -> bool {
        let every = || {
            self.file.is_any()
                && self.exclude.is_empty()
                && !self.file.scopes().is_some_and(|scope| scope.common_is_selected())
        };
        self.common_default || every()
    }
}
const _: () = assert!(size_of::<InputSpec>() == size_of::<FilePattern>() + 3 * size_of::<Vec<Pattern>>() + 32);
fn relro_command_range(commands: &[Command]) -> std::ops::Range<usize> {
    let mut start = None;
    for (index, command) in commands.iter().enumerate() {
        if matches!(command, Command::Assign(assign) if assign.expr.marks_relro_end())
            || matches!(command, Command::Assert(expr, _) if expr.marks_relro_end())
        {
            return start.unwrap_or(index)..index;
        }
        if let Command::Assign(assign) = command
            && assign.expr.any(&|expr| matches!(expr, Expr::DataSegmentAlign(..)))
        {
            start = Some(index + 1);
        }
    }
    0..0
}

#[derive(Clone, Debug)]
pub enum SecCommand {
    Assign(Assign),
    Input(InputSpec),
    /// BYTE/SHORT/LONG/QUAD data: little-endian at `.`, without extra alignment.
    Data(DataCommand),
    /// `FILL(e)`: the pattern padding takes from here on.
    Fill(Fill),
}
/// One `BYTE`/`SHORT`/`LONG`/`QUAD` command.
#[derive(Clone, Debug)]
pub struct DataCommand {
    /// Position among the script's data commands, in document order:
    /// binning records where each one lands, layout evaluates it there.
    pub id: bald_script_expr::DataCommandId,
    pub size: u8,
    pub expr: Expr,
}
/// Source-width padding bytes, repeated most significant byte first.
#[derive(Debug, Clone)]
pub struct Fill {
    pub bytes: Vec<u8>,
}
#[derive(Clone, Debug, Default)]
pub struct OutputSection {
    pub name: bald_script_name::Name,
    pub overwrite_orphan: bool,
    /// GNU section-ordering fragment followed by its default input selector.
    pub ordering_fragment: bool,
    /// This description takes input-selection precedence over SECTIONS.
    pub overwrite: bool,
    pub addr: Option<Expr>,
    /// `: ALIGN(n)` — the section's alignment, overriding the inputs' max.
    pub align: Option<Expr>,
    /// `: SUBALIGN(n)` — the alignment forced on every input section in it.
    pub subalign: Option<Expr>,
    /// `(NOLOAD)`: occupies address space, no file contents.
    pub noload: bool,
    /// `(READONLY)`: clear SHF_WRITE even for writable inputs.
    pub readonly: bool,
    pub sh_type: Option<u32>,
    pub type_expression: Option<Box<Expr>>,
    /// INFO, COPY, DSECT and OVERLAY output sections are not allocated.
    pub nonalloc: bool,
    pub raw_contents: bool,
    /// `> region`: the memory region the section's addresses come from.
    pub region: Option<bald_script_name::Name>,
    /// `AT > region`: the region its LOAD address comes from.
    pub lma_region: Option<bald_script_name::Name>,
    /// `AT(expr)`: an explicit load address.
    pub at: Option<Expr>,
    /// `ALIGN_WITH_INPUT`: the load address takes the same alignment padding
    /// as the address, so the two keep their distance.
    pub align_with_input: bool,
    /// `=fill`: what padding inside this section is made of.
    pub fill: Option<Fill>,
    /// `:name`: the declared segments this section belongs to. Empty means
    /// "the same ones as the section before it", which is ld's rule.
    pub phdrs: Vec<bald_script_name::Name>,
    /// `ONLY_IF_RO` / `ONLY_IF_RW`: the description accepts only read-only
    /// (false) or only writable (true) input sections. ld's own script
    /// declares `.eh_frame` twice this way, once in each segment.
    pub only_if_write: Option<bool>,
    /// A CLASS reference preserves its output header even after its inputs were consumed.
    pub class_reference: bool,
    /// Membership in an `OVERLAY` group: every section in one group runs at
    /// the same address and is stored at a different one, so a program can
    /// swap them in and out of the same memory.
    pub overlay: Option<u32>,
    /// The group's lead (first) member. It carries the group's address and
    /// load address, and its statement keeps the group's effects even when
    /// it is empty: GNU still positions the group, LLD keeps its header.
    pub overlay_lead: bool,
    /// `SPECIAL`: one of ppc32's per-PLT-ABI `.got`/`.plt` descriptions.
    pub special: bool,
    pub body: Vec<SecCommand>,
}
impl OutputSection {
    /// LLD emits descriptions containing ordinary assignments even without inputs.
    pub fn retains_empty_header(&self) -> bool {
        self.overlay_lead || self.body.iter().any(|item| matches!(item, SecCommand::Assign(a) if !a.provide))
    }

    /// `.name ALIGN(n) :` only rounds `.` up, so it is an alignment
    /// rather than a placement, and a layout that does not own addresses can
    /// still honor it.
    #[expect(clippy::wildcard_enum_match_arm)]
    fn addr_align(&self) -> Option<&Expr> {
        match self.addr.as_ref()? {
            Expr::Align(None, a) => Some(a),
            Expr::Align(Some(v), a) if **v == Expr::Dot => Some(a),
            _ => None,
        }
    }
    pub fn has_fixed_addr(&self) -> bool {
        self.addr.is_some() && self.addr_align().is_none()
    }
    /// Whether GNU ld makes this section, when no input is in it, for a data
    /// command and so read-only: an assignment or `FILL` before the command
    /// makes it writable unless it is `(READONLY)`.
    pub fn made_by_data(&self) -> bool {
        let mut statements = self.body.iter().filter(|command| !matches!(command, SecCommand::Input(_)));
        let data = |command: &SecCommand| matches!(command, SecCommand::Data(_));
        statements.next().is_some_and(data) || self.readonly && statements.any(data)
    }
}
#[derive(Clone, Debug)]
pub enum Command {
    Assign(Assign),
    Output(Box<OutputSection>),
    /// `/DISCARD/ : { ... }`
    Discard(bald_script_decls::Discard<InputSpec>),
    /// `ASSERT(cond, "message");` between output sections.
    Assert(Expr, bald_script_name::Name),
}
/// Where the script says an input section goes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Place<'a> {
    /// `/DISCARD/`: drop the section entirely.
    Discard,
    /// Into this output section, as the `rank`th input spec of the script.
    Into { name: &'a [u8], rank: InputSpecId, sort: SortKind, keep: bool },
}
impl Sections {
    /// Does LLD mode write out the space `output` only reserves? A fill gives
    /// it contents, and read-only space needs file bytes because loaders cannot
    /// zero the end of a read-only segment. Firmware's reserved space stays out
    /// of the file: a `PHDRS` script that loads no ELF headers, or a first
    /// section left at address 0, where no headers fit in front.
    pub fn stores_space(&self, output: &OutputSection, writable: bool) -> bool {
        let firmware = || {
            if !self.phdrs.is_empty() {
                return !self.phdrs.iter().any(|header| header.filehdr || header.phdrs);
            }
            let placed = |command: &Command| match command {
                Command::Assign(assignment) => assignment.is_dot(),
                Command::Output(_) => true,
                Command::Discard(_) | Command::Assert(..) => false,
            };
            matches!(self.commands.iter().find(|command| placed(command)),
                Some(Command::Output(first)) if std::ptr::eq(&**first, output)
                    && first.addr.is_none() && first.region.is_none() && self.regions.is_empty())
        };
        self.lld
            && (output.fill.is_some()
                || output.body.iter().any(|item| matches!(item, SecCommand::Fill(_)))
                || !writable && !output.noload && !firmware())
    }
    /// Whether LLD keeps output command `index`, with its class's flags, because
    /// a class it refers to matched something (its `boundary` bit), even while
    /// every member is in another output.
    pub fn holds_class(&self, boundary: bool, index: Option<usize>) -> bool {
        boundary
            && self.lld
            && index.and_then(|index| self.commands.get(index)?.output()).is_some_and(|o| o.class_reference)
    }
    /// GNU ld accepts an implicit assignment-only script with no location counter edits, MEMORY or PHDRS.
    pub fn only_assignments(&self) -> Option<Vec<&Assign>> {
        if !self.regions.is_empty() || !self.phdrs.is_empty() {
            return None;
        }
        self.commands
            .iter()
            .map(|command| match command {
                Command::Assign(a) if !a.is_dot() => Some(a),
                Command::Assign(_) | Command::Output(_) | Command::Discard(_) | Command::Assert(..) => None,
            })
            .collect()
    }
    /// Literal input files such as `crt0.o(.text)` in script order, the order ld loads them during its statement walk.
    pub fn named_files_bytes(&self) -> Vec<&[u8]> {
        if !self.file_sensitive {
            return Vec::new();
        }
        self.commands.iter().flat_map(Command::input_specs).filter_map(|spec| spec.file.named_file_bytes()).collect()
    }
    pub fn named_files(&self) -> Vec<std::borrow::Cow<'_, str>> {
        if !self.file_sensitive {
            return Vec::new();
        }
        (self.commands.iter()).flat_map(Command::input_specs).filter_map(|spec| spec.file.named_identity()).collect()
    }
}
impl SecCommand {
    pub fn input(&self) -> Option<&InputSpec> {
        let Self::Input(input) = self else { return None };
        Some(input)
    }
    pub fn assign(&self) -> Option<&Assign> {
        let Self::Assign(assign) = self else { return None };
        Some(assign)
    }
}
impl Command {
    /// All assignments in source order, including writes to the location counter.
    #[inline]
    pub fn assignments(&self) -> impl Iterator<Item = &Assign> + Clone {
        let (top, body): (Option<&Assign>, &[SecCommand]) = match self {
            Self::Assign(a) => (Some(a), &[]),
            Self::Output(o) => (None, &o.body),
            Self::Discard(_) | Self::Assert(..) => (None, &[]),
        };
        top.into_iter().chain(body.iter().filter_map(SecCommand::assign))
    }
    #[inline]
    pub fn output(&self) -> Option<&OutputSection> {
        let Self::Output(output) = self else { return None };
        Some(output)
    }
    pub fn phdrs(&self) -> &[bald_script_name::Name] {
        match self {
            Self::Output(output) => &output.phdrs,
            Self::Discard(discard) => &discard.phdrs,
            Self::Assign(_) | Self::Assert(..) => &[],
        }
    }
    /// The input descriptions of a `/DISCARD/` or output section, in order.
    pub fn input_specs(&self) -> impl Iterator<Item = &InputSpec> {
        self.indexed_specs().map(|(_, spec)| spec)
    }
    /// Move the ranks of its input descriptions behind `by` other ones.
    pub fn shift_ranks(&mut self, by: usize) {
        let (specs, body): (&mut [InputSpec], &mut [SecCommand]) = match self {
            Command::Discard(specs) => (specs, &mut []),
            Command::Output(output) => (&mut [], &mut output.body),
            Command::Assign(_) | Command::Assert(..) => (&mut [], &mut []),
        };
        let body =
            body.iter_mut().filter_map(|item| if let SecCommand::Input(spec) = item { Some(spec) } else { None });
        specs
            .iter_mut()
            .chain(body)
            .for_each(|spec| spec.rank = InputSpecId::from_usize_unchecked(by + spec.rank.index()));
    }
    /// Each input spec with its position among the command's specs or body items.
    pub fn indexed_specs(&self) -> impl Iterator<Item = (usize, &InputSpec)> {
        let (specs, body): (&[InputSpec], &[SecCommand]) = match self {
            Command::Discard(specs) => (specs, &[]),
            Command::Output(output) => (&[], &output.body),
            Command::Assign(_) | Command::Assert(..) => (&[], &[]),
        };
        specs.iter().enumerate().chain(body.iter().enumerate().filter_map(|(i, c)| Some((i, c.input()?))))
    }
}
fn command_bloom(cmd: &Command) -> u64 {
    (cmd.input_specs()).flat_map(|spec| spec.sections.iter()).fold(0, |bits, pattern| bits | pattern_bits(pattern))
}
pub type Classes = rustc_hash::FxHashMap<Name, bald_script_class_state::Class<InputSpec>>;
/// Editable commands. Freeze them before deciding constraints.
///
/// ```compile_fail,E0599
/// bald_script_sections::Sections::default().decide_constraints(&[]);
/// ```
/// ```compile_fail,E0599
/// bald_script_sections::Sections::default().decide_live_constraints(&[]);
/// ```
#[derive(Clone, Debug, Default)]
pub struct Sections {
    outputs: bald_par::Once<rustc_hash::FxHashMap<Name, Vec<usize>>>,
    /// Each assigned name, and whether every assignment to it reads that name.
    assigned: bald_par::Once<rustc_hash::FxHashMap<Name, bool>>,
    at_effects: bald_par::Once<bald_layout_script_loadaddr::effects::Index>,
    pub cli_defined: bald_script_assignments::cli::Definitions,
    pub type_observations: bald_par::Once<Option<Box<rustc_hash::FxHashSet<AssignId>>>>,
    pub assignment_dependencies: bald_par::Once<bool>,
    /// Location symbols (GNU ld PR 32867) and names assigned only between sections: `bald-script-locations`.
    pub location_symbols: bald_par::Once<[rustc_hash::FxHashSet<bald_script_name::Name>; 2]>,
    /// Where chains of INSERT anchors end: `bald-layout-insert-contract`.
    pub insert_ends: bald_par::Once<Vec<Option<usize>>>,
    pub classes: Option<Box<Classes>>,
    pub check_assignment_arithmetic: bool,
    pub lld: bool,
    /// A number assigned to `.` in a section is an address unless it is behind `.`.
    pub dot_addresses: bool,
    pub pending_inserts: bool,
    /// Keep first-match input claims in source order when INSERT moves outputs.
    pub match_source_order: bool,
    pub noinhibit_exec: bool,
    /// `-s`: the output has no symbol table.
    pub strip_all: bool,
    has_deferred_types: bool,
    /// GNU positional sections follow the built-in descriptions.
    pub default_precedes: bool,
    /// GNU -r has no built-in COMMON allocation before positional descriptions.
    pub common_before_default: bool,
    /// Shared GNU scripts provide their bounds instead of overriding definitions.
    pub default_bounds_provided: bool,
    has_output_addresses: bool,
    has_ordering_fragments: bool,
    relro_commands: std::ops::Range<usize>,
    /// Private with everything derived from it below: mutation goes through
    /// [`Self::edit_commands`], which rebuilds them all.
    commands: bald_script_assignments::commands::Commands<Command>,
    spec_flags: Vec<(bool, SortKind, FileSort)>,
    /// Insert descriptions into the built-in layout, or replace it when absent.
    pub inserts: Vec<Insert>,
    /// What of a replacing layout goes among the orphans, in this order.
    pub orphan_inserts: Vec<bald_script_decls::OrphanInsert>,
    regions: Vec<MemoryRegion>,
    aliases: bald_script_aliases::Aliases,
    phdrs: Vec<PhdrDecl>,
    discard_orphans: bool,
    sane_expr: bool,
    common_page_size: u64,
    pub z: bald_script_relro_types::ZRelro,
    bloom: u64,
    /// Built on first claim by `bald-script-claim`, which owns the matching rules.
    index: bald_par::Once<SpecIndex>,
    index_source_order: bool,
    constrained: bool,
    file_sensitive: bool,
    has_common: bool,
    overrides: AddressOverrides,
    dropped: bald_par::Once<Box<bald_script_clause_policy::constraints::Decision>>,
    linker_file: bald_par::Once<Box<bald_input_origin::OwnedSource>>,
    pub lazy_warnings: bald_script_decls::LazyWarnings,
}
/// A command sequence sealed for constraint decisions and subsequent readers.
///
/// ```compile_fail,E0596
/// let mut script = bald_script_sections::Sections::default().freeze();
/// script.decide_constraints(&[]);
/// script.edit_commands(Vec::clear);
/// ```
/// ```compile_fail,E0596
/// let script = std::sync::Arc::new(bald_script_sections::Sections::default());
/// let mut frozen = script.freeze_shared();
/// frozen.decide_live_constraints(&[]);
/// frozen.replace_commands(Vec::new());
/// ```
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct ClaimState<'a> {
    pub index: &'a bald_par::Once<SpecIndex>,
    pub index_source_order: bool,
    pub bloom: u64,
    pub constrained: bool,
    pub has_common: bool,
    pub has_ordering_fragments: bool,
    pub decision: Option<&'a bald_script_clause_policy::constraints::Decision>,
}
#[derive(Clone, Copy, Debug)]
#[repr(transparent)]
pub struct Frozen<S = Sections>(S);
impl<S: std::borrow::Borrow<Sections>> std::ops::Deref for Frozen<S> {
    type Target = Sections;
    fn deref(&self) -> &Sections {
        self.0.borrow()
    }
}
impl<S: std::borrow::Borrow<Sections>> Frozen<S> {
    /// A writable input drops an `ONLY_IF_RO` description. `ONLY_IF_RW` requires a writable input.
    /// Inputs of a dropped description fall through to later descriptions or become orphans.
    /// Each input supplies its writability and the result of `bald_script_claim::Claim::constrained_matches`.
    pub fn decide_constraints(&self, met: &[(bool, Vec<u32>)]) {
        self.decide_in::<false>(met);
    }
    pub fn decide_live_constraints(&self, met: &[(bool, Vec<u32>)]) {
        self.decide_in::<true>(met);
    }
    fn decide_in<const AFTER_GC: bool>(&self, met: &[(bool, Vec<u32>)]) {
        let wanted = self.commands.iter().map(|command| match command {
            Command::Output(output) => output.only_if_write,
            Command::Assign(_) | Command::Discard(_) | Command::Assert(..) => None,
        });
        let decision = bald_script_clause_policy::constraints::decide(wanted, met, AFTER_GC);
        let _ = self.dropped.set(Box::new(decision));
    }
}
impl Frozen {
    pub fn resolve_types<E>(&mut self, eval: impl FnMut(&Expr) -> Result<u32, E>) -> Result<(), E> {
        self.0.resolve_types(eval)
    }
}
impl Sections {
    pub fn freeze(self) -> Frozen {
        Frozen(self)
    }
    /// Borrow the same commands for resolution, GC and layout without cloning the Arc.
    pub fn freeze_shared(self: &std::sync::Arc<Self>) -> Frozen<&Self> {
        Frozen(self)
    }
    #[doc(hidden)]
    pub fn from_parsed(
        commands: Vec<Command>,
        spec_flags: Vec<(bool, SortKind, FileSort)>,
        inserts: Vec<Insert>,
        regions: Vec<MemoryRegion>,
        aliases: Vec<(bald_script_name::Name, bald_script_name::Name)>,
        phdrs: Vec<PhdrDecl>,
    ) -> Self {
        let mut sections = Self {
            commands: commands.into(),
            spec_flags,
            inserts,
            regions,
            aliases: bald_script_aliases::Aliases::new(aliases),
            phdrs,
            common_page_size: 0x1000,
            ..Self::default()
        };
        sections.rebuild();
        sections
    }
    fn rebuild(&mut self) {
        self.outputs.take();
        self.assigned.take();
        self.at_effects.take();
        self.insert_ends.take();
        self.assignment_dependencies.take();
        self.location_symbols.take();
        let commands = &self.commands;
        self.relro_commands = relro_command_range(commands);
        self.bloom = commands.iter().map(command_bloom).fold(0, |a, b| a | b);
        self.index.take();
        self.index_source_order = self.match_source_order;
        let specs = || commands.iter().flat_map(Command::input_specs);
        (self.file_sensitive, self.has_common) =
            (specs().any(InputSpec::file_sensitive), specs().any(|spec| spec.common));
        let outputs = || commands.iter().filter_map(Command::output);
        self.has_ordering_fragments = outputs().any(|os| os.ordering_fragment);
        self.constrained = outputs().any(|os| os.only_if_write.is_some());
        self.has_deferred_types = outputs().any(|os| os.type_expression.is_some());
        self.has_output_addresses =
            outputs().any(|os| os.addr.is_some() || os.region.is_some() || os.lma_region.is_some() || os.at.is_some());
    }
    /// The flags `INPUT_SECTION_FLAGS` tests a common symbol by. LLD gives
    /// each a writable section; GNU ld's `COMMON` sections have none.
    pub fn common_flags(&self) -> u64 {
        if self.lld { bald_elf_types::SHF_ALLOC | bald_elf_types::SHF_WRITE } else { 0 }
    }
    pub fn commands(&self) -> &bald_script_assignments::commands::Commands<Command> {
        &self.commands
    }
    /// Edit and rebuild derived caches. Callers maintain INSERT positions.
    /// A recovered Arc owner still cannot edit after decisions, whose inputs are no longer available.
    pub fn edit_commands<R>(&mut self, edit: impl FnOnce(&mut Vec<Command>) -> R) -> R {
        assert!(self.dropped.get().is_none(), "cannot change script commands after deciding constraints");
        // A caught unwind must not expose indices from before a partial edit.
        struct Rebuild<'a>(&'a mut Sections);
        impl Drop for Rebuild<'_> {
            fn drop(&mut self) {
                self.0.rebuild();
            }
        }
        let guard = Rebuild(self);
        edit(&mut guard.0.commands)
    }
    pub fn into_commands(self) -> Vec<Command> {
        self.commands.into_vec()
    }
    pub fn replace_commands(&mut self, commands: Vec<Command>) {
        self.edit_commands(|current| *current = commands);
    }
    /// KEEP and the sort orders of each input pattern, by rank.
    pub fn spec_flags(&self) -> &[(bool, SortKind, FileSort)] {
        &self.spec_flags
    }
    pub fn replace_spec_flags(&mut self, flags: Vec<(bool, SortKind, FileSort)>) {
        self.spec_flags = flags;
    }
    /// Seed the generated-name selection from the walk that numbered these
    /// commands (see `bald_script_assignments::commands::Commands::seed`).
    pub fn seed_assignments(&mut self, parsed: bald_script_assignments::parsed::Parsed) {
        self.commands.seed(parsed);
        self.location_symbols.take();
    }
    /// Set each deferred `TYPE` from its expression. No derived fact reads a
    /// section type, so this rebuilds nothing and is valid in any phase.
    pub fn resolve_types<E>(&mut self, mut eval: impl FnMut(&Expr) -> Result<u32, E>) -> Result<(), E> {
        for command in self.commands.iter_mut() {
            if let Command::Output(os) = command
                && let Some(expression) = os.type_expression.as_deref()
            {
                os.sh_type = Some(eval(expression)?);
            }
        }
        Ok(())
    }
    pub fn has_deferred_types(&self) -> bool {
        self.has_deferred_types
    }
    /// Output descriptions parsed between the DATA_SEGMENT RELRO markers.
    pub fn relro_commands(&self) -> std::ops::Range<usize> {
        self.relro_commands.clone()
    }
    pub fn has_output_addresses(&self) -> bool {
        self.has_output_addresses
    }
    pub fn file_sensitive(&self) -> bool {
        self.file_sensitive
    }
    /// What `bald-script-claim` matches against, and the facts that let it skip a section early.
    #[doc(hidden)]
    pub fn claim_state(&self) -> ClaimState<'_> {
        ClaimState {
            index: &self.index,
            index_source_order: self.index_source_order,
            bloom: self.bloom,
            constrained: self.constrained,
            has_common: self.has_common,
            has_ordering_fragments: self.has_ordering_fragments,
            decision: self.dropped.get().map(|decision| &**decision),
        }
    }
    pub fn set_linker_file(&self, file: Source<'_>) {
        let _ = self.linker_file.set(Box::new(file.to_owned_source()));
    }
    pub fn linker_file(&self) -> Source<'_> {
        (self.linker_file.get()).map_or_else(|| "".into(), |file| file.source())
    }
    /// Whether the link dropped this command, an `ONLY_IF_RO`/`ONLY_IF_RW`
    /// description whose inputs did not qualify: ld then acts as though
    /// the script never had it.
    pub fn dropped(&self, command: usize) -> bool {
        self.dropped.get().is_some_and(|decision| decision.dropped[command])
    }
    pub fn overrides(&self) -> &AddressOverrides {
        &self.overrides
    }
    pub fn set_overrides(&mut self, overrides: AddressOverrides) {
        self.overrides = overrides;
    }
    /// `LD_FEATURE("SANE_EXPR")`: numbers outside sections are plain
    /// numbers rather than absolute addresses.
    pub fn sane_expr(&self) -> bool {
        self.sane_expr
    }
    pub fn set_sane_expr(&mut self) {
        self.sane_expr = true;
    }
    pub fn common_page_size(&self) -> u64 {
        self.common_page_size
    }
    pub fn set_common_page_size(&mut self, size: u64) {
        self.common_page_size = size;
    }
    /// `--orphan-handling=discard`: drop what no description claims.
    pub fn set_discard_orphans(&mut self) {
        self.discard_orphans = true;
    }
    pub fn names(&self) -> impl Iterator<Item = &[u8]> {
        (self.commands.iter()).filter_map(|c| Some(c.output()?.name.as_bytes()))
    }
    pub fn has_dropped(&self) -> bool {
        self.dropped.get().is_some_and(|commands| commands.dropped.iter().any(|&dropped| dropped))
    }
    /// All named assignments in statement order, before PROVIDE selection.
    #[inline]
    pub fn symbol_assignments(&self) -> impl Iterator<Item = &Assign> + Clone {
        self.commands.iter().flat_map(Command::assignments).filter(|a| !a.is_dot())
    }
    /// Script assignments in order, excluding PROVIDEs after a definition of
    /// the same name. Input-definition and reference checks still belong to
    /// resolution. Assignment identities let layout skip exactly these nodes.
    pub fn effective_assignments(&self) -> impl Iterator<Item = &Assign> {
        self.commands.effective(self.symbol_assignments())
    }
    /// A built-in unconditional assignment follows the user's assignment.
    pub fn default_overrides(&self, name: &[u8]) -> bool {
        !self.lld
            && self.default_precedes
            && !self.default_bounds_provided
            && bald_script_linker_made::unconditional_bound(name)
    }
    /// Explicit ABSOLUTE() and expressions independent of places yield SHN_ABS.
    pub fn absolute_symbols(&self) -> Vec<&[u8]> {
        self.effective_assignments()
            .filter(|a| a.expr.has_absolute() || !a.expr.is_place_relative())
            .map(|a| a.name.as_bytes())
            .collect()
    }
    pub fn symbols(&self) -> Vec<(&[u8], bool, bool)> {
        self.effective_assignments().map(|a| (a.name.as_bytes(), a.provide, a.hidden)).collect()
    }

    fn assigned(&self) -> &rustc_hash::FxHashMap<Name, bool> {
        self.assigned.get_or_init(|| {
            let mut names = rustc_hash::FxHashMap::default();
            for assign in self.symbol_assignments() {
                *names.entry(assign.name.clone()).or_insert(true) &= assign.expr.reads_value(assign.name.as_bytes());
            }
            names
        })
    }
    /// Whether [`Self::symbols`] has `name`: it leaves out only PROVIDEs of names it has already.
    pub fn assigns(&self, name: &[u8]) -> bool {
        self.assigned().contains_key(name)
    }
    /// Whether the script assigns `name`, and only from itself.
    pub fn assigns_from_itself(&self, name: &[u8]) -> bool {
        self.assigned().get(name) == Some(&true)
    }

    /// Does the script mark where the RELRO region ends? Without the mark
    /// there is nothing to build a PT_GNU_RELRO from: the linker may not
    /// round the region up itself when the addresses are the script's.
    pub fn marks_relro_end(&self) -> bool {
        self.commands.iter().any(|cmd| match cmd {
            Command::Assign(a) => a.expr.marks_relro_end(),
            Command::Assert(e, _) => e.marks_relro_end(),
            Command::Output(os) => os.body.iter().filter_map(SecCommand::assign).any(|a| a.expr.marks_relro_end()),
            Command::Discard(_) => false,
        })
    }

    /// GNU ld makes a RELRO region only once DATA_SEGMENT_END closes the data
    /// segment DATA_SEGMENT_ALIGN opened. LLD needs neither.
    pub fn leaves_data_segment_open(&self) -> bool {
        let any = |marks: fn(&Expr) -> bool| {
            self.commands.iter().any(|cmd| match cmd {
                Command::Assign(a) => a.expr.any(&|e| marks(e)),
                Command::Assert(e, _) => e.any(&|e| marks(e)),
                Command::Output(os) => os.body.iter().filter_map(SecCommand::assign).any(|a| a.expr.any(&|e| marks(e))),
                Command::Discard(_) => false,
            })
        };
        !self.lld && any(|e| matches!(e, Expr::DataSegmentAlign(..))) && !any(|e| matches!(e, Expr::DataSegmentEnd(_)))
    }

    /// Whether the script's DATA_SEGMENT commands make a PT_GNU_RELRO.
    pub fn makes_relro(&self) -> bool {
        self.marks_relro_end() && !self.leaves_data_segment_open()
    }

    /// SIZEOF_HEADERS causes ld to load the headers.
    pub fn reads_headers_size(&self) -> bool {
        let reads = |e: &Expr, out: &mut Vec<&[u8]>| out.extend(e.reads_headers_size().then_some(b"".as_slice()));
        !self.refs(reads).is_empty()
    }

    /// Symbol names read by expressions, including input definitions.
    pub fn symbol_refs(&self) -> Vec<&[u8]> {
        self.refs(Expr::symbol_refs)
    }

    /// [`Self::symbol_refs`] excluding DEFINED-only reads ([`Expr::value_refs`]).
    pub fn value_refs(&self) -> Vec<&[u8]> {
        self.refs(Expr::value_refs)
    }

    pub fn refs<'a>(&'a self, f: impl Fn(&'a Expr, &mut Vec<&'a [u8]>) + Copy) -> Vec<&'a [u8]> {
        let mut out = Vec::new();
        self.phdrs.iter().flat_map(|phdr| phdr.at.iter().chain(&phdr.flags)).for_each(|e| f(e, &mut out));
        for region in &self.regions {
            f(&region.origin, &mut out);
            f(&region.length, &mut out);
        }
        for cmd in &self.commands {
            match cmd {
                Command::Assign(a) => f(&a.expr, &mut out),
                Command::Assert(e, _) => f(e, &mut out),
                Command::Output(os) => {
                    for e in os.addr.iter().chain(&os.align).chain(&os.subalign).chain(&os.at) {
                        f(e, &mut out);
                    }
                    for c in &os.body {
                        match c {
                            SecCommand::Assign(a) => f(&a.expr, &mut out),
                            SecCommand::Data(d) => f(&d.expr, &mut out),
                            SecCommand::Input(_) | SecCommand::Fill(_) => {}
                        }
                    }
                }
                Command::Discard(_) => {}
            }
        }
        out
    }

    /// `INSERT AFTER|BEFORE`, when the script only adds to the layout.
    pub fn insert(&self) -> Option<&Insert> {
        self.inserts.first()
    }

    /// Each INSERT moves only commands preceding that statement.
    pub fn insert_groups(&self) -> impl Iterator<Item = (&Insert, std::ops::Range<usize>)> {
        self.inserts.iter().map(|insert| {
            let end = insert.commands.end.min(self.commands.len());
            (insert, insert.commands.start.min(end)..end)
        })
    }
    /// Commands following the final INSERT stay before the default script.
    pub fn insert_trailing(&self) -> std::ops::Range<usize> {
        self.inserts.last().map_or(self.commands.len(), |insert| insert.commands.end)..self.commands.len()
    }

    /// GNU ld's default script runs unchanged, ahead of these assignments (`--defsym x=_end+4`).
    pub fn only_assigns_after_default(&self) -> bool {
        !self.lld
            && !self.owns_addresses()
            && self.inserts.iter().all(|insert| insert.anchor().is_none())
            && self.commands.iter().all(|command| matches!(command, Command::Assign(_) | Command::Assert(..)))
    }
    pub fn regions(&self) -> &[MemoryRegion] {
        &self.regions
    }

    /// Replacing scripts and positional MEMORY/PHDRS own the address pass.
    pub fn owns_addresses(&self) -> bool {
        self.inserts.is_empty() || self.default_precedes && (!self.regions.is_empty() || !self.phdrs.is_empty())
    }
    /// LLD OVERWRITE_SECTIONS retains built-in ordering for unclaimed arrays.
    #[inline]
    pub fn owns_init_priority(&self) -> bool {
        self.owns_addresses() && !(self.lld && self.default_precedes)
    }
    pub fn starting_dot(&self, assign: bool, base: u64, headers: u64) -> Option<u64> {
        bald_script_linker_made::starting_dot(
            assign,
            base,
            headers,
            self.default_precedes,
            (self.regions.is_empty(), self.lld),
        )
    }
    pub fn command_owns_address(&self, command: usize) -> bool {
        matches!(self.commands.get(command), Some(Command::Output(output)) if output.has_fixed_addr() || output.region.is_some() || output.lma_region.is_some() || output.at.is_some())
    }

    pub fn aliases(&self) -> &[(Name, Name)] {
        self.aliases.as_slice()
    }
    pub fn discards_orphans(&self) -> bool {
        self.discard_orphans
    }

    /// The first `MEMORY` region whose attribute filter accepts an output
    /// section that did not use `>region`. A region without `(attrs)` is only
    /// selected explicitly.
    pub fn implicit_region(
        &self,
        writable: bool,
        allocatable: bool,
        executable: bool,
        contents: bald_script_decls::Contents,
    ) -> Option<&[u8]> {
        bald_script_decls::implicit_region(&self.regions, (writable, allocatable, executable, contents))
    }
    /// The `MEMORY` region of an allocated note orphan placed after the command
    /// `anchor`: the one the last description up to there names, else the one
    /// its attributes select. A note ahead of every command joins a first note.
    pub fn note_orphan_region(&self, anchor: Option<i64>, flags: u64) -> Option<&[u8]> {
        let (writable, executable) =
            (flags & bald_elf_types::SHF_WRITE != 0, flags & bald_elf_types::SHF_EXECINSTR != 0);
        let outputs = || self.commands.iter().enumerate().filter(|&(at, _)| !self.dropped(at));
        let host = anchor.and_then(|anchor| match usize::try_from(anchor) {
            Ok(anchor) => outputs().take_while(|&(at, _)| at <= anchor).filter_map(|(_, c)| c.output()).last(),
            Err(_) => {
                outputs().find_map(|(_, c)| c.output()).filter(|o| !self.lld && o.name.as_bytes().starts_with(b".note"))
            }
        });
        let load = |host: &OutputSection| !self.lld && host.addr.is_none();
        host.and_then(|host| host.region.as_deref().or(host.lma_region.as_deref().filter(|_| load(host))))
            .map(|name| self.region_of(name))
            .or_else(|| self.implicit_region(writable, true, executable, bald_script_decls::Contents::Initialized))
    }

    #[inline]
    pub fn region_of<'a>(&'a self, name: &'a [u8]) -> &'a [u8] {
        self.aliases.region_of(name)
    }
    pub fn phdrs(&self) -> &[PhdrDecl] {
        &self.phdrs
    }

    pub fn spec_count(&self) -> usize {
        self.spec_flags.len()
    }

    /// Reorder a spec's sections (`--sort-section`).
    pub fn set_sort_kind(&mut self, rank: InputSpecId, kind: SortKind) {
        if let Some(flags) = self.spec_flags.get_mut(rank.index()) {
            flags.1 = kind;
        }
    }

    pub fn sort_kind(&self, rank: InputSpecId) -> SortKind {
        self.spec_flags.get(rank.index()).map(|f| f.1).unwrap_or_default()
    }

    pub fn file_sort(&self, rank: InputSpecId) -> FileSort {
        self.spec_flags.get(rank.index()).map(|f| f.2).unwrap_or_default()
    }

    /// The surviving output description of this name.
    pub fn output(&self, name: &[u8]) -> Option<&OutputSection> {
        self.commands[self.output_index(name)?].output()
    }
    fn outputs(&self) -> &rustc_hash::FxHashMap<Name, Vec<usize>> {
        self.outputs.get_or_init(|| {
            let mut index: rustc_hash::FxHashMap<Name, Vec<usize>> = Default::default();
            for (ci, command) in self.commands.iter().enumerate() {
                if let Some(output) = command.output() {
                    index.entry(output.name.clone()).or_default().push(ci);
                }
            }
            index
        })
    }
    /// Whether [`Self::names`] has `name`.
    pub fn describes(&self, name: &[u8]) -> bool {
        self.outputs().contains_key(name)
    }
    /// The command `output` finds: the first description of `name` not dropped.
    pub fn output_index(&self, name: &[u8]) -> Option<usize> {
        self.outputs().get(name)?.iter().copied().find(|&ci| !self.dropped(ci))
    }
    /// Conservative across same-name/dropped descriptions; command edits reset it.
    fn at_effects(&self) -> &bald_layout_script_loadaddr::effects::Index {
        self.at_effects.get_or_init(|| {
            bald_layout_script_loadaddr::effects::classify(
                self.commands
                    .iter()
                    .filter_map(Command::output)
                    .filter_map(|o| o.at.as_ref().map(|at| (o.name.as_bytes(), at))),
            )
        })
    }
    pub fn loadaddr_is_stable(&self, name: &[u8]) -> bool {
        self.at_effects().stable(name)
    }

    pub fn has_keep(&self) -> bool {
        self.spec_flags.iter().any(|f| f.0)
    }
}
