use bald_layout_merge_types::{OutputSection, OutputSectionId, SectionOrigin};
use bald_layout_placement::{LldSegments, Paging, SegmentRules};
use bald_layout_script_state::{PassInputs, PassResult, ScriptLayoutInputs};
use bald_layout_script_types::{LinkerMade, ScriptSecPlan};
use bald_script_expr::AssignId;
use bald_script_sections::{Command, Sections};
use rustc_hash::{FxHashMap, FxHashSet};

pub fn script_section(
    script: &Sections,
    name: &[u8],
    flags: u64,
    sh_type: u32,
    size: u64,
    align: u64,
) -> OutputSection {
    let mut section = bald_test_support_output_section::section(name, flags, sh_type, size, align, 0);
    section.script_command = script
        .commands()
        .iter()
        .position(|command| matches!(command, Command::Output(output) if output.name.as_bytes() == name))
        .map(SectionOrigin::command);
    section
}

pub struct WalkOptions<'a> {
    pub dots: Option<&'a FxHashMap<AssignId, u64>>,
    pub provided_symbols: Option<&'a FxHashSet<AssignId>>,
    pub plans: &'a [ScriptSecPlan],
    pub base: u64,
    pub assign_addresses: bool,
    pub segments: SegmentRules,
    pub headerless: bool,
    pub headers_size: u64,
    pub relocatable: bool,
    pub lld: bool,
    pub always_made: &'static [(&'static [u8], u64)],
    pub linker_made: &'a [LinkerMade],
}

impl Default for WalkOptions<'_> {
    fn default() -> Self {
        Self {
            dots: None,
            provided_symbols: None,
            plans: &[],
            base: 0,
            assign_addresses: true,
            segments: SegmentRules::gnu(false),
            headerless: true,
            headers_size: 64,
            relocatable: false,
            lld: false,
            always_made: &[],
            linker_made: &[],
        }
    }
}

impl WalkOptions<'_> {
    #[allow(dead_code)] // Each integration test builds its own copy of this module.
    pub fn demand_paged_lld() -> Self {
        Self {
            segments: SegmentRules {
                separate_code: false,
                lld: LldSegments::when(true, true, None),
                paging: Paging::Demand,
            },
            lld: true,
            ..Self::default()
        }
    }
}

pub fn walk(
    outputs: &mut [OutputSection],
    script: &Sections,
    order: &[OutputSectionId],
    anchors: &[i64],
    options: WalkOptions<'_>,
) -> PassResult {
    try_walk(outputs, script, order, anchors, options).unwrap()
}

pub fn try_walk(
    outputs: &mut [OutputSection],
    script: &Sections,
    order: &[OutputSectionId],
    anchors: &[i64],
    options: WalkOptions<'_>,
) -> anyhow::Result<PassResult> {
    let by_command = bald_layout_script_empty::headers::by_command(outputs);
    bald_layout_script_walk::one_pass(
        outputs,
        &mut [],
        &PassInputs {
            plan_indices: Default::default(),
            reserved_loads: 0,
            empty_retention: Default::default(),
            layout: ScriptLayoutInputs {
                by_command: &by_command,
                early_defined: None,
                sections: script,
                order,
                script_dots: &[],
                object_symbols: &Default::default(),
                provided_symbols: options.provided_symbols.unwrap_or(&Default::default()),
                base: options.base,
                page: 4096,
                segments: options.segments,
                headerless: options.headerless,
                load_headers: false,
                always_made: options.always_made,
            },
            plans: options.plans,
            anchors,
            dots: options.dots.unwrap_or(&Default::default()),
            previous_sections: &Default::default(),
            previous_relro_len: None,
            previous_symbols: None,
            headers_size: options.headers_size,
            assign_addresses: options.assign_addresses,
            relocatable: options.relocatable,
            lld: options.lld,
            injected_tails: &[],
            linker_made: options.linker_made,
            check_sections: true,
        },
        bald_elf_types::Arch::X86_64,
    )
    .map(|(pass, _)| pass)
}
