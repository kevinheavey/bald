use bald_script_expr::eval::SymbolSection;
use rustc_hash::FxHashMap;

use bald_elf_abi::Phdr;
use bald_input_types::{GlobalId, InputSectionId, SectionRelocationId};
use bald_layout_merge_types::OutputSectionId;
use bald_layout_placement::Segment;
use bald_layout_script_types::{MemoryRegionUsage, ScriptWrite, SectionNames};
use bald_layout_types::{DynInfo, MetadataLayout, OutputRelocationPlan, SectionLayout, SyntheticLayout};

pub struct Prepared<'link> {
    pub layout: PreparedLayout<'link>,
    pub symbols: PreparedSymbols,
    pub emit_reloc_secs: Vec<OutputRelocationPlan>,
}

pub struct PreparedLayout<'link> {
    pub sections: SectionLayout<'link>,
    pub metadata: MetadataLayout,
    pub synthetic: SyntheticLayout,
    pub abs64_sites: std::sync::Arc<Vec<Vec<SectionRelocationId>>>,
    pub auth_data_sites: Option<Box<bald_layout_types::AuthDataSites>>,
    pub global_flags: Vec<u8>,
    pub dyn_info: Option<DynInfo>,
    pub image: PreparedImage,
    pub script: PreparedScript,
}

impl PreparedLayout<'_> {
    /// Locate an input .eh_frame label; see `EhFrames::label`.
    pub fn eh_frame_label(&self, section: InputSectionId, offset: u64) -> Option<u64> {
        self.synthetic.eh.label((self.synthetic.eh_sec, &self.sections.outsecs), section, offset)
    }
}

pub struct PreparedImage {
    pub base: u64,
    pub page: u64,
    pub note_groups: Vec<(usize, usize, u64)>,
    pub one_segment: bool,
    /// The image has a PT_PHDR when a LOAD maps its headers.
    pub phdr: bool,
    pub phnum: u64,
    pub spare_program_headers: u64,
    pub segments: Vec<Segment>,
    pub file_data_end: u64,
    pub relro_addr: u64,
    pub relro_offset: u64,
    pub relro_size: u64,
    pub stack_exec: bool,
    pub filler: Option<u8>,
    pub incremental: bald_layout_control::Incremental,
}

#[derive(Default)]
pub struct PreparedScript {
    pub arm_exidx_spans: Vec<(OutputSectionId, u64, u64)>,
    pub branch_expressions: FxHashMap<GlobalId, u64>,
    pub type_choices: Option<Box<bald_script_type_choices::Choices>>,
    pub script_writes: Vec<ScriptWrite>,
    pub script_phdrs: Option<Vec<Phdr>>,
    pub script_regions: Vec<MemoryRegionUsage>,
    pub assertion_failure: Option<Vec<u8>>,
    pub overlap: Option<String>,
}

impl PreparedScript {
    /// Keep the expression for branches that distinguish a negative target
    /// from a high address. Other consumers still see an ELF32 word.
    pub fn narrow_branch_targets(
        &mut self,
        symbols: &mut FxHashMap<Vec<u8>, u64>,
        lookup: impl Fn(&[u8]) -> Option<GlobalId>,
    ) {
        for (name, value) in symbols {
            if *value > u64::from(u32::MAX) {
                if let Some(id) = lookup(name) {
                    self.branch_expressions.insert(id, *value);
                }
                *value &= u64::from(u32::MAX);
            }
        }
    }
}

pub struct PreparedSymbols {
    pub by_name: SectionNames,
    pub common_offsets: Vec<(GlobalId, u64)>,
    pub common_sec: Option<OutputSectionId>,
    pub tls_common_sec: Option<OutputSectionId>,
    pub block_bases: bald_layout_script_types::BlockBases,
    pub vaddr: u64,
    pub script_syms: FxHashMap<Vec<u8>, u64>,
    /// The section ld gives each script symbol; a name missing here (a
    /// layout without a script walk) is placed by its value.
    pub script_sym_sections: FxHashMap<Vec<u8>, SymbolSection>,
    pub rela_iplt_bounds: (u64, u64),
}
impl PreparedSymbols {
    /// Whether `name` is a `__start_`/`__stop_` marker for a section that no
    /// output section is named after (a script put it in another) and no
    /// script assignment defines: ld and lld leave a strong one undefined.
    pub fn unplaced_start_stop(&self, name: &[u8]) -> bool {
        let section = (name.strip_prefix(b"__start_")).or_else(|| name.strip_prefix(b"__stop_"));
        section.is_some_and(|section| !self.by_name.contains_key(section)) && !self.script_syms.contains_key(name)
    }
}
