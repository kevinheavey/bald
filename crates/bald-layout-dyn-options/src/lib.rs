#[derive(Clone, Copy)]
pub struct DynamicOutputOptions<'a> {
    pub policy: &'a bald_layout_options::DynamicOptions<'a>,
    pub force_dynamic: bool,
    pub arch: bald_elf_types::Arch,
    pub shared: bool,
    pub pie: bool,
    pub interp: &'a str,
    pub pie_loader: bool,
    /// A GNU-mode PIE laid out by `-n` or `-N` (see
    /// `bald_layout_dyn_sections::configure_dynamic_sections`).
    pub gnu_unpaged_pie: bool,
    pub arm_long_plt: bool,
    pub arm_thumb: bool,
    pub ppc64_power10_stubs: bool,
    pub symbolic: bool,
    pub ibt_plt: bool,
    pub pac_plt: bool,
    /// `-Ttext`, `--section-start`: any distance may separate the sections.
    pub sections_placed: bool,
    pub retpoline_plt: bool,
    /// DT_AARCH64_MEMTAG_MODE, HEAP and STACK values.
    pub memtag: Option<[bool; 3]>,
}

#[derive(Clone, Copy)]
pub struct DynamicOptions<'a> {
    pub scan: bald_layout_dyn_scan::ScanOptions<'a>,
    pub selection: bald_layout_dyn_select::SelectionOptions<'a>,
    pub info: bald_layout_dyn_info::DynInfoOptions<'a>,
    pub output: DynamicOutputOptions<'a>,
}

impl DynamicOptions<'_> {
    /// A second layout replaces the first pass's --as-needed decisions.
    pub fn record_required_providers(&self, used: impl Iterator<Item = bald_input_types::DsoId>) {
        if let Some(providers) = self.output.policy.required_providers {
            let used: Vec<_> = used.collect();
            providers.with(|ids| {
                ids.clear();
                ids.extend(used);
            });
        }
    }
}
