// The parallel layout cache uses the address of the canonical spelling.
// Keep common outputs together so an unrelated change to string placement
// cannot make them evict one another. bald-layout-bin-core checks the spacing.
#[repr(C)]
struct OutputNames {
    text: [u8; 5],
    rodata: [u8; 7],
    data: [u8; 5],
    bss: [u8; 4],
    tdata: [u8; 6],
    tbss: [u8; 5],
    data_rel_ro: [u8; 12],
    gcc_except_table: [u8; 17],
}
static OUTPUT: OutputNames = OutputNames {
    text: *b".text",
    rodata: *b".rodata",
    data: *b".data",
    bss: *b".bss",
    tdata: *b".tdata",
    tbss: *b".tbss",
    data_rel_ro: *b".data.rel.ro",
    gcc_except_table: *b".gcc_except_table",
};

#[inline(always)]
fn section_prefix(name: &[u8], prefix: &[u8]) -> bool {
    name == prefix || name.starts_with(prefix) && name.get(prefix.len()) == Some(&b'.')
}
/// The output sections that collect others. Aeneas translates a choice of
/// one of these, but not of a borrowed name.
#[derive(Clone, Copy)]
enum Collected {
    Text,
    Rodata,
    Data,
    Bss,
    Tdata,
    Tbss,
    DataRelRo,
    GccExceptTable,
    Srodata,
    InitArray,
    FiniArray,
    PreinitArray,
    ArmExidx,
    ArmExtab,
    Ldata,
    Lrodata,
    Lbss,
    DebugInfo,
    DebugLine,
    GnuExtab,
}

impl Collected {
    #[inline(always)]
    fn name(self) -> &'static [u8] {
        COLLECTED[self as usize]
    }
}

/// The name of each `Collected`, in its order.
static COLLECTED: [&[u8]; 20] = [
    &OUTPUT.text,
    &OUTPUT.rodata,
    &OUTPUT.data,
    &OUTPUT.bss,
    &OUTPUT.tdata,
    &OUTPUT.tbss,
    &OUTPUT.data_rel_ro,
    &OUTPUT.gcc_except_table,
    b".srodata",
    b".init_array",
    b".fini_array",
    b".preinit_array",
    b".ARM.exidx",
    b".ARM.extab",
    b".ldata",
    b".lrodata",
    b".lbss",
    b".debug_info",
    b".debug_line",
    b".gnu_extab",
];

#[inline(always)]
pub fn output_name(name: &[u8]) -> &[u8] {
    match collector(name) {
        Some(output) => output.name(),
        None => name,
    }
}

#[inline(always)]
fn collector(name: &[u8]) -> Option<Collected> {
    if name == b"LARGE_COMMON" {
        return Some(Collected::Lbss);
    }
    // Dispatch on the first byte after '.'. Within a bucket order matters: `.data.rel.ro` must precede `.data` because both match `.data.rel.ro.*`.
    match name.get(1) {
        Some(b't') => {
            if section_prefix(name, &OUTPUT.text) {
                Some(Collected::Text)
            } else if section_prefix(name, &OUTPUT.tbss) || name == b".tcommon" {
                Some(Collected::Tbss)
            } else if section_prefix(name, &OUTPUT.tdata) {
                Some(Collected::Tdata)
            } else {
                None
            }
        }
        Some(b'd') => {
            if section_prefix(name, &OUTPUT.data_rel_ro) {
                Some(Collected::DataRelRo)
            } else if section_prefix(name, &OUTPUT.data) {
                Some(Collected::Data)
            } else {
                None
            }
        }
        Some(b'r') if section_prefix(name, &OUTPUT.rodata) => Some(Collected::Rodata),
        Some(b's') if section_prefix(name, b".srodata") => Some(Collected::Srodata),
        Some(b'b') if section_prefix(name, &OUTPUT.bss) => Some(Collected::Bss),
        Some(b'i') if section_prefix(name, b".init_array") => Some(Collected::InitArray),
        Some(b'f') if section_prefix(name, b".fini_array") => Some(Collected::FiniArray),
        Some(b'g') if section_prefix(name, &OUTPUT.gcc_except_table) => Some(Collected::GccExceptTable),
        Some(b'g') => linkonce(name),
        Some(b'p') if name == b".preinit_array" => Some(Collected::PreinitArray),
        // 32-bit ARM's unwind tables, one index and one table per function, even with no dot after the prefix: clang names a function's in
        // `section("farcode")` `.ARM.exidxfarcode`, and the unwinder only searches the one table (GNU ld's `*(.ARM.exidx*)`, lld's type).
        Some(b'A') => {
            if name.starts_with(b".ARM.exidx") {
                Some(Collected::ArmExidx)
            } else if name.starts_with(b".ARM.extab") {
                Some(Collected::ArmExtab)
            } else {
                None
            }
        }
        Some(b'l') => {
            if section_prefix(name, b".ldata") {
                Some(Collected::Ldata)
            } else if section_prefix(name, b".lrodata") {
                Some(Collected::Lrodata)
            } else if section_prefix(name, b".lbss") {
                Some(Collected::Lbss)
            } else {
                None
            }
        }
        _ => None,
    }
}

/// `.gnu.linkonce.t.foo` is a vague-linkage definition from before section groups, and the letter after the prefix says what kind it is. ld's
/// default script collects each into the ordinary section for its kind, and a `.gnu.linkonce.t.*` left standing on its own would be a separate
/// one-function output section per definition.
fn linkonce(name: &[u8]) -> Option<Collected> {
    if section_prefix(name, b".gnu.linkonce.d.rel.ro") {
        return Some(Collected::DataRelRo);
    }
    let rest = name.strip_prefix(b".gnu.linkonce.")?;
    let kind = match rest.iter().position(|&byte| byte == b'.') {
        Some(end) => end,
        None => rest.len(),
    };
    match &rest[..kind] {
        b"t" => Some(Collected::Text),
        b"td" => Some(Collected::Tdata),
        b"tb" => Some(Collected::Tbss),
        b"r" => Some(Collected::Rodata),
        b"d" | b"s" => Some(Collected::Data),
        b"b" | b"sb" => Some(Collected::Bss),
        b"l" => Some(Collected::Ldata),
        b"lr" => Some(Collected::Lrodata),
        b"lb" => Some(Collected::Lbss),
        b"wi" => Some(Collected::DebugInfo),
        b"armexidx" => Some(Collected::ArmExidx),
        b"armextab" => Some(Collected::ArmExtab),
        _ => None,
    }
}

fn small_target(machine: u16) -> bool {
    matches!(
        machine,
        bald_elf_types::EM_RISCV
            | bald_elf_types::EM_PPC
            | bald_elf_types::EM_PPC64
            | bald_elf_types::EM_LOONGARCH
            | bald_elf_types::EM_SH
    )
}
#[inline]
pub fn small_name(name: &[u8], machine: u16, shared: bool, lld: bool) -> Option<&[u8]> {
    if !lld && !small_target(machine) {
        return None;
    }
    if section_prefix(name, b".sdata") {
        return Some(b".sdata");
    }
    if section_prefix(name, b".sbss") || name == b".scommon" {
        return Some(b".sbss");
    }
    if lld {
        return None;
    }
    if machine == bald_elf_types::EM_RISCV && section_prefix(name, b".srodata") {
        return Some(b".sdata");
    }
    if section_prefix(name, b".sdata2") {
        return Some(if shared { b".sdata" } else { b".sdata2" });
    }
    if section_prefix(name, b".sbss2") {
        return Some(if shared { b".sbss" } else { b".sbss2" });
    }
    let rest = name.strip_prefix(b".gnu.linkonce.")?;
    let kind = match rest.iter().position(|&byte| byte == b'.') {
        Some(end) => &rest[..end],
        None => rest,
    };
    match kind {
        b"s" => Some(b".sdata"),
        b"sb" => Some(b".sbss"),
        b"s2" => Some(if shared { b".sdata" } else { b".sdata2" }),
        b"sb2" => Some(if shared { b".sbss" } else { b".sbss2" }),
        _ => None,
    }
}
#[inline(always)]
pub fn discarded(name: &[u8], machine: u16) -> bool {
    name == b".gnu_debuglink" || machine == bald_elf_types::EM_PPC && name == b".fixup"
}
/// A section's rank in quarters, which leave room for the small data and
/// PLT sections that a target puts between two ranks.
#[inline(always)]
pub fn small_rank(name: &[u8], machine: u16, lld: bool, rank: u32) -> u32 {
    let own = match machine {
        bald_elf_types::EM_RISCV if lld => lld_small_data(name),
        _ if lld => None,
        bald_elf_types::EM_386 | bald_elf_types::EM_X86_64 => plt_parts(name),
        bald_elf_types::EM_PPC64 => ppc64_small_data(name),
        _ if small_target(machine) => small_data(name),
        _ => None,
    };
    match own {
        Some(own) => own,
        None if !lld && rank == 34 && foreign_table(name, machine) => 37 * 4,
        None => rank * 4,
    }
}

fn plt_parts(name: &[u8]) -> Option<u32> {
    match name {
        b".plt.got" => Some(21 * 4 + 1),
        b".plt.sec" => Some(21 * 4 + 2),
        _ => None,
    }
}

fn lld_small_data(name: &[u8]) -> Option<u32> {
    match name {
        b".sdata" => Some(39 * 4),
        b".sbss" => Some(39 * 4 + 1),
        _ => None,
    }
}

fn small_data(name: &[u8]) -> Option<u32> {
    match name {
        b".sdata" => Some(37 * 4 + 1),
        b".sbss" => Some(39 * 4),
        _ => None,
    }
}

fn ppc64_small_data(name: &[u8]) -> Option<u32> {
    match name {
        b".sdata" => Some(35 * 4 + 1),
        b".tocbss" => Some(35 * 4 + 2),
        b".sbss" => Some(35 * 4 + 3),
        _ => None,
    }
}

/// A table that only another PowerPC target keeps beside its GOT.
fn foreign_table(name: &[u8], machine: u16) -> bool {
    match name {
        b".toc" => machine != bald_elf_types::EM_PPC64,
        b".got2" => machine != bald_elf_types::EM_PPC,
        _ => false,
    }
}

/// Output kind and driver occupy one byte in core options.
#[repr(u8)]
#[derive(Clone, Copy)]
pub enum LinkMode {
    Gnu,
    GnuRelocatable,
    GnuRelocatableAllocated,
    GnuShared,
    /// GNU script reads whose input offsets require BFD's merge placement.
    GnuScriptMerge,
    GnuSharedScriptMerge,
    Lld,
    LldRelocatable,
    /// gold's `-r` keeps COMDAT group members apart, as GNU ld does.
    GoldRelocatable,
    LldRelocatableAllocated,
    LldShared,
    LldNoMerge,
    LldSharedNoMerge,
}
impl LinkMode {
    pub fn with_merge_sections(self, enabled: bool) -> Self {
        if !enabled && matches!(self, Self::Lld) {
            Self::LldNoMerge
        } else if !enabled && matches!(self, Self::LldShared) {
            Self::LldSharedNoMerge
        } else {
            self
        }
    }
    /// Defer GNU's observed merges to the source-ordered script merger.
    pub fn with_script_merge(self, enabled: bool) -> Self {
        if enabled && matches!(self, Self::Gnu) {
            Self::GnuScriptMerge
        } else if enabled && matches!(self, Self::GnuShared) {
            Self::GnuSharedScriptMerge
        } else {
            self
        }
    }
    pub fn script_merge(self) -> bool {
        matches!(self, Self::GnuScriptMerge | Self::GnuSharedScriptMerge)
    }
    pub fn merge_sections(self) -> bool {
        !matches!(self, Self::LldNoMerge | Self::LldSharedNoMerge | Self::GnuScriptMerge | Self::GnuSharedScriptMerge)
    }
    pub fn with_group_allocation(self, force: bool) -> Self {
        if force && matches!(self, Self::GnuRelocatable) {
            Self::GnuRelocatableAllocated
        } else if force && matches!(self, Self::LldRelocatable | Self::GoldRelocatable) {
            Self::LldRelocatableAllocated
        } else {
            self
        }
    }
    pub fn preserves_groups(self) -> bool {
        matches!(self, Self::GnuRelocatable | Self::LldRelocatable | Self::GoldRelocatable)
    }
    pub fn with_gold(self, gold: bool) -> Self {
        if gold && matches!(self, Self::LldRelocatable) { Self::GoldRelocatable } else { self }
    }
    /// gold's `-r` script outputs take no COMDAT member into a same-named section.
    pub fn gold_groups(self) -> bool {
        matches!(self, Self::GoldRelocatable)
    }

    pub fn new(relocatable: bool, lld: bool) -> Self {
        match (relocatable, lld) {
            (false, false) => Self::Gnu,
            (true, false) => Self::GnuRelocatable,
            (false, true) => Self::Lld,
            (true, true) => Self::LldRelocatable,
        }
    }
    pub fn with_shared(self, shared: bool) -> Self {
        match self {
            Self::Gnu | Self::GnuShared if shared => Self::GnuShared,
            Self::GnuScriptMerge | Self::GnuSharedScriptMerge if shared => Self::GnuSharedScriptMerge,
            Self::GnuScriptMerge | Self::GnuSharedScriptMerge => Self::GnuScriptMerge,
            Self::Lld | Self::LldShared if shared => Self::LldShared,
            Self::Gnu | Self::GnuShared => Self::Gnu,
            Self::Lld | Self::LldShared => Self::Lld,
            Self::LldNoMerge | Self::LldSharedNoMerge if shared => Self::LldSharedNoMerge,
            Self::LldNoMerge | Self::LldSharedNoMerge => Self::LldNoMerge,
            Self::GnuRelocatable
            | Self::GnuRelocatableAllocated
            | Self::LldRelocatable
            | Self::GoldRelocatable
            | Self::LldRelocatableAllocated => self,
        }
    }
    pub fn shared(self) -> bool {
        matches!(self, Self::GnuShared | Self::GnuSharedScriptMerge | Self::LldShared | Self::LldSharedNoMerge)
    }
    pub fn relocatable(self) -> bool {
        matches!(
            self,
            Self::GnuRelocatable
                | Self::GnuRelocatableAllocated
                | Self::LldRelocatable
                | Self::GoldRelocatable
                | Self::LldRelocatableAllocated
        )
    }
    pub fn lld(self) -> bool {
        matches!(
            self,
            Self::Lld
                | Self::LldRelocatable
                | Self::GoldRelocatable
                | Self::LldRelocatableAllocated
                | Self::LldShared
                | Self::LldNoMerge
                | Self::LldSharedNoMerge
        )
    }
}

/// GNU default-script input patterns used for orphan diagnostics.
pub fn named_by_default_script(name: &[u8]) -> bool {
    matches!(
        name,
        b".comment"
            | b".data1"
            | b".rodata1"
            | b".debug"
            | b".dynamic"
            | b".dynbss"
            | b".dynlbss"
            | b".dynstr"
            | b".dynsym"
            | b".eh_frame_hdr"
            | b".fini"
            | b".gnu.attributes"
            | b".gnu_debuglink"
            | b".gnu_extab"
            | b".gnu.hash"
            | b".gnu.version"
            | b".gnu.version_d"
            | b".gnu.version_r"
            | b".got"
            | b".got.plt"
            | b".igot"
            | b".igot.plt"
            | b".hash"
            | b".init"
            | b".interp"
            | b".jcr"
            | b".line"
            | b".note.gnu.build-id"
            | b".plt"
            | b".iplt"
            | b".plt.got"
            | b".plt.sec"
            | b".preinit_array"
            | b".relr.auth.dyn"
            | b".relr.dyn"
            | b".shstrtab"
            | b".stab"
            | b".stabstr"
            | b".strtab"
            | b".symtab"
            | b".tcommon"
    ) || section_prefix(name, b".bss")
        || section_prefix(name, b".ctors")
        || section_prefix(name, b".data")
        || section_prefix(name, b".dtors")
        || section_prefix(name, b".eh_frame")
        || section_prefix(name, b".eh_frame_entry")
        || section_prefix(name, b".fini_array")
        || section_prefix(name, b".gcc_except_table")
        || section_prefix(name, b".init_array")
        || section_prefix(name, b".lbss")
        || section_prefix(name, b".ldata")
        || section_prefix(name, b".lrodata")
        || section_prefix(name, b".rodata")
        || section_prefix(name, b".sframe")
        || section_prefix(name, b".tbss")
        || section_prefix(name, b".tdata")
        || section_prefix(name, b".text")
        || matches!(
            name,
            b".debug_aranges"
                | b".debug_pubnames"
                | b".debug_info"
                | b".debug_abbrev"
                | b".debug_line"
                | b".debug_line_end"
                | b".debug_srcinfo"
                | b".debug_sfnames"
                | b".debug_frame"
                | b".debug_str"
                | b".debug_loc"
                | b".debug_macinfo"
                | b".debug_weaknames"
                | b".debug_funcnames"
                | b".debug_typenames"
                | b".debug_varnames"
                | b".debug_pubtypes"
                | b".debug_ranges"
                | b".debug_addr"
                | b".debug_line_str"
                | b".debug_loclists"
                | b".debug_macro"
                | b".debug_names"
                | b".debug_rnglists"
                | b".debug_str_offsets"
                | b".debug_sup"
        )
        || name.starts_with(b".debug_line.")
        || name.starts_with(b".gnu_extab")
        || name.starts_with(b".gnu.linkonce.")
        || name.starts_with(b".gnu.lto_")
        || name.starts_with(b".gnu.warning")
        || name.starts_with(b".gnu.build.attributes")
        || name.starts_with(b".exception_ranges")
        || matches!(name, b".rela.dyn" | b".rela.plt" | b".rela.iplt")
}

/// GNU's partial-link script uses exact section names for ordinary data/code.
pub fn named_by_relocatable_script(name: &[u8], machine: u16) -> bool {
    // Unlike final-link scripts, partial-link scripts leave constructor lists
    // orphaned. Under --unique each input list must retain its own identity.
    if name.starts_with(b".gnu.linkonce.")
        || [b".ctors".as_slice(), b".dtors", b".preinit_array", b".init_array", b".fini_array"]
            .iter()
            .any(|prefix| section_prefix(name, prefix))
    {
        return false;
    }
    // ARM's partial script names the unsuffixed tables alongside .text. Keeping
    // multiple indexes for that one merged text section loses unwind coverage
    // when the next linker selects one index per linked executable section.
    if machine == bald_elf_types::EM_ARM && matches!(name, b".ARM.exidx" | b".ARM.extab") {
        return true;
    }
    const EXACT: &[&[u8]] = &[
        b".text",
        b".stub",
        b".gnu.warning",
        b".rodata",
        b".data",
        b".data.rel.ro",
        b".bss",
        b".tdata",
        b".tbss",
        b".eh_frame",
        b".eh_frame_entry",
        b".gcc_except_table",
        b".sframe",
        b".lbss",
        b".ldata",
        b".lrodata",
    ];
    if EXACT.contains(&name) {
        return true;
    }
    for prefix in [
        b".text.".as_slice(),
        b".rodata.",
        b".data.",
        b".bss.",
        b".tdata.",
        b".tbss.",
        b".eh_frame.",
        b".gcc_except_table.",
        b".sframe.",
        b".lbss.",
        b".ldata.",
        b".lrodata.",
    ] {
        if name.starts_with(prefix) {
            return false;
        }
    }
    named_by_default_script(name)
}

/// Additional GNU default-script wildcards that do not use dot-prefix naming.
pub fn gnu_extra_output_name(name: &[u8]) -> &[u8] {
    match gnu_extra_collector(name) {
        Some(output) => output.name(),
        None => name,
    }
}

fn gnu_extra_collector(name: &[u8]) -> Option<Collected> {
    if name == b".stub" {
        Some(Collected::Text)
    } else if name.starts_with(b".debug_line.") || name == b".debug_line_end" {
        Some(Collected::DebugLine)
    } else if name.starts_with(b".gnu_extab") {
        Some(Collected::GnuExtab)
    } else {
        None
    }
}

/// LLD legacy constructor list boundaries, using the input basename.
pub fn lld_crt_rank(path: &str) -> u8 {
    let path = path.strip_suffix(')').and_then(|p| p.rsplit_once('(').map(|(_, member)| member)).unwrap_or(path);
    let name = path.rsplit(['/', '\\']).next().unwrap_or(path);
    let Some(base) = name.strip_suffix(".o") else {
        return 1;
    };
    for (stem, rank) in [("crtbegin", 0), ("crtend", 2)] {
        if base.strip_prefix(stem).is_some_and(|tail| tail.len() <= 1)
            || base.strip_prefix("clang_rt.").is_some_and(|base| base.starts_with(stem))
        {
            return rank;
        }
    }
    1
}

/// Extra names owned by the GNU emulation's default script.
pub fn emulation_named(name: &[u8], machine: u16) -> bool {
    use bald_elf_types::{EM_AARCH64, EM_ARM, EM_PPC, EM_PPC64, EM_RISCV, EM_SH};
    let owned = |exact: &[&[u8]], prefixes: &[&[u8]]| {
        exact.contains(&name) || prefixes.iter().any(|prefix| name.starts_with(prefix))
    };
    name == b".stub"
        || match machine {
            EM_AARCH64 => name == b".note.gnu.arm.ident",
            EM_ARM => owned(
                &[b".glue_7", b".glue_7t", b".vfp11_veneer", b".v4_bx", b".note.gnu.arm.ident"],
                &[b".ARM.exidx", b".ARM.extab", b".gnu.linkonce.armexidx.", b".gnu.linkonce.armextab."],
            ),
            EM_RISCV => name.starts_with(b".srodata") || named_small_data(name),
            EM_PPC => owned(&[b".got1", b".got2", b".branch_lt", b".glink"], &[]) || named_small_data(name),
            EM_PPC64 => {
                owned(&[b".toc", b".toc1", b".tocbss", b".opd", b".branch_lt", b".glink", b".sfpr"], &[])
                    || named_small_data(name)
            }
            EM_SH => named_small_data(name),
            _ => false,
        }
}

/// Small data in the default scripts of the machines that have it.
fn named_small_data(name: &[u8]) -> bool {
    matches!(name, b".scommon" | b".dynsbss")
        || [b".sdata".as_slice(), b".sdata2", b".sbss", b".sbss2"].iter().any(|prefix| section_prefix(name, prefix))
        || [b".gnu.linkonce.s.".as_slice(), b".gnu.linkonce.s2.", b".gnu.linkonce.sb.", b".gnu.linkonce.sb2."]
            .iter()
            .any(|prefix| name.starts_with(prefix))
}

#[inline]
pub fn text_group(name: &[u8]) -> u8 {
    let [_, b't', _, _, _, _, group, _, .., last] = *name else {
        return 5;
    };
    if !matches!(group, b'u' | b'e' | b's' | b'h') && last != b'y' {
        return 5;
    }
    special_text_group(name, group, last)
}
#[cold]
fn special_text_group(name: &[u8], group: u8, last: u8) -> u8 {
    if last == b'y' && name.ends_with(b"_unlikely") && name.starts_with(b".text.") {
        return 0;
    }
    match group {
        b'u' if name == b".text.unlikely" || name.starts_with(b".text.unlikely.") => 0,
        b'e' if name == b".text.exit" || name.starts_with(b".text.exit.") => 1,
        b's' if name == b".text.startup" || name.starts_with(b".text.startup.") => 2,
        b's' if name.starts_with(b".text.sorted.") => 4,
        b'h' if name == b".text.hot" || name.starts_with(b".text.hot.") => 3,
        _ => 5,
    }
}
