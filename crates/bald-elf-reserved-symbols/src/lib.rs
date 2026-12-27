pub mod dynamic;
pub mod headers;
use bald_elf_types::Arch;
use bald_resolve_types::{STANDARD_LINKER_SYMBOLS, is_other_iplt_bound};
use bald_script_claim::Claim;

#[derive(Clone, Copy)]
pub struct Policy {
    pub arch: Option<Arch>,
    pub lld: bool,
    pub standard: bool,
    pub tls: bool,
}

impl Policy {
    pub fn defines_image(self, name: &[u8], dynamic: bool, shared: bool, pic: bool) -> bool {
        if !self.defines(name) || name == b"_DYNAMIC" && !dynamic || shared && name == b"__global_pointer$" {
            return false;
        }
        if (shared || pic)
            && one_of(name, &[b"__rela_iplt_start", b"__rela_iplt_end", b"__rel_iplt_start", b"__rel_iplt_end"])
        {
            return false;
        }
        !(shared && !self.lld && self.leaves_to_executable(name))
    }

    /// Names that GNU ld's script defines in an executable but not in a shared library.
    fn leaves_to_executable(self, name: &[u8]) -> bool {
        one_of(
            name,
            &[
                b"__tdata_start",
                b"__executable_start",
                b"__dso_handle",
                b"__preinit_array_start",
                b"__preinit_array_end",
                b"__init_array_start",
                b"__init_array_end",
                b"__fini_array_start",
                b"__fini_array_end",
            ],
        ) || matches!(self.arch, Some(arch) if arch.is_riscv())
            && one_of(name, &[b"__DATA_BEGIN__", b"__SDATA_BEGIN__", b"__BSS_END__"])
            || matches!(self.arch, Some(Arch::Ppc32))
                && one_of(name, &[b"__sbss_start", b"___sbss_start", b"__sbss_end", b"___sbss_end"])
    }

    pub fn defines(self, name: &[u8]) -> bool {
        if !may_be_linker_defined(name) {
            return false;
        }
        if !self.lld && self.standard && is_gnu_bound(name) {
            return gnu_target(name, self.arch);
        }
        is_linker_defined(name)
            && !self.is_other_iplt_bound(name)
            && self.on_target(name)
            && self.on_linker(name)
            && (self.standard || !one_of(name, &STANDARD_LINKER_SYMBOLS))
    }

    /// Does the target name its IRELATIVE bounds in another way?
    fn is_other_iplt_bound(self, name: &[u8]) -> bool {
        let Some(arch) = self.arch else {
            return is_other_iplt_bound(name, true);
        };
        is_other_iplt_bound(name, arch.uses_rela()) && (self.lld || !arch.is_arm())
    }

    /// Some of the names exist on one architecture only.
    fn on_target(self, name: &[u8]) -> bool {
        if one_of(name, &[b"__exidx_start", b"__exidx_end"]) {
            return matches!(self.arch, Some(arch) if arch.is_arm());
        }
        if one_of(name, &[b"_SDA_BASE_", b"_SDA2_BASE_"]) {
            return matches!(self.arch, Some(Arch::Ppc32));
        }
        if name == b".TOC." {
            return matches!(self.arch, Some(arch) if arch.is_ppc64());
        }
        if name == b"__global_pointer$" {
            return matches!(self.arch, Some(arch) if arch.is_riscv());
        }
        true
    }

    /// Others are defined by only one of GNU ld and LLD, or by their default script.
    fn on_linker(self, name: &[u8]) -> bool {
        if name == b"__dso_handle" {
            return self.lld;
        }
        if name == b"_TLS_MODULE_BASE_" {
            return self.lld || self.tls;
        }
        if name == b"_SDA2_BASE_" {
            return !self.lld;
        }
        if name == b"__etext" {
            return self.standard && !self.lld;
        }
        // Only GNU's default script provides these; ld.lld always does.
        self.lld
            || self.standard
            || !one_of(
                name,
                &[
                    b"__exidx_start",
                    b"__exidx_end",
                    b"__executable_start",
                    b"__init_array_start",
                    b"__init_array_end",
                    b"__fini_array_start",
                    b"__fini_array_end",
                    b"__preinit_array_start",
                    b"__preinit_array_end",
                ],
            )
    }
}

/// LLD's synthetic unwind index can be claimed even without any input entries.
pub fn exidx_removed(script: &bald_script_sections::Sections) -> bool {
    use bald_script_sections::Place;
    match script.place(script.linker_file(), b".ARM.exidx", bald_elf_types::SHF_ALLOC) {
        Some(Place::Discard) => true,
        Some(Place::Into { name, .. }) => name != b".ARM.exidx",
        None => false,
    }
}

/// Rejects most names, C++ ones among them, before they are compared with each name below.
fn may_be_linker_defined(name: &[u8]) -> bool {
    if name.len() < 3 || name.len() > 21 {
        return false;
    }
    if name[0] == b'_' { name[1] != b'Z' } else { name[0] == b'e' || name[0] == b'.' }
}

/// The names that `gnu_bound` places.
fn is_gnu_bound(name: &[u8]) -> bool {
    one_of(
        name,
        &[
            b"__tdata_start",
            b"__data_start",
            b"__DATA_BEGIN__",
            b"__SDATA_BEGIN__",
            b"__bss_start__",
            b"__bss_end__",
            b"_bss_end__",
            b"__end__",
            b"__BSS_END__",
            b"__sbss_start",
            b"___sbss_start",
            b"__sbss_end",
            b"___sbss_end",
        ],
    )
}

fn one_of(name: &[u8], names: &[&[u8]]) -> bool {
    for candidate in names {
        if name == *candidate {
            return true;
        }
    }
    false
}

fn gnu_target(name: &[u8], arch: Option<Arch>) -> bool {
    if name == b"__tdata_start" {
        return true;
    }
    let Some(arch) = arch else { return false };
    if name == b"__data_start" {
        return arch.is_arm() || arch.is_aarch64() || arch.is_sh4();
    }
    (arch.is_arm() || arch.is_aarch64()) && one_of(name, &[b"__bss_start__", b"__bss_end__", b"_bss_end__", b"__end__"])
        || arch.is_riscv() && one_of(name, &[b"__DATA_BEGIN__", b"__SDATA_BEGIN__", b"__BSS_END__"])
        || matches!(arch, Arch::Ppc32)
            && one_of(name, &[b"__sbss_start", b"___sbss_start", b"__sbss_end", b"___sbss_end"])
}

/// Whether some link defines this name itself. That depends on its machine,
/// mode and sections, so an undefined weak reference is not surely zero.
pub fn may_define(name: &[u8]) -> bool {
    is_linker_defined(name)
        || is_gnu_bound(name)
        || name == b"__GNU_EH_FRAME_HDR"
        || name.starts_with(b"__start_")
        || name.starts_with(b"__stop_")
        || name.starts_with(b".startof.")
        || name.starts_with(b".sizeof.")
}

/// The default script location of a provided section marker.
pub fn gnu_bound(name: &[u8]) -> Option<(&'static [u8], bool)> {
    if name == b"__tdata_start" {
        return Some((b".tdata", false));
    }
    if one_of(name, &[b"__data_start", b"__DATA_BEGIN__"]) {
        return Some((b".data", false));
    }
    if name == b"__SDATA_BEGIN__" {
        return Some((b".sdata", false));
    }
    if name == b"__bss_start__" {
        return Some((b".bss", false));
    }
    if one_of(name, &[b"__bss_end__", b"_bss_end__", b"__end__", b"__BSS_END__"]) {
        return Some((b".bss", true));
    }
    if one_of(name, &[b"__sbss_start", b"___sbss_start"]) {
        return Some((b".sbss", false));
    }
    if one_of(name, &[b"__sbss_end", b"___sbss_end"]) {
        return Some((b".sbss", true));
    }
    None
}

pub fn is_linker_defined(name: &[u8]) -> bool {
    may_be_linker_defined(name)
        && one_of(
            name,
            &[
                b"__ehdr_start",
                b"__dso_handle",
                b"__executable_start",
                b"__bss_start",
                b"_edata",
                b"edata",
                b"etext",
                b"_etext",
                b"__etext",
                b"_end",
                b"end",
                b"_GLOBAL_OFFSET_TABLE_",
                // The anchor a local-dynamic sequence names instead of a
                // variable: its address is the module's TLS block, and each
                // variable is reached from it by a DTPOFF addend. GCC's gnu2
                // dialect emits TLSDESC against it, and without a definition
                // every such link failed on an undefined symbol.
                b"_TLS_MODULE_BASE_",
                b"__global_pointer$",
                // ppc32's small-data base, which glibc's crt1.o names (r13).
                b"_SDA_BASE_",
                b"_SDA2_BASE_",
                // ppc64's TOC pointer: `.got` + 0x8000, what r2 holds.
                b".TOC.",
                b"_DYNAMIC",
                b"__rela_iplt_start",
                b"__rela_iplt_end",
                // The REL spellings: glibc's static startup walks
                // `__rel_iplt_start..end` on i386, where the records are REL.
                b"__rel_iplt_start",
                b"__rel_iplt_end",
                b"__init_array_start",
                b"__init_array_end",
                b"__fini_array_start",
                b"__fini_array_end",
                b"__preinit_array_start",
                b"__preinit_array_end",
                // 32-bit ARM's unwind index table, which a static libgcc
                // searches between these.
                b"__exidx_start",
                b"__exidx_end",
            ],
        )
}

/// GNU's header marker exists only when an input EH frame can make a header.
/// The GNU backend supplies it even when no input references the name.
#[cold]
pub fn eh_frame_hdr(
    mid: &bald_resolve_shards::ResolveMid<'_>,
    files: &[bald_input_types::FileRef<'_>],
    script: Option<&bald_script_sections::Sections>,
    symbols: &mut Vec<(&[u8], bool, bool)>,
    allow_multiple: bool,
) -> anyhow::Result<()> {
    use bald_resolve_types::Definition;
    use bald_script_sections::Place;
    const NAME: &[u8] = b"__GNU_EH_FRAME_HDR";
    let definition = mid.lookup_def(NAME).unwrap_or(&Definition::WeakUndef);
    if symbols.iter().any(|(name, _, _)| *name == NAME)
        || script.and_then(|s| s.claim_linker_made(b".eh_frame_hdr")) == Some(Place::Discard)
        || !files.iter().any(|file| {
            file.sections.iter().enumerate().any(|(index, section)| {
                section.sh_size != 0
                    && file.section_name(section) == b".eh_frame"
                    && file
                        .section_bytes(index)
                        .is_ok_and(|bytes| bytes.len() > 8 || bytes.get(..4).is_some_and(|length| length != [0; 4]))
                    && script.and_then(|s| s.place(file.origin.source(file.name), b".eh_frame", section.sh_flags))
                        != Some(Place::Discard)
            })
        })
    {
        return Ok(());
    }
    if let Definition::Section(origin) = definition {
        let file = files[origin.file.index()];
        if file.symbols[origin.sym.index()].binding() != bald_elf_types::STB_WEAK {
            if !allow_multiple {
                return Err(bald_error::resolution(format!(
                    "multiple definition of __GNU_EH_FRAME_HDR in {}",
                    file.name
                )));
            }
            return Ok(());
        }
    } else if !matches!(definition, Definition::WeakUndef | Definition::DeferredUndef) {
        return Ok(());
    }
    symbols.push((NAME, false, true));
    Ok(())
}

/// Refuse an object's own definition of a table's base symbol. LLD does so for
/// the GOT's in every link; GNU ld makes the GOT and `.dynamic` before it reads
/// a PIE's or library's first input, whose strong definition is then a second.
pub fn check_table_bases(
    mid: &bald_resolve_shards::ResolveMid<'_>,
    files: &[bald_input_types::FileRef<'_>],
    lld: bool,
    gnu_dynamic: bool,
) -> anyhow::Result<()> {
    let ppc64 = files.first().is_some_and(|file| file.e_machine == bald_elf_types::EM_PPC64);
    let names: &[&[u8]] = match (lld, ppc64) {
        (true, true) => &[b".TOC."],
        (true, false) => &[b"_GLOBAL_OFFSET_TABLE_"],
        (false, _) if !gnu_dynamic => &[],
        (false, true) => &[b"_DYNAMIC"],
        (false, false) => &[b"_GLOBAL_OFFSET_TABLE_", b"_DYNAMIC"],
    };
    for &name in names {
        let Some(bald_resolve_types::Definition::Section(origin)) = mid.lookup_def(name) else { continue };
        let file = files[origin.file.index()];
        let name = String::from_utf8_lossy(name);
        if lld {
            return Err(bald_error::resolution(format!(
                "{} cannot redefine linker defined symbol '{name}'",
                file.name
            )));
        }
        if file.symbols[origin.sym.index()].binding() != bald_elf_types::STB_WEAK {
            return Err(bald_error::resolution(format!("multiple definition of `{name}' in {}", file.name)));
        }
    }
    Ok(())
}

/// GNU synthetic definitions that stay local in the static symbol table.
pub fn local_symbol(name: &[u8]) -> bool {
    matches!(
        name,
        b"__ehdr_start"
            | b"__GNU_EH_FRAME_HDR"
            | b"__exidx_start"
            | b"__exidx_end"
            | b"__rel_iplt_start"
            | b"__rel_iplt_end"
            | b"__rela_iplt_start"
            | b"__rela_iplt_end"
    ) || name.starts_with(b"__preinit_array_")
        || name.starts_with(b"__init_array_")
        || name.starts_with(b"__fini_array_")
}

/// Default-script bounds with ordinary, preemptible ELF visibility.
pub fn gnu_export_bound(name: &[u8]) -> bool {
    matches!(
        name,
        b"__data_start"
            | b"__bss_start__"
            | b"__bss_end__"
            | b"_bss_end__"
            | b"__end__"
            | b"__DATA_BEGIN__"
            | b"__SDATA_BEGIN__"
            | b"__BSS_END__"
    )
}

/// The names of the bounds of the data and BSS ranges; the last three are a
/// RISC-V link's.
pub const DATA_BOUNDS: [&[u8]; 9] = [
    b"__data_start",
    b"_edata",
    b"edata",
    b"__bss_start",
    b"_end",
    b"end",
    b"__DATA_BEGIN__",
    b"__SDATA_BEGIN__",
    b"__BSS_END__",
];
/// Those of [`DATA_BOUNDS`] that end a range. A patch only adds data past the
/// image's, so the names of the starts stay right.
pub const DATA_ENDS: [&[u8]; 6] = [b"_edata", b"edata", b"__bss_start", b"_end", b"end", b"__BSS_END__"];
/// The names of the end of the text.
pub const TEXT_ENDS: [&[u8]; 3] = [b"_etext", b"etext", b"__etext"];
