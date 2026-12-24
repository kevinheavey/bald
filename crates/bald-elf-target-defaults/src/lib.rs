#![forbid(clippy::pub_use)]
use bald_args_elf::LinkArgs;
use bald_elf_types::Arch;
/// Compact LLD images use byte-sized pages, including linker-script
/// constants. LLD warns about an `--image-base` off that page size.
pub fn max_page_size(
    args: &LinkArgs<'_, '_>,
    arch: Arch,
    bare: bool,
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> u64 {
    if args.elf.linking.ld_lld && args.elf.layout.magic != bald_args_elf::Magic::Normal {
        // lld warns about page sizes off its own defaults (1 MiB SPARC pages, 16 KiB LoongArch common pages).
        let max = if arch == Arch::Sparc64 { 0x10_0000 } else { arch.default_max_page_size() };
        let common = if arch == Arch::Sparc64 {
            0x2000
        } else if arch.is_loongarch() {
            0x4000
        } else {
            0x1000
        };
        let sizes = [
            ("max", args.elf.layout.max_page_size, max),
            ("common", args.elf.linking.z_flags.common_page_size, common),
        ];
        for (option, _, _) in sizes.into_iter().filter(|&(_, size, default)| size.is_some_and(|size| size != default)) {
            diagnostics.warn(format_args!("-z {option}-page-size set, but paging disabled by omagic or nmagic"));
        }
        return 1;
    }
    let page = args.elf.layout.max_page_size.unwrap_or_else(|| {
        (if bare && arch.is_arm() { 4096 } else { arch.default_max_page_size() })
            .max(args.elf.linking.z_flags.common_page_size.filter(|_| !args.elf.linking.ld_lld).unwrap_or(0))
    });
    if let Some(base) = args.common.image_base.filter(|base| page != 0 && base % page != 0) {
        if args.elf.linking.ld_lld {
            diagnostics.warn(format_args!("--image-base: address isn't multiple of page size: {base:#x}"));
        } else if args.elf.layout.magic == bald_args_elf::Magic::Normal {
            // The segment starts at the page below (GNU ld PR 11628). `-n`
            // and `-N` images are not paged, and GNU ld says nothing.
            diagnostics.warn(format_args!("address of `text-segment' isn't multiple of maximum page size"));
        }
    }
    if !args.elf.linking.ld_lld && args.elf.layout.magic == bald_args_elf::Magic::Normal && arch.is_x86_family() {
        // Only the built-in scripts read these: `rodata-segment` where code
        // has its own pages.
        let control = &args.elf.layout.control;
        let builtin = !args.elf.output_kind.is_relocatable()
            && args.elf.script.script_sections.as_ref().is_none_or(|script| script.insert().is_some());
        let separate = control.builtin_separate_code(arch, args.elf.optimization.execute_only);
        let rodata = control.rodata_segment.filter(|_| separate != bald_layout_control::SeparateCode::Off);
        for (name, address) in [("rodata", rodata), ("ldata", control.ldata_segment)] {
            if builtin && page != 0 && address.is_some_and(|address| address % page != 0) {
                diagnostics.warn(format_args!("address of `{name}-segment' isn't multiple of maximum page size"));
            }
        }
    }
    page
}
/// Options the reference linker refuses or ignores together with this
/// target, these inputs or each other.
pub fn check_combinations(
    args: &LinkArgs<'_, '_>,
    arch: Arch,
    dsos: &[bald_dynamic::SharedObject<'_>],
    diagnostics: &bald_args_diagnostics::Diagnostics,
) -> anyhow::Result<()> {
    check_apply_dynamic_relocs(args, arch)?;
    if args.elf.linking.ld_lld {
        if args.elf.optimization.execute_only && !args.elf.layout.rosegment {
            anyhow::bail!("--execute-only and --no-rosegment cannot be used together");
        }
        return Ok(());
    }
    // Nothing would load the library: a raw image has no dynamic section to
    // name it. GNU ld cannot read one for such an output either.
    if args.elf.optimization.oformat.is_some()
        && let Some(dso) = dsos.first()
    {
        anyhow::bail!("{}: a raw --oformat image cannot link against a shared library", dso.name);
    }
    if args.elf.linking.z_flags.cet.retpoline_plt && !arch.is_x86_family() {
        diagnostics.warn(format_args!("-z retpolineplt ignored"));
    }
    Ok(())
}

/// PT_INTERP: an explicit path, no path after `--no-dynamic-linker`, or the
/// target's glibc loader inferred as GCC does, rather than GNU ld's defaults.
pub fn dynamic_linker<'a>(args: &'a LinkArgs<'_, '_>, arch: Arch, e_flags: u32) -> &'a str {
    let given = &args.elf.layout.dynamic_linker;
    if args.elf.layout.dynamic_linker_given || given.is_empty() {
        return given;
    }
    if args.elf.linking.ld_lld {
        return "";
    }
    let riscv = e_flags & 0x6;
    let loongarch = e_flags & bald_elf_loongarch::EF_LOONGARCH_ABI_MODIFIER_MASK;
    match arch {
        Arch::X86_64 => "/lib64/ld-linux-x86-64.so.2",
        Arch::X32 => "/libx32/ld-linux-x32.so.2",
        Arch::X86 => "/lib/ld-linux.so.2",
        Arch::Aarch64 => "/lib/ld-linux-aarch64.so.1",
        Arch::Aarch64Be => "/lib/ld-linux-aarch64_be.so.1",
        Arch::Riscv64 | Arch::Riscv64Be => match riscv {
            0 => "/lib/ld-linux-riscv64-lp64.so.1",
            2 => "/lib/ld-linux-riscv64-lp64f.so.1",
            _ => "/lib/ld-linux-riscv64-lp64d.so.1",
        },
        Arch::Riscv32 | Arch::Riscv32Be => match riscv {
            0 => "/lib/ld-linux-riscv32-ilp32.so.1",
            2 => "/lib/ld-linux-riscv32-ilp32f.so.1",
            _ => "/lib/ld-linux-riscv32-ilp32d.so.1",
        },
        Arch::Arm | Arch::ArmBe => bald_elf_arm::default_interpreter(e_flags),
        Arch::Ppc64 | Arch::Ppc64Be => "/lib64/ld64.so.2",
        Arch::Ppc64V1 => "/lib64/ld64.so.1",
        Arch::S390x => "/lib/ld64.so.1",
        Arch::Ppc32 | Arch::M68k => "/lib/ld.so.1",
        Arch::LoongArch64 => match loongarch {
            1 => "/lib64/ld-linux-loongarch-lp64s.so.1",
            2 => "/lib64/ld-linux-loongarch-lp64f.so.1",
            _ => "/lib64/ld-linux-loongarch-lp64d.so.1",
        },
        Arch::LoongArch32 => match loongarch {
            1 => "/lib32/ld-linux-loongarch-ilp32s.so.1",
            2 => "/lib32/ld-linux-loongarch-ilp32f.so.1",
            _ => "/lib32/ld-linux-loongarch-ilp32d.so.1",
        },
        Arch::Sparc64 => "/lib64/ld-linux.so.2",
        Arch::Amdgpu => "",
        Arch::Sh4 | Arch::Sh4Be => "/lib/ld-linux.so.2",
    }
}

/// Device images need the runtime ABI in the ELF header regardless of
/// driver or script. An explicit elf64_amdgpu emulation selects HSA.
pub fn osabi(
    args: &LinkArgs<'_, '_>,
    arch: Arch,
    files: &[bald_input_types::FileRef<'_>],
    dsos: &[bald_dynamic::SharedObject<'_>],
    ranks: bald_layout_dyn_demand::ranks::InputRanks<'_>,
) -> u8 {
    if args.elf.linking.ld_lld && args.elf.script.script_targets.first().is_some_and(|name| name.ends_with("-freebsd"))
    {
        return 9;
    }
    args.elf.optimization.osabi.unwrap_or_else(|| {
        let inherit = args.elf.linking.ld_lld
            && args.elf.optimization.emulation.is_none()
            && args.elf.script.script_targets.is_empty();
        if inherit || arch == Arch::Amdgpu {
            let object = files.iter().zip(ranks.files.0).map(|(f, &i)| (i, f.data[7]));
            let shared = dsos.iter().zip(ranks.dsos.0).map(|(d, &i)| (i, d.osabi()));
            object.chain(shared).filter(|&(_, abi)| abi != 0).min_by_key(|&(i, _)| i).map_or(0, |(_, abi)| abi)
        } else {
            0
        }
    })
}
/// GNU ld given no target (no `-m`, `LDEMULATION`, target-prefixed program
/// name or script `OUTPUT_FORMAT`/`OUTPUT_ARCH`) links for its configured
/// default emulation, the host's: GCC's configure relies on GNU ld 2.47
/// refusing a 32-bit i386 `conftest.o` there. Only the x86-64 host's
/// elf_x86_64 default is modelled. Bald still takes a
/// foreign-machine input as naming the target (GNU ld does not recognise
/// one at all), but an input of the default's own family that its output
/// cannot hold gets GNU's error, naming the first input of the link's `arch`.
pub fn gnu_default_conflict(
    args: &LinkArgs<'_, '_>,
    arch: Arch,
    files: &[bald_input_types::FileRef<'_>],
    dsos: &[bald_dynamic::SharedObject<'_>],
) -> Option<String> {
    // x32 inputs fail to parse before this; GNU refuses them here too.
    if arch != Arch::X86
        || !cfg!(target_arch = "x86_64")
        || args.elf.linking.ld_lld
        || args.elf.optimization.emulation.is_some()
        || !args.elf.script.script_targets.is_empty()
        || args.elf.script.script_output_arch.is_some()
    {
        return None;
    }
    let ident = |machine, elf32, big| Arch::from_ident(machine, elf32, big) == Some(arch);
    let name = files
        .iter()
        .find(|f| ident(f.e_machine, f.elf32, f.big_endian))
        .map(|f| f.name)
        .or_else(|| dsos.iter().find(|d| ident(d.e_machine, d.elf32, d.big_endian)).map(|d| d.name.as_ref()))?;
    Some(format!("i386 architecture of input file `{name}' is incompatible with i386:x86-64 output"))
}
/// `--[no-]apply-dynamic-relocs` the target's loader cannot honour.
fn check_apply_dynamic_relocs(args: &LinkArgs<'_, '_>, arch: Arch) -> anyhow::Result<()> {
    // A REL target keeps its addends in the relocated places, so there is
    // nothing to leave out; mold refuses the request there too.
    // SH writes RELA, but glibc's SH loader still reads in-place addends.
    if args.elf.layout.content.apply_dynamic_relocs == Some(false)
        && (!arch.uses_rela() || matches!(arch, Arch::Sh4 | Arch::Sh4Be))
    {
        return Err(bald_error::unsupported(format!(
            "--no-apply-dynamic-relocs may not be used on {arch:?}: its dynamic relocations keep their addends in place"
        )));
    }
    if args.elf.layout.content.apply_dynamic_relocs == Some(true) && arch == Arch::Sparc64 {
        return Err(bald_error::unsupported(
            "--apply-dynamic-relocs may not be used on Sparc64: its loader adds the \
             place's contents to the relocation's addend",
        ));
    }
    Ok(())
}
#[cfg(test)]
mod target_tests;
