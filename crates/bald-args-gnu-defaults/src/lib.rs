use bald_elf_types::Arch;
use std::ffi::OsStr;
use std::path::{Path, PathBuf};

#[derive(Default)]
pub struct Information {
    pub print_output_format: bool,
    pub output_format: Option<String>,
    pub no_standard_libraries: bool,
}

pub fn host() -> Arch {
    if cfg!(target_arch = "aarch64") {
        Arch::Aarch64
    } else if cfg!(target_arch = "riscv64") {
        Arch::Riscv64
    } else if cfg!(target_arch = "x86") {
        Arch::X86
    } else {
        Arch::X86_64
    }
}

/// GNU's prefix table holds the selected, or else the default, emulation's options.
pub fn abbreviation_options(emulation: Option<Arch>) -> bald_args_spelling::EmulationOptions {
    let arch = emulation.unwrap_or_else(host);
    if arch.is_riscv() {
        bald_args_spelling::EmulationOptions::Riscv
    } else if arch.is_arm() || arch.is_aarch64() {
        bald_args_spelling::EmulationOptions::Arm
    } else if arch.is_x86_family() {
        bald_args_spelling::EmulationOptions::X86
    } else {
        bald_args_spelling::EmulationOptions::Other
    }
}

/// Configured cross drivers select a default before explicit -m options.
pub fn program_emulation(program: Option<&OsStr>) -> Option<String> {
    triple_emulation(bald_args_spelling::program::target(program)?)
}

/// The bare-metal emulation of the GCC driver that ran the linker
/// (`COLLECT_GCC`). `arm-none-eabi-gcc` passes no `-m`, and a plain `ld.bfd`
/// in a `-B` directory does not name the target either.
pub fn driver_emulation(driver: &OsStr) -> Option<String> {
    let name = bald_args_spelling::program::name(Some(driver))?;
    let end = ["-gcc", "-g++", "-c++", "-gfortran"].iter().find_map(|tool| name.rfind(tool))?;
    triple_emulation(&name[..end]).filter(|name| bald_args_spelling::program::bare_metal_emulation(name))
}

fn triple_emulation(triple: &str) -> Option<String> {
    let arch = triple.split('-').next()?;
    // binutils' configure.tgt picks bare-metal emulations for `*-elf` and
    // `*-eabi*` targets; `arm-none-linux-gnueabihf` is a Linux one.
    let bare = !triple.contains("linux")
        && triple.split('-').skip(1).any(|part| part == "none" || part.starts_with("elf") || part.starts_with("eabi"));
    let emulation = match arch {
        "x86_64" | "amd64" if triple.ends_with("x32") => "elf32_x86_64",
        "x86_64" | "amd64" => "elf_x86_64",
        "i386" | "i486" | "i586" | "i686" => "elf_i386",
        "aarch64" | "arm64" if bare => "aarch64elf",
        "aarch64_be" if bare => "aarch64elfb",
        "aarch64" | "arm64" => "aarch64linux",
        "aarch64_be" => "aarch64linuxb",
        "arm" | "armv7" | "armv7a" | "thumbv7" if bare => "armelf",
        "armeb" if bare => "armelfb",
        "arm" | "armv7" | "armv7a" | "thumbv7" => "armelf_linux_eabi",
        "armeb" => "armelfb_linux_eabi",
        "riscv64" => "elf64lriscv",
        "riscv32" => "elf32lriscv",
        "loongarch64" => "elf64loongarch",
        "loongarch32" => "elf32loongarch",
        "powerpc64le" | "ppc64le" => "elf64lppc",
        "powerpc64" | "ppc64" => "elf64ppc",
        "powerpc" | "ppc" => "elf32ppclinux",
        "s390x" => "elf64_s390",
        "sparc64" => "elf64_sparc",
        "m68k" => "m68kelf",
        "amdgcn" => "elf64_amdgpu",
        "sh4" => "shlelf_linux",
        "sh4eb" => "shelf_linux",
        _ => return None,
    };
    Some(if triple.split('-').any(|part| part.starts_with("freebsd")) {
        format!("{emulation}_fbsd")
    } else {
        emulation.to_owned()
    })
}

pub fn search_paths(arch: Arch, sysroot: &str) -> Vec<String> {
    let (triple, suffixes): (&str, &[&str]) = match arch {
        Arch::X86_64 => return bald_input_selection::x86_64_dirs().map(|dir| format!("{sysroot}{dir}")).into(),
        Arch::X32 => ("x86_64-linux-gnux32", &["x32"]),
        Arch::X86 => ("i386-linux-gnu", &["32"]),
        Arch::Aarch64 => ("aarch64-linux-gnu", &[]),
        Arch::Aarch64Be => ("aarch64_be-linux-gnu", &[]),
        Arch::Arm => ("arm-linux-gnueabihf", &[]),
        Arch::ArmBe => ("armeb-linux-gnueabihf", &[]),
        Arch::Riscv64 => ("riscv64-linux-gnu", &["64/lp64d", "64"]),
        Arch::Riscv64Be => ("riscv64be-linux-gnu", &["64/lp64d", "64"]),
        Arch::Riscv32 => ("riscv32-linux-gnu", &["32/ilp32d", "32"]),
        Arch::Riscv32Be => ("riscv32be-linux-gnu", &["32/ilp32d", "32"]),
        Arch::LoongArch64 => ("loongarch64-linux-gnu", &["64"]),
        Arch::LoongArch32 => ("loongarch32-linux-gnu", &[]),
        Arch::Ppc64 => ("powerpc64le-linux-gnu", &["64"]),
        Arch::Ppc64V1 | Arch::Ppc64Be => ("powerpc64-linux-gnu", &["64"]),
        Arch::Ppc32 => ("powerpc-linux-gnu", &["32"]),
        Arch::S390x => ("s390x-linux-gnu", &["64"]),
        Arch::Sparc64 => ("sparc64-linux-gnu", &["64"]),
        Arch::M68k => ("m68k-linux-gnu", &[]),
        Arch::Sh4 => ("sh4-linux-gnu", &[]),
        Arch::Sh4Be => ("sh4eb-linux-gnu", &[]),
        Arch::Amdgpu => return Vec::new(),
    };
    let mut dirs: Vec<String> =
        ["/usr/local/lib/", "/lib/", "/usr/lib/"].iter().map(|prefix| format!("{prefix}{triple}")).collect();
    if arch == Arch::X32 {
        dirs.extend(["/usr/local/lib/", "/lib/", "/usr/lib/"].map(|prefix| format!("{prefix}i386-linux-gnu")));
    } else if arch == Arch::X86 {
        dirs.push("/usr/lib/x86_64-linux-gnu32".to_owned());
    }
    for prefix in ["/usr/local/lib", "/lib", "/usr/lib"] {
        dirs.extend(suffixes.iter().map(|suffix| format!("{prefix}{suffix}")));
    }
    if matches!(arch, Arch::X86 | Arch::X32) {
        dirs.push("/usr/lib/x86_64-linux-gnu".to_owned());
    }
    dirs.extend(["/usr/local/lib", "/lib", "/usr/lib"].map(String::from));
    let cross = if arch == Arch::X32 { "x86_64-linux-gnu" } else { triple };
    dirs.extend((suffixes.iter()).map(|suffix| format!("/usr/{cross}/lib{suffix}")));
    if arch == Arch::X86 {
        dirs.push("/usr/x86_64-linux-gnu/lib32".to_owned());
    }
    dirs.push(format!("/usr/{cross}/lib"));
    dirs.into_iter().map(|dir| format!("{sysroot}{dir}")).collect()
}

pub fn version(lld: bool) -> String {
    if lld {
        lld_version::<true>()
    } else {
        // Gentoo's glibc probe takes the first version and Linux takes the last
        // word. Keep Bald's own release visible between those two positions.
        const BINUTILS: &str = "2.44";
        let version = bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION"));
        format!("GNU ld (GNU Binutils {BINUTILS} compatible, bald-{version}) {BINUTILS}\n")
    }
}

pub fn lld_version<const GNU_COMPATIBLE: bool>() -> String {
    let version = bald_args_spelling::program::cli_version(env!("CARGO_PKG_VERSION"));
    let gnu = if GNU_COMPATIBLE { " (compatible with GNU linkers)" } else { "" };
    format!("bald LLD 23.1.1 compatible (bald-{version}){gnu}\n")
}

/// The file of a map for `output`. In a directory it gets the output's name.
pub fn map_file(path: &Path, output: &Path) -> PathBuf {
    let mut path = map_path(path, output);
    if path.is_dir() {
        let mut name = output.file_name().unwrap_or_default().to_os_string();
        name.push(".map");
        path.push(name);
    }
    path
}

/// Replace only the first percent, preserving native paths on every platform.
pub fn map_path(path: &Path, output: &Path) -> PathBuf {
    #[cfg(unix)]
    let (mut name, suffix) = {
        use std::os::unix::ffi::OsStrExt;
        let bytes = path.as_os_str().as_bytes();
        let Some(at) = bytes.iter().position(|&b| b == b'%') else {
            return path.to_path_buf();
        };
        (OsStr::from_bytes(&bytes[..at]).to_os_string(), OsStr::from_bytes(&bytes[at + 1..]))
    };
    #[cfg(windows)]
    let (mut name, suffix) = {
        use std::os::windows::ffi::{OsStrExt, OsStringExt};
        let units: Vec<u16> = path.as_os_str().encode_wide().collect();
        let Some(at) = units.iter().position(|&unit| unit == u16::from(b'%')) else {
            return path.to_path_buf();
        };
        (std::ffi::OsString::from_wide(&units[..at]), std::ffi::OsString::from_wide(&units[at + 1..]))
    };
    name.push(output.as_os_str());
    if suffix.is_empty() {
        name.push(".map");
    } else {
        name.push(suffix);
    }
    name.into()
}

const END_OF_SCRIPT: &str = "\n==================================================\n";

fn verbose_start(format: &str) -> String {
    let mut text = version(false);
    text.push_str("using internal linker script:\n==================================================\n");
    text.push_str(&format!("OUTPUT_FORMAT(\"{format}\")\n"));
    text
}

/// `-r --verbose`'s default script: a build that edits it and passes it back
/// with `-r -T` must get an object, not the layout of a final link.
pub fn verbose_relocatable(format: &str) -> String {
    verbose_start(format) + include_str!("relocatable.ld") + END_OF_SCRIPT
}

/// `--verbose`'s default script for `arch`, whose output format is `format`.
pub fn verbose_with_bind_now(format: &str, arch: Arch, base: u64, information: &Information, bind_now: bool) -> String {
    let mut text = verbose_start(format);
    text.push_str("ENTRY(_start)\n");
    let dirs = if information.no_standard_libraries { Vec::new() } else { search_paths(arch, "=") };
    for dir in dirs {
        text.push_str(&format!("SEARCH_DIR(\"{dir}\");\n"));
    }
    let mut script = include_str!("default.ld").replace("@BASE@", &format!("{base:#x}"));
    let ppc64 = arch.is_ppc64();
    if arch.is_arm() {
        // ARM's lazy PLT slots share .got with ordinary GOT entries. The
        // lazy table follows RELRO; immediate binding keeps it protected.
        // The generic script instead has a separate .got.plt output.
        let got = "  .got : { *(.got.plt .igot.plt .got .igot) }";
        script = script
            .replace("  .got : { *(.got .igot) }", if bind_now { got } else { "" })
            .replace("  .got.plt : { *(.got.plt .igot.plt) }", if bind_now { "" } else { got });
    } else {
        if bind_now {
            script = script
                .replace("*(.got .igot)", "*(.got.plt .igot.plt .got .igot)")
                .replace("  .got.plt : { *(.got.plt .igot.plt) }", "");
        } else if !ppc64 && arch != Arch::Sparc64 {
            let word = arch.word_size();
            let reserved = if arch.is_riscv() || arch.is_loongarch() { 2 } else { 3 };
            let header = word * reserved;
            script = script.replace(
                "DATA_SEGMENT_RELRO_END(0, .)",
                &format!("DATA_SEGMENT_RELRO_END(SIZEOF(.got.plt) >= {header} ? {header} : 0, .)"),
            );
        }
        if ppc64 {
            // PPC64's .plt is writable slot storage, unlike its .glink and
            // our canonical .iplt code. Eager slots precede the RELRO end.
            script = script.replace("  .plt : { *(.plt .iplt) }", "  .iplt : { *(.iplt) }");
            let plt = "  .plt : { *(.plt) }\n";
            if bind_now {
                script =
                    script.replace("  .dynamic : { *(.dynamic) }\n", &format!("  .dynamic : {{ *(.dynamic) }}\n{plt}"));
            } else {
                script = script.replace("  .data :", &format!("{plt}  .data :"));
            }
            script = script.replace(".got .igot)", ".got .igot .toc)");
        }
    }
    text.push_str(&script);
    text.push_str(END_OF_SCRIPT);
    text
}

/// An implicit emulation follows an explicit byte-order selection.
pub fn implicit_byte_order(arch: Arch, big: Option<bool>) -> Arch {
    big.and_then(|big| Arch::from_ident(arch.e_machine(), arch.is_32bit(), big)).unwrap_or(arch)
}
