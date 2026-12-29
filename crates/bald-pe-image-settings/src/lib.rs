//! What the command line, a module-definition file and the objects' directives together ask of a PE image's headers.
use bald_args_pe::PeArgs;
use bald_args_pe::explicit::{
    HEAP_RESERVE, IMAGE_MAJOR, IMAGE_MINOR, OS_MAJOR, OS_MINOR, STACK_RESERVE, SUBSYSTEM_MAJOR, SUBSYSTEM_MINOR,
};
use bald_coff_types::{IMAGE_FILE_MACHINE_AMD64, IMAGE_FILE_MACHINE_ARM64, IMAGE_FILE_MACHINE_I386};
use bald_pe_definition_types::{DefinitionSize, override_sizes};
use bald_pe_write_plan::ImageOptions;

/// The linker whose rules hold.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Personality {
    /// lld-link and link.exe.
    Coff,
    /// `ld.lld` for MinGW.
    Mingw,
    Gnu,
}

/// The header fields of a module-definition file.
#[derive(Clone, Copy, Default)]
pub struct Definition {
    pub base: Option<u64>,
    pub stack: DefinitionSize,
    pub heap: DefinitionSize,
    pub version: Option<(u16, u16)>,
}

/// The header fields that `.drectve` sections set.
#[derive(Clone, Copy, Default)]
pub struct Directives {
    pub subsystem_version: Option<(u16, u16)>,
    pub stack_reserve: Option<u64>,
    pub stack_commit: Option<u64>,
    pub heap_reserve: Option<u64>,
    pub heap_commit: Option<u64>,
}

/// What does not come from the options in `PeArgs`.
pub struct Request {
    pub personality: Personality,
    pub machine: u16,
    pub entry: String,
    pub dll_name: bstr::BString,
    pub subsystem: u16,
    /// The image is a DLL, for the command line or a module-definition file.
    pub dll: bool,
    /// The command line asks for a DLL.
    pub command_dll: bool,
    /// The image exports something, which only GNU ld's `--disable-reloc-section` asks about.
    pub exports: bool,
    /// `/base` or `--image-base`.
    pub base: Option<u64>,
    /// GNU ld's `--enable-auto-image-base`: where it puts this DLL.
    pub auto_base: Option<u64>,
    pub definition: Option<Definition>,
    pub directives: Directives,
    /// Bits of the characteristics that other options and the inputs ask for.
    pub file_characteristics: u16,
    pub dll_characteristics: u16,
}

/// Sizes and the requested base before an i386 image takes only their low 32 bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Wide {
    pub base: Option<u64>,
    pub stack_reserve: u64,
    pub stack_commit: u64,
    pub heap_reserve: u64,
    pub heap_commit: u64,
}

impl Wide {
    fn narrow(self) -> Self {
        Self {
            base: self.base.map(low),
            stack_reserve: low(self.stack_reserve),
            stack_commit: low(self.stack_commit),
            heap_reserve: low(self.heap_reserve),
            heap_commit: low(self.heap_commit),
        }
    }
}

fn low(value: u64) -> u64 {
    value & 0xffff_ffff
}

struct Versions {
    os: (u16, u16),
    image: (u16, u16),
    subsystem: (u16, u16),
}

/// The command line's versions. GNU ld's own defaults stand for those that a GNU-style x86 link left unset: OS 4.0,
/// subsystem 5.2 (x86-64) or 4.0 (i386), and image 0.0 (x86-64) or 1.0 (i386). ARM64, which only LLD-based toolchains
/// target, keeps LLD's.
fn versions(pe: &PeArgs, gnu_x86: bool, i386: bool) -> Versions {
    let header = &pe.header;
    let given = header.gnu_explicit;
    let or = |bit: u8, value: u16, default: u16| if gnu_x86 && given & bit == 0 { default } else { value };
    Versions {
        os: (or(OS_MAJOR, header.os_version.0, 4), or(OS_MINOR, header.os_version.1, 0)),
        image: (
            or(IMAGE_MAJOR, header.image_version.0, if i386 { 1 } else { 0 }),
            or(IMAGE_MINOR, header.image_version.1, 0),
        ),
        subsystem: (
            or(SUBSYSTEM_MAJOR, header.subsystem_version.0, if i386 { 4 } else { 5 }),
            or(SUBSYSTEM_MINOR, header.subsystem_version.1, if i386 { 0 } else { 2 }),
        ),
    }
}

/// lld-link reads the options before `/DEF`, and each nonzero field of the file then replaces one: a reserve can replace
/// `--stack` while an omitted commit keeps the command line's. For GNU ld the command line's sizes win.
fn sizes(pe: &PeArgs, request: &Request, gnu_x86: bool) -> Wide {
    let header = &pe.header;
    let directives = &request.directives;
    let gnu_ld = request.personality == Personality::Gnu;
    let default = if gnu_x86 && header.gnu_explicit & STACK_RESERVE == 0 { 0x20_0000 } else { header.stack_reserve };
    let mut wide = Wide {
        base: request.base,
        stack_reserve: directives.stack_reserve.unwrap_or(default),
        stack_commit: directives.stack_commit.unwrap_or(header.stack_commit),
        heap_reserve: header.heap_reserve,
        heap_commit: header.heap_commit,
    };
    if let Some(definition) = request.definition {
        if let Some(base) = definition.base
            && base != 0
        {
            wide.base = Some(base);
        }
        // A `/DEF:` file keeps lld-link's precedence.
        let gnu = gnu_ld && pe.definitions.is_empty();
        if !gnu || header.gnu_explicit & STACK_RESERVE == 0 {
            override_sizes(definition.stack.image(), &mut wide.stack_reserve, &mut wide.stack_commit, gnu);
        }
        if !gnu || header.gnu_explicit & HEAP_RESERVE == 0 {
            override_sizes(definition.heap.image(), &mut wide.heap_reserve, &mut wide.heap_commit, gnu);
        }
    }
    if gnu_ld {
        // GNU's `-stack` and `-heap` directives win over everything else.
        let i386 = request.machine == IMAGE_FILE_MACHINE_I386;
        let or = |value: Option<u64>, other: u64| match value {
            Some(value) if i386 => low(value),
            Some(value) => value,
            None => other,
        };
        wide.stack_reserve = or(directives.stack_reserve, wide.stack_reserve);
        wide.stack_commit = or(directives.stack_commit, wide.stack_commit);
        wide.heap_reserve = or(directives.heap_reserve, wide.heap_reserve);
        wide.heap_commit = or(directives.heap_commit, wide.heap_commit);
    }
    wide
}

/// Where the image wants to be, given what was asked for.
fn base(asked: Option<u64>, pe: &PeArgs, request: &Request, large: bool) -> u64 {
    let i386 = request.machine == IMAGE_FILE_MACHINE_I386;
    if let Some(base) = asked {
        base
    } else if request.command_dll {
        match request.auto_base {
            Some(base) if !pe.lld_link => base,
            _ if i386 => 0x1000_0000,
            _ => 0x1_8000_0000,
        }
    } else if i386 || request.machine == IMAGE_FILE_MACHINE_AMD64 && !large {
        // An x64 program restricted to the low 2 GiB needs a usable preferred base even when /FIXED prevents the loader
        // from rebasing it.
        0x40_0000
    } else {
        bald_pe_write_plan::DEFAULT_EXE_BASE
    }
}

/// The options that the headers are written from, and the sizes and base as they were asked for.
pub fn settle(pe: &PeArgs, request: Request) -> (ImageOptions, Wide) {
    let i386 = request.machine == IMAGE_FILE_MACHINE_I386;
    let gnu_ld = request.personality == Personality::Gnu;
    let gnu_x86 = gnu_ld && (i386 || request.machine == IMAGE_FILE_MACHINE_AMD64);
    let mut versions = versions(pe, gnu_x86, i386);
    // A subsystem version in `.drectve` sets the OS version too.
    if let Some(version) = request.directives.subsystem_version {
        versions.subsystem = version;
        versions.os = version;
    }
    // GNU ld's VERSION statement sets nothing.
    if let Some(definition) = request.definition
        && let Some((major, minor)) = definition.version
        && !(gnu_ld && pe.definitions.is_empty())
    {
        if major != 0 {
            versions.image.0 = major;
        }
        if minor != 0 {
            versions.image.1 = minor;
        }
    }
    let asked = sizes(pe, &request, gnu_x86);
    let kept = if i386 { asked.narrow() } else { asked };
    let large = pe.large_address_aware.unwrap_or(!i386);
    let image = ImageOptions {
        base: base(kept.base, pe, &request, large),
        // GNU ld's --disable-reloc-section leaves the relocations of a DLL, or of an executable that exports anything.
        fixed: pe.fixed && !(gnu_ld && (request.dll || request.exports)),
        dynamic_base: if request.personality == Personality::Mingw && request.machine == IMAGE_FILE_MACHINE_ARM64 {
            true
        } else {
            pe.dynamic_base.unwrap_or(!pe.fixed)
        },
        nx_compat: pe.header.nx_compat,
        // A 32-bit image has no 64-bit address space to randomize in.
        high_entropy_va: pe.header.high_entropy_va && !i386,
        large_address_aware: large,
        file_alignment: pe.header.file_alignment,
        section_alignment: pe.header.section_alignment,
        stack_reserve: kept.stack_reserve,
        stack_commit: kept.stack_commit,
        heap_reserve: kept.heap_reserve,
        heap_commit: kept.heap_commit,
        os_version: versions.os,
        version: versions.image,
        subsystem_version: versions.subsystem,
        machine: request.machine,
        subsystem: request.subsystem,
        entry: request.entry,
        dll: request.dll,
        dll_name: request.dll_name,
        file_characteristics: request.file_characteristics,
        dll_characteristics: request.dll_characteristics,
    };
    (image, asked)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn request(personality: Personality, machine: u16) -> Request {
        Request {
            personality,
            machine,
            entry: String::new(),
            dll_name: "a.dll".into(),
            subsystem: 3,
            dll: false,
            command_dll: false,
            exports: false,
            base: None,
            auto_base: None,
            definition: None,
            directives: Directives::default(),
            file_characteristics: 0,
            dll_characteristics: 0,
        }
    }

    #[test]
    fn gnu_directive_sizes_narrow_only_for_pe32_output() {
        let directives = Directives {
            stack_reserve: Some(u64::MAX),
            stack_commit: Some(0xffff_ffff_8000_0000),
            heap_reserve: Some(0xffff_ffff_8000_0000),
            heap_commit: Some(u64::MAX),
            ..Directives::default()
        };
        for (machine, wide) in [
            (IMAGE_FILE_MACHINE_I386, [0xffff_ffff, 0x8000_0000, 0x8000_0000, 0xffff_ffff]),
            (IMAGE_FILE_MACHINE_AMD64, [u64::MAX, 0xffff_ffff_8000_0000, 0xffff_ffff_8000_0000, u64::MAX]),
        ] {
            let request = Request { directives, ..request(Personality::Gnu, machine) };
            let (image, asked) = settle(&PeArgs::default(), request);
            assert_eq!([image.stack_reserve, image.stack_commit, image.heap_reserve, image.heap_commit], wide);
            assert_eq!([asked.stack_reserve, asked.stack_commit, asked.heap_reserve, asked.heap_commit], wide);
        }
    }

    #[test]
    fn a_definition_file_replaces_single_fields() {
        let definition = Definition {
            base: Some(0x1000_0000),
            stack: DefinitionSize::Reserve(0x30_0000),
            heap: DefinitionSize::WithCommit(0, 0x2000),
            version: Some((0, 5)),
        };
        let mut pe = PeArgs::default();
        pe.header.stack_commit = 0x3000;
        pe.header.image_version = (7, 1);
        let mut image = |personality, given| {
            pe.header.gnu_explicit = given;
            let request = Request { definition: Some(definition), ..request(personality, IMAGE_FILE_MACHINE_AMD64) };
            let image = settle(&pe, request).0;
            assert_eq!(image.base, 0x1000_0000);
            (image.stack_reserve, image.stack_commit, image.heap_reserve, image.heap_commit, image.version)
        };
        assert_eq!(image(Personality::Coff, 0), (0x30_0000, 0x3000, 0x10_0000, 0x2000, (7, 5)));
        assert_eq!(image(Personality::Gnu, 0), (0x30_0000, 0x3000, 0, 0x2000, (0, 0)));
        assert_eq!(image(Personality::Gnu, STACK_RESERVE), (0x10_0000, 0x3000, 0, 0x2000, (0, 0)));
    }

    #[test]
    fn the_preferred_base_depends_on_the_machine_and_the_kind_of_image() {
        for (machine, dll, large, base) in [
            (IMAGE_FILE_MACHINE_AMD64, false, None, 0x1_4000_0000),
            (IMAGE_FILE_MACHINE_AMD64, false, Some(false), 0x40_0000),
            (IMAGE_FILE_MACHINE_AMD64, true, Some(false), 0x1_8000_0000),
            (IMAGE_FILE_MACHINE_ARM64, false, Some(false), 0x1_4000_0000),
            (IMAGE_FILE_MACHINE_I386, false, None, 0x40_0000),
            (IMAGE_FILE_MACHINE_I386, true, None, 0x1000_0000),
        ] {
            let pe = PeArgs { large_address_aware: large, ..PeArgs::default() };
            let request = Request { dll, command_dll: dll, ..request(Personality::Coff, machine) };
            assert_eq!(settle(&pe, request).0.base, base);
        }
    }
}
