//! The `-z` keywords that only turn one setting on or off. The last one of a pair wins.
use bald_args_state::ZOptions;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Switch {
    CombineRelocs,
    CopyRelocs,
    Now,
    Relro,
    /// `-z text`: refuse relocations in read-only sections.
    PureText,
    SectionHeaders,
    TextSectionPrefix,
    RelativeRelocs,
    DynamicUndefinedWeak,
    /// lld's dynamic relocation format: bald writes the target's own,
    /// which the link checks this against once the target is known.
    ImplicitAddends,
    StartStopGc,
    /// This also undoes lld's `-z nognustack`.
    ExecutableStack,
}

impl Switch {
    /// The setting that a keyword names, and whether it turns it on.
    pub fn parse(keyword: &str, lld: bool) -> Option<(Self, bool)> {
        Some(match keyword {
            // Dynamic relocations are already combined, with RELATIVE entries
            // first; leaving them unsorted would only make the loader slower.
            "combreloc" => (Self::CombineRelocs, true),
            "nocombreloc" => (Self::CombineRelocs, false),
            "copyreloc" if lld => (Self::CopyRelocs, true),
            "nocopyreloc" => (Self::CopyRelocs, false),
            "now" => (Self::Now, true),
            "lazy" => (Self::Now, false),
            "relro" => (Self::Relro, true),
            "norelro" => (Self::Relro, false),
            "text" => (Self::PureText, true),
            "notext" | "textoff" => (Self::PureText, false),
            "sectionheader" => (Self::SectionHeaders, true),
            "nosectionheader" => (Self::SectionHeaders, false),
            "keep-text-section-prefix" => (Self::TextSectionPrefix, true),
            "nokeep-text-section-prefix" => (Self::TextSectionPrefix, false),
            "pack-relative-relocs" => (Self::RelativeRelocs, true),
            "nopack-relative-relocs" => (Self::RelativeRelocs, false),
            "dynamic-undefined-weak" => (Self::DynamicUndefinedWeak, true),
            "nodynamic-undefined-weak" => (Self::DynamicUndefinedWeak, false),
            "rel" => (Self::ImplicitAddends, true),
            "rela" => (Self::ImplicitAddends, false),
            "start-stop-gc" => (Self::StartStopGc, true),
            "nostart-stop-gc" => (Self::StartStopGc, false),
            "execstack" => (Self::ExecutableStack, true),
            "noexecstack" => (Self::ExecutableStack, false),
            _ => return None,
        })
    }

    pub fn set(self, z: &mut ZOptions, on: bool) {
        match self {
            Self::CombineRelocs => z.flags.no_combreloc = !on,
            Self::CopyRelocs => z.flags.no_copy_reloc = !on,
            Self::Now => z.now = on,
            Self::Relro => {
                z.relro = on;
                z.relro_explicit = true;
            }
            Self::PureText => z.flags.notext = Some(!on),
            Self::SectionHeaders => z.no_section_headers = !on,
            Self::TextSectionPrefix => z.keep_text_section_prefix = on,
            Self::RelativeRelocs => z.pack_relative_relocs = on,
            Self::DynamicUndefinedWeak => z.flags.symbols.dynamic_undefined_weak = Some(on),
            Self::ImplicitAddends => z.flags.dynamic_rela = Some(!on),
            Self::StartStopGc => z.flags.symbols.start_stop_gc = on,
            Self::ExecutableStack => {
                z.execstack = Some(on);
                z.flags.nognustack = false;
            }
        }
    }
}
