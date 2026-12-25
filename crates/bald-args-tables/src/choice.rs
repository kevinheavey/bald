//! Options whose value is one of a few words, or an address.
use bald_args_build_id::{Selection, Style, styled};
use bald_args_common::IcfArg;
use bald_args_elf::{BuildId, DebugCompress, HashStyle, OrphanHandling, SectionOrder, SortCommon, Unresolved};
use bald_args_elf_formats::relocation_packing::PackingFormat;
use bald_args_state::{CommonState, ElfLayoutState, ElfLinkState, IcfRequest, InputState};
use bald_args_words::number::address;
use bald_args_words::{identity, keyword};

pub enum Choice {
    Folding(IcfArg),
    Hash(HashStyle),
    Orphans(OrphanHandling),
    Undefined(Unresolved),
    Identity(Style),
    Compression(DebugCompress),
    /// The address of an executable that cannot move.
    Base(u64),
    /// The addresses of `.text`, `.data` and `.bss`.
    Text(u64),
    Data(u64),
    Bss(u64),
    /// Whether to pack relative relocations.
    Packing(bool),
    /// The order of common symbols by alignment.
    Commons(SortCommon),
    /// What the sections with one name are sorted by.
    Sections(SectionOrder),
    /// Whether messages show names as they are in the files.
    Mangled(bool),
}

pub fn folding(mode: &str) -> Option<IcfArg> {
    Some(match mode {
        "none" => IcfArg::None,
        "safe" => IcfArg::Safe,
        "all" => IcfArg::All,
        _ => return None,
    })
}

pub fn compression(style: &str) -> Option<DebugCompress> {
    Some(match style {
        "none" => DebugCompress::None,
        "zlib" | "zlib-gabi" => DebugCompress::Zlib,
        "zstd" => DebugCompress::Zstd,
        _ => return None,
    })
}

impl Choice {
    /// `value` in the spelling that every linker takes. Other handlers see the rest.
    fn parse(option: &str, value: &str) -> Option<Self> {
        Some(match option {
            // GNU ld reads both the same way.
            "--image-base" | "-Ttext-segment" => Self::Base(address(value)?),
            "-Ttext" => Self::Text(address(value)?),
            "-Tdata" => Self::Data(address(value)?),
            "-Tbss" => Self::Bss(address(value)?),
            "--icf" => Self::Folding(folding(value)?),
            "--hash-style" => Self::Hash(bald_args_values::hash_style(value)?),
            "--orphan-handling" => Self::Orphans(bald_args_values::orphans(value)?),
            "--unresolved-symbols" => Self::Undefined(bald_args_values::unresolved(value)?),
            "--build-id" => Self::Identity(styled(value)?),
            "--compress-debug-sections" => Self::Compression(compression(value)?),
            "--pack-dyn-relocs" => Self::Packing(keyword::relative(value)?),
            "--demangle" => Self::Mangled(keyword::mangled(value)?),
            "--sort-common" => {
                Self::Commons(if keyword::descending(value)? { SortCommon::Descending } else { SortCommon::Ascending })
            }
            "--sort-section" => Self::Sections(if keyword::by_name(value)? {
                SectionOrder::SortByName
            } else {
                SectionOrder::SortByAlignment
            }),
            _ => return None,
        })
    }

    fn set(
        self,
        input: &mut InputState<'_>,
        common: &mut CommonState<'_>,
        layout: &mut ElfLayoutState,
        link: &mut ElfLinkState,
    ) {
        match self {
            Self::Folding(mode) => common.icf = IcfRequest::Mode(mode),
            Self::Hash(style) => layout.args.hash_style = style,
            Self::Orphans(policy) => link.args.orphan_handling = policy,
            Self::Undefined(mode) => link.z.unresolved.set_mode(mode),
            Self::Identity(Style::Off) => layout.build_id = Selection::Disabled,
            Self::Identity(Style::Random) => layout.build_id = Selection::Random,
            Self::Identity(Style::Hash(hash)) => layout.build_id = Selection::Selected(BuildId::Hash(hash)),
            Self::Base(address) => common.args.image_base = Some(address),
            // `settle_front` puts them into the list for all sections.
            Self::Text(address) => layout.args.control.short_segment_starts[0] = Some(address),
            Self::Data(address) => layout.args.control.short_segment_starts[1] = Some(address),
            Self::Bss(address) => layout.args.control.short_segment_starts[2] = Some(address),
            Self::Mangled(on) => link.reports.mangled_names = Some(on),
            Self::Sections(order) => layout.args.section_order = order,
            Self::Commons(order) => link.args.sort_common = order,
            Self::Compression(style) => layout.args.compress_debug = style,
            // Only LLD has this one.
            Self::Packing(on) => {
                input.lld_options = true;
                link.z.packing_format = if on { PackingFormat::Relr } else { PackingFormat::None };
            }
        }
    }
}

/// Apply an option with its value. The result says whether both are known here.
pub fn set(
    option: &str,
    value: &str,
    input: &mut InputState<'_>,
    common: &mut CommonState<'_>,
    layout: &mut ElfLayoutState,
    link: &mut ElfLinkState,
) -> bool {
    if option == "--build-id"
        && let Some(bytes) = identity::bytes(value)
    {
        layout.build_id = Selection::Selected(BuildId::Hex(bytes));
        return true;
    }
    if option == "--package-metadata" {
        if common.mode.lld() {
            return false;
        }
        layout.args.package_metadata = Some(value.into());
        return true;
    }
    let Some(choice) = Choice::parse(option, value) else { return false };
    choice.set(input, common, layout, link);
    true
}
