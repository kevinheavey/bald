use anyhow::{Context, Result};
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::{
    ARM_THREAD_STATE_COUNT, ARM_THREAD_STATE64_COUNT, Arch, BUILD_VERSION_CMD_SIZE, DYLD_INFO_CMD_SIZE,
    DYSYMTAB_CMD_SIZE, LINKEDIT_DATA_CMD_SIZE, MAIN_CMD_SIZE, OutSec, OutputMode, SYMTAB_CMD_SIZE, SegOut,
    X86_THREAD_STATE64_COUNT, checked_align_up, command_string_size, rpaths_size, seg_rank,
};
use bald_macho_dylib::MachoDylib;
use bald_macho_ids::OutputSectionId;
use bald_macho_input::MachoObject;
use bald_macho_types::{
    CPU_SUBTYPE_ARM64E, ENCRYPTION_INFO_64_CMD_SIZE, ENCRYPTION_INFO_CMD_SIZE, ROUTINES_CMD_SIZE,
    S_ATTR_PURE_INSTRUCTIONS, S_THREAD_LOCAL_REGULAR, S_THREAD_LOCAL_VARIABLES, S_THREAD_LOCAL_ZEROFILL, SECTION_TYPE,
    SG_READ_ONLY, UUID_CMD_SIZE, VERSION_MIN_CMD_SIZE, VM_PROT_READ, VM_PROT_WRITE, version_min_command,
};
use std::path::Path;

pub struct ImageLayout {
    pub text_out: Vec<OutputSectionId>,
    pub data_out: Vec<OutputSectionId>,
    pub install_name: String,
    pub sizeofcmds: u32,
    pub arm64e: bool,
    pub chained: Option<bald_macho_core::Dyld>,
    pub text_vmsize: u64,
    pub text_filesize: u64,
    pub data_vmaddr: u64,
    pub data_vmsize: u64,
    pub data_fileoff: u64,
    pub data_segs: Vec<SegOut>,
    pub linkedit_fileoff: u64,
}

#[derive(Clone, Copy, Debug)]
pub struct LayoutOptions<'a> {
    pub sectalign: &'a [(String, String, u32)],
    pub install_name: Option<&'a str>,
    pub chained_fixups: bool,
    pub init_routine: bool,
    pub rpaths: &'a [Vec<u8>],
    pub headerpad: Option<u64>,
    pub headerpad_max: bool,
    pub header: &'a bald_macho_core::HeaderOptions<'a>,
    /// Segments `segment$` bounds name: emitted, empty, if nothing fills them.
    pub segments: &'a [String],
    /// Sections whose size must stay their contents: those `section$`
    /// bounds name, whose `section$end$` would take in an incremental
    /// reserve (a registry walked from start to end would read zeros; an
    /// image with such bounds is never patched anyway), and `-sectcreate`
    /// data, which a patch never rewrites and a reader takes whole.
    pub bounded: &'a [OutputSectionId],
    /// (platform, minimum OS, SDK): which version command the image has.
    pub platform_version: (u32, u32, u32),
}

pub struct LayoutRequest<'a> {
    pub output: &'a Path,
    pub options: LayoutOptions<'a>,
    pub objects: &'a [MachoObject<'a>],
    pub dylibs: &'a [MachoDylib],
    pub out_secs: &'a mut [OutSec],
    pub arch: Arch,
    pub page: u64,
    pub mode: OutputMode,
}

fn segment_command_size(arch: Arch, section_count: usize) -> Result<u32> {
    let nsects =
        u32::try_from(section_count).map_err(|e| int_context(e, "Mach-O segment section count exceeds u32"))?;
    // 72 + 80/section in 64-bit, 56 + 68/section in 32-bit.
    let (fixed, per_section) = if arch.is_64() { (72u32, 80u32) } else { (56, 68) };
    nsects
        .checked_mul(per_section)
        .and_then(|size| size.checked_add(fixed))
        .context("Mach-O segment command size exceeds u32")
}

fn checked_command_sum(total: u32, addition: u32, description: &'static str) -> Result<u32> {
    total.checked_add(addition).context(description)
}

fn validate_output_segment_capacity(dylib: bool, data_segments: usize) -> Result<()> {
    let text_segment_index = usize::from(!dylib);
    u8::try_from(text_segment_index.checked_add(data_segments).context("Mach-O output-segment count overflows usize")?)
        .map_err(|e| int_context(e, "Mach-O output-segment count exceeds u8"))?;
    Ok(())
}

/// Limit the reserve, which a large atom can raise past a section's usual
/// share, to three sixteenths on large arm64 code sections.
/// Taper the cap below branch reach so crossing it never shrinks the layout.
fn layout_reserve(section: &OutSec, arch: Arch) -> u64 {
    let reserve = bald_macho_core::incremental_reserve(section);
    if arch != Arch::Arm64 || !section.is_pure_text() {
        return reserve;
    }
    let size = section.extent.allocated();
    let cap = bald_macho_types::ARM64_BRANCH_SPAN.saturating_sub(size) + (size / 16 * 3).next_multiple_of(16);
    reserve.min(cap)
}

/// Give the sections that merging left their final names and alignments. Explicit placement, without `data_const`,
/// overrides automatic `__DATA_CONST` classification.
///
/// `-sectalign` sets a section's alignment, the last one given for it winning as in ld64.lld. ld64.lld can set it
/// below what the section's inputs need, misaligning them; Bald keeps their alignment. It goes by output names.
fn adjust(out_secs: &mut [OutSec], data_const: Option<(Option<bool>, bool)>, sectalign: &[(String, String, u32)]) {
    for section in out_secs {
        adjust_one(section, data_const, sectalign);
    }
}

fn adjust_one(section: &mut OutSec, data_const: Option<(Option<bool>, bool)>, sectalign: &[(String, String, u32)]) {
    if section.flags & SECTION_TYPE == S_THREAD_LOCAL_VARIABLES {
        section.align_pow2 = section.align_pow2.max(3);
    }
    if let Some((option, by_default)) = data_const
        && section.segname != "__TEXT"
        && bald_macho_section_renames::const_data(option, by_default, &section.segname, &section.sectname)
    {
        section.segname = "__DATA_CONST".to_owned();
    }
    let mut asked = 0;
    for (segment, name, align) in sectalign {
        if *segment == section.segname && *name == section.sectname {
            asked = *align;
        }
    }
    section.align_pow2 = section.align_pow2.max(asked);
}

fn is_thread_data(section: &OutSec) -> bool {
    matches!(section.flags & SECTION_TYPE, S_THREAD_LOCAL_REGULAR | S_THREAD_LOCAL_ZEROFILL)
}

/// dyld copies one TLV template; offsets are relative to its first byte. So its sections have the same alignment.
fn align_threads(out_secs: &mut [OutSec]) {
    let mut align = 0;
    for section in out_secs.iter() {
        if is_thread_data(section) {
            align = align.max(section.align_pow2);
        }
    }
    for section in out_secs {
        if is_thread_data(section) {
            section.align_pow2 = align;
        }
    }
}

/// An incremental image keeps room at the end of the sections a later link may write into.
fn reserve(
    out_secs: &mut [OutSec],
    bounded: &[OutputSectionId],
    room: impl Fn(&OutSec) -> u64,
) -> std::result::Result<(), &'static str> {
    let mut selectors = 3;
    for section in out_secs.iter() {
        if section.sectname == "__objc_selrefs" {
            selectors = selectors.max(section.align_pow2);
        }
    }
    for (index, section) in out_secs.iter_mut().enumerate() {
        if !bounded.contains(&OutputSectionId::from_usize_unchecked(index)) {
            let room = room(section);
            reserve_one(section, room, selectors)?;
        }
    }
    Ok(())
}

fn reserve_one(section: &mut OutSec, room: u64, selectors: u32) -> std::result::Result<(), &'static str> {
    let exact = bald_macho_core::section_policy(&section.segname, &section.sectname, section.flags).exact();
    section.extent = section.extent.with_reserve(room, exact).ok_or("section reserve exceeds u64")?;
    if section.segname == "__DATA" && section.sectname == "__data" {
        section.align_pow2 = section.align_pow2.max(selectors);
        let align = 1u64.checked_shl(selectors).ok_or("selector alignment exceeds u64")?;
        section.extent = bald_arithmetic::checked_align_up_pow2(section.extent.allocated(), align)
            .ok_or("Mach-O selector reserve overflows while aligning")?
            .into();
    }
    Ok(())
}

/// Order output sections: by segment, then code/data/zerofill within.
///
/// The thread-local DATA sections are kept adjacent, initialised part
/// first: dyld copies the single span from the first to the last of them
/// into each thread's TLS block, so anything sorted in between (e.g.
/// __thread_ptrs, a neighbour by name) would shift every later variable.
///
/// Preserve input order within these groups, as ld64.lld does for
/// unranked sections; a name sort can push a valid n_sect beyond u8.
/// Every zerofill section still follows every non-zerofill one, as the
/// file-size computation requires: the only zerofill section in the
/// thread-local group is its last member.
fn order(out_secs: &[OutSec], incremental: bool) -> Vec<OutputSectionId> {
    let selector_anchor =
        incremental.then(|| out_secs.iter().rposition(|s| s.segname == "__DATA" && s.sectname == "__data")).flatten();
    let mut order: Vec<OutputSectionId> = (0..out_secs.len()).map(OutputSectionId::from_usize_unchecked).collect();
    order.sort_by_key(|&i| {
        let s = &out_secs[i.index()];
        let is_code = s.flags & S_ATTR_PURE_INSTRUCTIONS != 0;
        let ty = s.flags & SECTION_TYPE;
        let tls_data = is_thread_data(s);
        let group = if is_code {
            0u32 // code first within __TEXT
        } else if tls_data {
            2 // the thread-local region, kept whole
        } else if s.zerofill {
            3 // zerofill last within a segment
        } else {
            1
        };
        (
            seg_rank(&s.segname),
            group,
            u32::from(ty == S_THREAD_LOCAL_ZEROFILL), // initialised before zerofill
            if incremental && s.sectname == "__objc_selrefs" {
                (selector_anchor.unwrap_or(i.index()), 1u8)
            } else {
                (i.index(), 0)
            },
        )
    });
    order
}

/// The output sections of each segment, in the order of their addresses.
struct Groups {
    text: Vec<OutputSectionId>,
    names: Vec<String>,
    /// Those of each segment in `names`.
    data: Vec<Vec<OutputSectionId>>,
}

/// Group the sections in `order` by segment. Segments that are `asked` for can be empty. An error is a section
/// in a segment that the linker alone writes, which would become a second one of the same name.
fn groups(
    out_secs: &[OutSec],
    order: &[OutputSectionId],
    asked: &[String],
) -> std::result::Result<Groups, OutputSectionId> {
    let mut names: Vec<String> = Vec::new();
    for &i in order {
        let name = &out_secs[i.index()].segname;
        if matches!(name.as_str(), "__LINKEDIT" | "__PAGEZERO") {
            return Err(i);
        }
        if name != "__TEXT" && !names.contains(name) {
            names.push(name.clone());
        }
    }
    for name in asked {
        if !matches!(name.as_str(), "__TEXT" | "__PAGEZERO") && !names.contains(name) {
            names.push(name.clone());
        }
    }
    names.sort_by_key(|name| seg_rank(name));
    let text = of_segment(out_secs, order, "__TEXT");
    let data = names.iter().map(|name| of_segment(out_secs, order, name)).collect();
    Ok(Groups { text, names, data })
}

fn of_segment(out_secs: &[OutSec], order: &[OutputSectionId], name: &str) -> Vec<OutputSectionId> {
    order.iter().copied().filter(|&i| out_secs[i.index()].segname == name).collect()
}

/// Why sections don't fit behind each other.
enum Misfit {
    Exponent,
    Start,
    End,
    Header,
    Next,
    Page,
    Size,
}

impl Misfit {
    fn error(self, segment: &str) -> anyhow::Error {
        match self {
            Self::Exponent => anyhow::anyhow!("Mach-O section alignment exponent is too large"),
            Self::Start => anyhow::anyhow!("Mach-O {segment}-section address overflows while aligning"),
            Self::End => anyhow::anyhow!("Mach-O {segment}-section addresses exceed u64"),
            Self::Header => anyhow::anyhow!("Mach-O image base plus header size exceeds u64"),
            Self::Next => anyhow::anyhow!("Mach-O {segment}-segment address exceeds u64"),
            Self::Page => anyhow::anyhow!("Mach-O {segment}-segment address overflows while aligning"),
            Self::Size => anyhow::anyhow!("Mach-O {segment}-segment size overflows while aligning"),
        }
    }
}

/// Give the sections `members` addresses from `start` on, each aligned and
/// behind the one before. Returns the end of the last one, and of the last one
/// that has bytes in the file.
fn stack(out_secs: &mut [OutSec], members: &[OutputSectionId], start: u64) -> Result<(u64, u64), Misfit> {
    let (mut end, mut filled) = (start, start);
    for &id in members {
        let section = &mut out_secs[id.index()];
        let align = 1u64.checked_shl(section.align_pow2).ok_or(Misfit::Exponent)?;
        let addr = bald_arithmetic::checked_align_up_pow2(end, align).ok_or(Misfit::Start)?;
        end = addr.checked_add(section.extent.allocated()).ok_or(Misfit::End)?;
        section.addr = addr;
        if !section.zerofill {
            filled = end;
        }
    }
    Ok((end, filled))
}

/// A segment's address, its size, and how many bytes of it the file has.
type Span = (u64, u64, u64);

/// Give the sections of the segments after `__TEXT` addresses from `start` on, each segment on a page of its own.
fn place_data(
    out_secs: &mut [OutSec],
    segments: &[Vec<OutputSectionId>],
    start: u64,
    page: u64,
) -> std::result::Result<Vec<Span>, Misfit> {
    let align = |address| bald_arithmetic::checked_align_up_pow2(address, page);
    let mut spans = Vec::with_capacity(segments.len());
    let mut end = start;
    for members in segments {
        let first = align(end).ok_or(Misfit::Page)?;
        let filled;
        (end, filled) = stack(out_secs, members, first)?;
        spans.push((first, align(end - first).ok_or(Misfit::Size)?, filled - first));
    }
    Ok(spans)
}

/// Give all sections addresses: those of `__TEXT` behind the `header` bytes at `base`, and then the other segments.
/// Returns the size of `__TEXT`, and the spans of the others. An error comes with the segment's kind.
fn place(
    out_secs: &mut [OutSec],
    text: &[OutputSectionId],
    data: &[Vec<OutputSectionId>],
    (base, header): (u64, u64),
    page: u64,
) -> std::result::Result<(u64, Vec<Span>), (&'static str, Misfit)> {
    let start = base.checked_add(header).ok_or(("text", Misfit::Header))?;
    let (end, _) = stack(out_secs, text, start).map_err(|misfit| ("text", misfit))?;
    let size = bald_arithmetic::checked_align_up_pow2(end - base, page).ok_or(("text", Misfit::Size))?;
    let next = base.checked_add(size).ok_or(("data", Misfit::Next))?;
    let spans = place_data(out_secs, data, next, page).map_err(|misfit| ("data", misfit))?;
    Ok((size, spans))
}

/// Lay out the output sections and compute the image segment boundaries.
pub fn layout(request: LayoutRequest<'_>) -> Result<ImageLayout> {
    let LayoutRequest { output, options: opts, objects, dylibs, out_secs, arch, page, mode } = request;
    let base = opts.header.base_for(mode, arch);
    let dylib = mode.is_dylib_like();
    let bundle = mode.is_bundle();
    let dynamic_exe = mode.is_dynamic_executable();
    let routed = !opts.header.section_renames.is_empty() || !opts.header.segment_renames.is_empty();
    let data_const = (!routed).then_some((opts.header.data_const, opts.header.data_const_default));
    adjust(out_secs, data_const, opts.sectalign);
    align_threads(out_secs);
    if opts.header.incremental {
        reserve(out_secs, opts.bounded, |section| layout_reserve(section, arch)).map_err(anyhow::Error::msg)?;
    }

    let order = order(out_secs, opts.header.incremental);
    // __DATA_CONST holds what only dyld writes, at load time; it then makes
    // the segment read-only (SG_READ_ONLY below). Membership follows the
    // section's name, which the compiler assigns for exactly this purpose.
    let Groups { text: text_out, names: data_seg_names, data: data_groups } = groups(out_secs, &order, opts.segments)
        .map_err(|i| {
        let OutSec { segname, sectname, .. } = &out_secs[i.index()];
        anyhow::anyhow!("section {segname},{sectname} cannot be placed in the {segname} segment")
    })?;
    let data_out: Vec<OutputSectionId> = data_groups.iter().flatten().copied().collect();

    // __TEXT begins at the image base with the header and load commands at
    // its front, so the commands are sized first to know where code starts.
    let text_segment_size = segment_command_size(arch, text_out.len())?;
    let install_name = opts.install_name.map(|s| s.to_string()).unwrap_or_else(|| output.display().to_string());
    let id_dylib_size = command_string_size::<24>(install_name.len(), "install name")?;
    let unixthread_size = 8
        + 8
        + match arch {
            Arch::Arm64 => ARM_THREAD_STATE64_COUNT,
            Arch::X86_64 => X86_THREAD_STATE64_COUNT,
            Arch::Arm => ARM_THREAD_STATE_COUNT,
        } * 4; // cmd + state header + registers
    const DYLD_PATH: &str = "/usr/lib/dyld";
    let dylinker_size = command_string_size::<12>(DYLD_PATH.len(), "dynamic-linker path")?;
    let load_dylibs_size = dylibs.iter().try_fold(0u32, |total, dylib| {
        let size = command_string_size::<24>(dylib.install_name.len(), "dependency name")?;
        checked_command_sum(total, size, "Mach-O dependency load commands exceed u32")
    })?;
    let data_cmds_size = data_groups.iter().try_fold(0u32, |total, group| {
        checked_command_sum(total, segment_command_size(arch, group.len())?, "Mach-O data-segment commands exceed u32")
    })?;
    let fixed_command_sizes = [
        text_segment_size,              // __TEXT
        data_cmds_size,                 // __DATA_CONST, __DATA
        segment_command_size(arch, 0)?, // __LINKEDIT
        if opts.init_routine {
            if arch.is_64() { bald_macho_core::ROUTINES_64_CMD_SIZE } else { ROUTINES_CMD_SIZE }
        } else {
            0
        },
        if opts.header.encryptable {
            if arch.is_64() { ENCRYPTION_INFO_64_CMD_SIZE } else { ENCRYPTION_INFO_CMD_SIZE }
        } else {
            0
        },
        SYMTAB_CMD_SIZE,
        if opts.header.no_dysymtab { 0 } else { DYSYMTAB_CMD_SIZE },
        if opts.header.no_version_command {
            0
        } else if opts.header.platform_variant.is_some() {
            2 * BUILD_VERSION_CMD_SIZE
        } else {
            match opts.platform_version {
                (platform, minos, _) if version_min_command(platform, minos, matches!(arch, Arch::Arm64)).is_some() => {
                    VERSION_MIN_CMD_SIZE
                }
                _ => BUILD_VERSION_CMD_SIZE,
            }
        },
        if opts.header.no_source_version { 0 } else { bald_macho_core::SOURCE_VERSION_CMD_SIZE },
        if opts.header.no_data_in_code {
            0
        } else {
            LINKEDIT_DATA_CMD_SIZE // LC_DATA_IN_CODE
        },
        if opts.header.no_uuid { 0 } else { UUID_CMD_SIZE },
        if opts.header.no_function_starts {
            0
        } else {
            LINKEDIT_DATA_CMD_SIZE // LC_FUNCTION_STARTS
        },
        if opts.header.no_code_signature {
            0
        } else {
            LINKEDIT_DATA_CMD_SIZE // LC_CODE_SIGNATURE
        },
        match opts.header.umbrella {
            Some(umbrella) if dylib => command_string_size::<12>(umbrella.len(), "umbrella name")?,
            _ => 0,
        },
        (opts.header.string_commands.iter()).try_fold(0u32, |total, (_, string)| {
            let size = command_string_size::<12>(string.len(), "load-command string")?;
            checked_command_sum(total, size, "Mach-O string load commands exceed u32")
        })?,
    ];
    let mut sizeofcmds = fixed_command_sizes
        .into_iter()
        .try_fold(0u32, |total, size| checked_command_sum(total, size, "Mach-O load-command region exceeds u32"))?;
    // arm64e is a cpusubtype of arm64, taken from the inputs; the high byte
    // carries the pointer-auth ABI version and is masked off. Any object
    // settles it: a link mixing arm64 and arm64e is already rejected.
    let arm64e = matches!(arch, Arch::Arm64)
        && opts.header.cpu_subtype.map_or_else(
            || objects.iter().any(|o| o.cpusubtype & 0x00FF_FFFF == CPU_SUBTYPE_ARM64E),
            |subtype| subtype & 0x00FF_FFFF == CPU_SUBTYPE_ARM64E,
        );
    // arm64e's authenticated pointers exist only as chained fixups, which
    // replace LC_DYLD_INFO_ONLY with two linkedit_data_commands.
    let chained = mode.dyld().filter(|_| arch.is_64() && (opts.chained_fixups || arm64e));
    // iOS and tvOS 12 dyld predates LC_DYLD_CHAINED_FIXUPS; ld64 gives such
    // arm64e images threaded binds, which bald does not write.
    if chained.is_some() && arm64e && matches!(opts.platform_version, (2 | 3 | 7 | 8, minos, _) if minos < 13 << 16) {
        anyhow::bail!("arm64e before iOS and tvOS 13 needs threaded binds, which are not supported");
    }
    let dyld_meta_size = if chained.is_some() { 2 * LINKEDIT_DATA_CMD_SIZE } else { DYLD_INFO_CMD_SIZE };
    let rpaths_sz = rpaths_size(opts.rpaths)?;
    let page_zero_size = if opts.header.pagezero_size == Some(0) { 0 } else { segment_command_size(arch, 0)? };
    let mode_command_sizes: &[u32] = if dylib {
        &[dyld_meta_size, load_dylibs_size, rpaths_sz, if bundle { 0 } else { id_dylib_size }]
    } else if dynamic_exe {
        // __PAGEZERO, dyld metadata, LC_LOAD_DYLINKER, LC_MAIN, LC_LOAD_DYLIB×n.
        &[page_zero_size, dyld_meta_size, dylinker_size, MAIN_CMD_SIZE, load_dylibs_size, rpaths_sz]
    } else {
        &[page_zero_size, unixthread_size]
    };
    for &size in mode_command_sizes {
        sizeofcmds = checked_command_sum(sizeofcmds, size, "Mach-O load-command region exceeds u32")?;
    }
    // Room between the load commands and the first section, so
    // install_name_tool can lengthen an install name in place.
    //
    // `-headerpad_max_install_names` asks for enough that EVERY name in the
    // image could become a maximum-length path: MAXPATHLEN per dependent
    // dylib plus the image's own LC_ID_DYLIB.
    const MAXPATHLEN: u64 = 1024;
    let headerpad = {
        // Apple's ld reserves 32 bytes even when nothing asks for it, and in
        // practice up to 8 more per dependent dylib. A later codesign adds its
        // command to an unsigned image. Homebrew lengthens install names of
        // images that Xcode linked without any padding option.
        const DEFAULT_HEADERPAD: u64 = 32;
        const PAD_PER_DYLIB: u64 = 8;
        let explicit = opts.headerpad.unwrap_or_else(|| {
            let signature = if opts.header.no_code_signature { u64::from(LINKEDIT_DATA_CMD_SIZE) } else { 0 };
            DEFAULT_HEADERPAD + signature + PAD_PER_DYLIB * dylibs.len() as u64
        });
        let max = if opts.headerpad_max {
            let names = u64::try_from(dylibs.len())
                .map_err(|e| int_context(e, "Mach-O dependency count exceeds u64"))?
                .checked_add(u64::from(dylib && !bundle))
                .context("Mach-O install-name count exceeds u64")?;
            names.checked_mul(MAXPATHLEN).context("Mach-O maximum install-name padding exceeds u64")?
        } else {
            0
        };
        explicit.max(max)
    };
    let header_and_cmds = arch
        .header_size()
        .checked_add(u64::from(sizeofcmds))
        .and_then(|size| size.checked_add(headerpad))
        .context("Mach-O header and command padding exceed u64")?;

    let header_and_cmds = if opts.header.encryptable {
        checked_align_up(header_and_cmds, page, "encrypted text start")?
    } else {
        header_and_cmds
    };
    let (text_vmsize, seg_spans) = place(out_secs, &text_out, &data_groups, (base, header_and_cmds), page)
        .map_err(|(segment, misfit)| misfit.error(segment))?;
    let text_filesize = text_vmsize; // header+cmds+code all file-backed
    let data_vmaddr = base.checked_add(text_vmsize).context("Mach-O data-segment address exceeds u64")?;
    let data_vmsize = seg_spans
        .iter()
        .try_fold(0u64, |total, span| total.checked_add(span.1).context("Mach-O data-segment sizes exceed u64"))?;

    // File offsets: __TEXT at 0, then each data segment's file content in
    // turn, then __LINKEDIT. Zerofill sections come last in their segment
    // and take no file space, as with ld64 and lld: a segment's file size
    // stops at its last initialised section, dyld zero-fills the rest of its
    // vm size, and the next segment's file data follows directly.
    for &i in &text_out {
        let i = i.index();
        let offset = out_secs[i].addr.checked_sub(base).context("Mach-O text section precedes the image base")?;
        out_secs[i].offset =
            u32::try_from(offset).map_err(|e| int_context(e, "Mach-O text-section file offset exceeds u32"))?;
    }
    let data_fileoff = text_filesize;
    let mut fileoff = data_fileoff;
    let mut data_segs: Vec<SegOut> = Vec::with_capacity(data_groups.len());
    for ((name, members), &(vmaddr, vmsize, filesz)) in data_seg_names.iter().zip(&data_groups).zip(&seg_spans) {
        for &i in members {
            let i = i.index();
            if out_secs[i].zerofill {
                out_secs[i].offset = 0;
                continue;
            }
            let offset = out_secs[i]
                .addr
                .checked_sub(vmaddr)
                .and_then(|offset| fileoff.checked_add(offset))
                .context("Mach-O data-section file offset exceeds u64")?;
            out_secs[i].offset = u32::try_from(offset)
                .map_err(|error| int_context(error, "Mach-O data-section file offset exceeds u32"))?;
        }
        // The CONTENT size, not the vm size: the file backs only the
        // initialised part and dyld zero-fills the rest.
        let filesize = checked_align_up(filesz, page, "data-segment file size")?;
        data_segs.push(SegOut {
            name: name.clone(),
            vmaddr,
            vmsize,
            fileoff,
            filesize,
            maxprot: VM_PROT_READ | VM_PROT_WRITE,
            initprot: VM_PROT_READ | VM_PROT_WRITE,
            // SG_READ_ONLY: dyld applies this segment's fixups and then drops
            // write permission. It stays RW in the load command because the
            // fixups have to land first.
            flags: if name == "__DATA_CONST" { SG_READ_ONLY } else { 0 },
            members: members.clone(),
        });
        fileoff = fileoff.checked_add(filesize).context("Mach-O data-segment file offset exceeds u64")?;
    }
    // First -segprot wins, including __DATA_CONST overrides, as in LLD.
    for (name, mx, ip) in opts.header.segment_protections.iter().rev() {
        for sg in data_segs.iter_mut().filter(|s| &s.name == name) {
            sg.maxprot = *mx;
            sg.initprot = *ip;
        }
    }
    validate_output_segment_capacity(dylib, data_segs.len())?;

    // __LINKEDIT follows the last file-backed data. The file padding up to
    // each segment's page-aligned file size is zero, so the part of a page
    // that zerofill shares with initialised data maps as zeros.
    let linkedit_fileoff = fileoff;
    Ok(ImageLayout {
        text_out,
        data_out,
        install_name,
        sizeofcmds,
        arm64e,
        chained,
        text_vmsize,
        text_filesize,
        data_vmaddr,
        data_vmsize,
        data_fileoff,
        data_segs,
        linkedit_fileoff,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text_section(size: u64) -> OutSec {
        OutSec {
            segname: "__TEXT".into(),
            sectname: "__text".into(),
            flags: S_ATTR_PURE_INSTRUCTIONS,
            align_pow2: 0,
            extent: size.into(),
            addr: 0,
            offset: 0,
            zerofill: false,
            reserved1: 0,
            reserved2: 0,
            parts: Vec::new(),
        }
    }

    #[test]
    fn incremental_text_reserve_tapers_at_branch_reach_only_on_arm64() {
        use bald_macho_core::incremental_reserve;
        use bald_macho_types::ARM64_BRANCH_SPAN;
        let mut text = text_section(32 << 20);
        // One atom fills the section, and wants room to move whole.
        text.parts.push((bald_macho_ids::AtomId::from_indices_unchecked(0, 0), 0));
        assert_eq!(layout_reserve(&text, Arch::Arm64), incremental_reserve(&text));
        let mut previous = 0;
        for size in ARM64_BRANCH_SPAN - 32..=ARM64_BRANCH_SPAN + 32 {
            text.extent = size.into();
            let total = size + layout_reserve(&text, Arch::Arm64);
            assert!(total >= previous);
            previous = total;
            assert_eq!(layout_reserve(&text, Arch::X86_64), incremental_reserve(&text));
        }
        text.extent = (160_u64 << 20).into();
        assert_eq!(layout_reserve(&text, Arch::Arm64), 30 << 20);
        text.parts.clear();
        assert_eq!(layout_reserve(&text, Arch::Arm64), 10 << 20);
        text.sectname = "__other".into();
        assert_eq!(layout_reserve(&text, Arch::Arm64), incremental_reserve(&text));
    }

    static HEADER: bald_par::Lazy<bald_macho_core::HeaderOptions<'static>> =
        bald_par::Lazy::new(bald_macho_core::HeaderOptions::default);

    fn request<'a>(out_secs: &'a mut [OutSec], headerpad: Option<u64>) -> LayoutRequest<'a> {
        LayoutRequest {
            output: Path::new("a.out"),
            options: LayoutOptions {
                sectalign: &[],
                install_name: None,
                chained_fixups: false,
                init_routine: false,
                rpaths: &[],
                headerpad,
                headerpad_max: false,
                header: &HEADER,
                segments: &[],
                bounded: &[],
                platform_version: (1, 0x000b_0000, 0),
            },
            objects: &[],
            dylibs: &[],
            out_secs,
            arch: Arch::Arm64,
            page: 0x4000,
            mode: OutputMode::StaticExecutable,
        }
    }

    #[test]
    fn rejects_overflowing_header_padding() {
        let error = layout(request(&mut [], Some(u64::MAX))).err().unwrap();
        assert!(error.to_string().contains("header and command padding"), "{error}");
    }

    #[test]
    fn rejects_pagezero_that_wraps_following_segments() {
        // Signed hexadecimal sizes can describe the final virtual page.
        // LLD wraps __LINKEDIT to zero here; keep our checked layout contract.
        for (arch, page) in [(Arch::X86_64, 0x1000), (Arch::Arm64, 0x4000)] {
            let header = bald_macho_core::HeaderOptions { pagezero_size: Some(!(page - 1)), ..Default::default() };
            let mut sections = [text_section(1)];
            let mut request = request(&mut sections, None);
            request.options.header = &header;
            request.arch = arch;
            request.page = page;
            let error = layout(request).err().unwrap();
            assert!(error.to_string().contains("exceeds u64"), "{error}");
        }
    }

    #[test]
    fn rejects_overflowing_section_addresses() {
        let mut sections = [text_section(u64::MAX)];
        let error = layout(request(&mut sections, None)).err().unwrap();
        assert!(error.to_string().contains("addresses exceed u64"), "{error}");
    }

    #[test]
    fn rejects_section_offsets_that_do_not_fit_macho() {
        let mut sections = [text_section(1)];
        let error = layout(request(&mut sections, Some(u64::from(u32::MAX)))).err().unwrap();
        assert!(error.to_string().contains("file offset exceeds u32"), "{error}");
    }

    #[test]
    fn compact_segment_id_limit_is_fallible() {
        validate_output_segment_capacity(true, u8::MAX as usize).unwrap();
        assert!(validate_output_segment_capacity(true, u8::MAX as usize + 1).is_err());
        assert!(validate_output_segment_capacity(false, u8::MAX as usize).is_err());
    }
}
