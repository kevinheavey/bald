//! Built-in ELF layout helpers and positional snapshots.
pub mod cycle;
pub mod gaps;
pub mod unpaged;
use bald_layout_builtin_segments::BuiltinLayout;
use bald_layout_placement::Segment;
/// Reborrows every destination of `input`, so the caller keeps it after a
/// layout that consumes the copy.
fn reborrow<'b, 'opts>(input: &'b mut BuiltinLayout<'_, 'opts>) -> BuiltinLayout<'b, 'opts> {
    BuiltinLayout {
        outsecs: input.outsecs,
        segments: input.segments,
        base: input.base,
        vaddr: input.vaddr,
        off: input.off,
        relro_start: input.relro_start,
        relro_end: input.relro_end,
        ..*input
    }
}
/// Decide whether the built-in layout needs a separate header LOAD and
/// count its ordinary LOADs before the caller adds its other program headers.
#[inline(always)]
pub fn load_headers(
    segments: &[Segment],
    outsecs: &[bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    header_policy: (&[(String, u64)], &bald_layout_control::LayoutControl, bool, bool),
    (arch, magic, headerless, lld): (bald_elf_types::Arch, bald_args_elf::Magic, bool, bool),
    base: u64,
    page: u64,
) -> (bool, u64) {
    let (_, control, _, default_layout) = header_policy;
    let map_headers = magic == bald_args_elf::Magic::Normal && !headerless;
    let apart = map_headers
        && control.headers_off_code(arch)
        && bald_layout_builtin_segments::headers_apart(segments, outsecs, order, header_policy, base, page);
    let loads = if !lld && default_layout {
        bald_layout_segments::mapped_load_count(segments, outsecs, order, map_headers && !apart)
    } else {
        segments.len()
    };
    (apart, loads as u64)
}

/// Cold policy for freezing the default-owned prefix before positional replay.
#[derive(Clone, Copy)]
pub struct SnapshotOptions<'a> {
    pub gnu_insert: Option<&'a bald_script_sections::Sections>,
    pub lld: bool,
    pub arch: bald_elf_types::Arch,
    pub control: &'a bald_layout_control::LayoutControl,
    pub section_start: &'a [(String, u64)],
    pub magic: bald_args_elf::Magic,
    pub rosegment: bool,
    pub execute_only: bool,
    pub now: bool,
    pub headerless: bool,
    pub relro: bool,
    pub dynamic: bool,
    pub base: u64,
    pub page: u64,
    pub extra_phdrs: u64,
    pub relro_phdr: bool,
    pub minimum_headers: u64,
}
/// Ordinary header and RELRO bounds, available to the positional convergence.
pub struct AddressSnapshot {
    pub headers_size: u64,
    pub relro: Option<(u64, u64)>,
}

/// Whether ld's RELRO segment would hold any part of these sections.
pub fn has_ld_relro(outsecs: &[bald_layout_merge_types::OutputSection], now: bool) -> bool {
    outsecs.iter().any(|section| {
        section.flags & bald_elf_types::SHF_ALLOC != 0
            && section.size != 0
            && (bald_layout_builtin_segments::in_ld_relro(section, now)
                || matches!(&section.name[..], b".eh_frame" | b".gcc_except_table" | b".exception_ranges"))
    })
}
/// Fill section VMAs using the existing builtin policy, without touching inputs.
/// The caller invokes this only for real addressed appended outputs and no MEMORY.
#[cold]
#[inline(never)]
pub fn positional_snapshot(
    diagnostics: &bald_args_diagnostics::Diagnostics,
    outsecs: &mut [bald_layout_merge_types::OutputSection],
    order: &[bald_layout_merge_types::OutputSectionId],
    options: SnapshotOptions<'_>,
) -> anyhow::Result<AddressSnapshot> {
    use bald_layout_control::SeparateCode;
    use bald_layout_placement::{ehdr_size, phdr_size};
    let SnapshotOptions {
        gnu_insert,
        lld,
        arch,
        control,
        section_start,
        magic,
        rosegment,
        execute_only,
        now,
        headerless,
        relro,
        dynamic,
        mut base,
        page,
        extra_phdrs,
        relro_phdr,
        minimum_headers,
    } = options;
    let (mut segments, _) = bald_layout_segments::build_load_segments(
        diagnostics,
        outsecs,
        order,
        (magic, arch, headerless),
        rosegment,
        page,
        section_start,
        (execute_only, lld, control.xosegment),
        (false, gnu_insert, true, base),
    );
    let (apart, loads) = load_headers(
        &segments,
        outsecs,
        order,
        (section_start, control, rosegment, true),
        (arch, magic, headerless, lld),
        base,
        page,
    );
    let relro_enabled = relro && (dynamic || !headerless);
    let ordinary_relro = relro_enabled
        && order.iter().any(|id| {
            let section = &outsecs[*id];
            section.flags & bald_elf_types::SHF_ALLOC != 0
                && section.size != 0
                && bald_layout_builtin_step::relro::in_relro_for(section, now, control.ld_lld)
        });
    let count = loads + extra_phdrs - u64::from(relro_phdr) + u64::from(ordinary_relro) + u64::from(apart);
    bald_layout_segments::validate_elf_program_header_count(count)?;
    let headers_size = (ehdr_size(arch) + count * phdr_size(arch)).max(minimum_headers);
    let (mut vaddr, mut off) = if headerless {
        (base, bald_arithmetic::align_up_pow2(headers_size, page))
    } else {
        (
            base.checked_add(headers_size)
                .ok_or_else(|| anyhow::anyhow!("image base plus ELF headers overflows the address space"))?,
            headers_size,
        )
    };
    let ld_relro = headerless && relro && has_ld_relro(outsecs, now);
    let separate = match (headerless, control.separate_code) {
        (_, None) if !lld && !execute_only && arch.is_x86_family() => SeparateCode::Code,
        (true, None) if arch.is_x86_family() => SeparateCode::Code,
        (true, None) => SeparateCode::Off,
        _ => control.builtin_separate_code(arch, execute_only),
    };
    let (mut relro_start, mut relro_end) = (None, 0);
    bald_layout_builtin_segments::layout(BuiltinLayout {
        outsecs,
        order,
        segments: &mut segments,
        section_start,
        control,
        arch,
        magic,
        now,
        got_plt_header: arch.got_plt_reserved() * arch.got_entry_size(),
        script_addresses: None,
        scriptless: true,
        base: &mut base,
        page,
        bss_word: if control.ld_lld {
            0
        } else if arch.is_32bit() {
            4
        } else {
            8
        },
        relro_enabled,
        headerless,
        separate,
        headers_apart: apart,
        ld_relro,
        gnu_insert,
        vaddr: &mut vaddr,
        off: &mut off,
        relro_start: &mut relro_start,
        relro_end: &mut relro_end,
        relro_pin: None,
    })?;
    Ok(AddressSnapshot {
        headers_size,
        relro: relro_start.filter(|&start| start < relro_end).map(|start| (start, relro_end)),
    })
}
