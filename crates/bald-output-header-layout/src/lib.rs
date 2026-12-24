use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynamicState, Layout};
use bald_output_program_headers::{DynamicHeaderSections, ElfHeaderLayout, RelroSegment};

pub fn of<'a>(layout: &'a Layout<'_>) -> ElfHeaderLayout<'a> {
    ElfHeaderLayout {
        paged: layout.image.paged,
        arch: layout.target.arch,
        output_machine: layout.target.output_machine,
        osabi: layout.target.osabi,
        abi_version: layout.target.abi_version,
        lld: layout.target.lld,
        pie: layout.image.pie,
        gnu_pie_executable: layout.image.pie && !layout.dynamic.shared && !layout.target.lld,
        entry_addr: layout.image.entry_addr,
        e_flags: layout.target.e_flags,
        phnum: layout.image.phnum,
        spare_program_headers: layout.image.spare_program_headers,
        script_phdrs: layout.script.script_phdrs.as_deref(),
        dynamic: dynamic(layout),
        base: layout.image.base,
        outsecs: &layout.sections.outsecs,
        segments: &layout.image.segments,
        load_align: layout.image.load_align,
        phdr: layout.image.phdr,
        relro: relro(&layout.dynamic),
        gnu_property_sec: gnu_property(
            layout.metadata.gnu_property.is_some(),
            &layout.sections.order,
            &layout.sections.outsecs,
        ),
        note_segments: &layout.image.note_segs,
        eh_hdr_sec: layout.synthetic.eh_hdr_sec,
        sframe_sec: sframe(layout),
        tls: layout.synthetic.tls,
        stack_exec: layout.image.stack_exec,
        s390_pgste: layout.image.s390_pgste,
        gnu_stack: layout.image.gnu_stack,
        openbsd_nobtcfi: layout.image.openbsd_nobtcfi,
        openbsd_wxneeded: layout.image.openbsd_wxneeded,
    }
}

/// The sections that PT_INTERP and PT_DYNAMIC name.
fn dynamic(layout: &Layout<'_>) -> Option<DynamicHeaderSections> {
    let interp = layout.synthetic.interp_phdr;
    match &layout.dynamic.info {
        Some(info) => {
            let section = info.layout.dynamic_sec;
            let dynamic = if layout.sections.outsecs[section.index()].size > 0 { Some(section) } else { None };
            Some(DynamicHeaderSections { interp, dynamic })
        }
        None if interp.is_some() => Some(DynamicHeaderSections { interp, dynamic: None }),
        None => None,
    }
}

fn relro(state: &DynamicState) -> Option<RelroSegment> {
    if state.relro_size == 0 {
        return None;
    }
    Some(RelroSegment { offset: state.relro_offset, addr: state.relro_addr, size: state.relro_size })
}

/// The loaded section with the properties, if the link merged any.
fn gnu_property(merged: bool, order: &[OutputSectionId], outsecs: &[OutputSection]) -> Option<OutputSectionId> {
    if !merged {
        return None;
    }
    let mut at = 0;
    while at < order.len() {
        let output = &outsecs[order[at].index()];
        if output.flags & bald_elf_types::SHF_ALLOC != 0 && *output.name == *b".note.gnu.property" {
            return Some(order[at]);
        }
        at += 1;
    }
    None
}

#[expect(clippy::manual_map, reason = "a closure would need a proof of its own")]
fn sframe(layout: &Layout<'_>) -> Option<OutputSectionId> {
    match &layout.metadata.sframe {
        Some(sframe) => Some(sframe.section),
        None => None,
    }
}
