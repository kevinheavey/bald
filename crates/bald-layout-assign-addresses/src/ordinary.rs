//! Links that `bald_layout_default_addresses` lays out.
use super::{AddressInputs, AssignedAddresses};
use anyhow::Result;
use bald_args_elf::Magic;
use bald_elf_types::PF_W;
use bald_layout_assign_state::PreparedScript;
use bald_layout_control::SeparateCode;
use bald_layout_default_addresses::{Link, Options, Overflow, assign};
use bald_layout_merge_types::OutputSection;
use bald_layout_placement::Segment;
use bald_layout_script_types::ScriptWrite;

/// The addresses of a link that the default layout is for. A `planned` link has a script that placed its sections.
pub fn route(
    inputs: &AddressInputs<'_, '_, '_>,
    planned: bool,
    outsecs: &mut [OutputSection],
    segments: &mut Vec<Segment>,
    script_writes: &mut Vec<ScriptWrite>,
) -> Option<Result<AssignedAddresses>> {
    if planned {
        return None;
    }
    let options = options(inputs, segments, outsecs)?;
    Some(addresses(inputs, &options, outsecs, std::mem::take(segments), std::mem::take(script_writes)))
}

/// What the default layout needs to know, if it is the one for this link.
fn options(inputs: &AddressInputs<'_, '_, '_>, segments: &[Segment], outsecs: &[OutputSection]) -> Option<Options> {
    let &AddressInputs { control, arch, page, now, relro_enabled, .. } = inputs;
    let ordinary = inputs.script.is_none()
        && inputs.section_start.is_empty()
        && control.rodata_segment.is_none()
        && control.ldata_segment.is_none()
        && !control.ld_lld
        && !inputs.headerless
        && !inputs.ld_relro
        && inputs.magic == Magic::Normal
        && inputs.separate != SeparateCode::Off
        && segments.first().is_some_and(|first| first.flags & PF_W == 0);
    if !ordinary {
        return None;
    }
    let link = Link {
        base: inputs.base,
        headers: inputs.headers_size,
        page,
        relro_page: control.relro_page(arch, page),
        separate: inputs.separate,
        relro: relro_enabled,
        now,
        reserved: arch.got_plt_reserved() * arch.got_entry_size(),
        word: arch.word_size(),
        apart: inputs.headers_apart,
    };
    bald_layout_default_addresses::options(&link, outsecs)
}

fn addresses(
    inputs: &AddressInputs<'_, '_, '_>,
    options: &Options,
    outsecs: &mut [OutputSection],
    segments: Vec<Segment>,
    script_writes: Vec<ScriptWrite>,
) -> Result<AssignedAddresses> {
    let placed = assign(outsecs, inputs.order, segments, options).map_err(|overflow| match overflow {
        Overflow::Headers => bald_error::invalid_invocation("image base plus ELF headers overflows the address space"),
        Overflow::Memory(overflow) => bald_layout_builtin_segments::overflow_error(&overflow, outsecs),
        Overflow::File(id, end) => bald_layout_unloaded::overflow(&outsecs[id], end),
    })?;
    Ok(AssignedAddresses {
        headers_addr: (placed.base != inputs.base).then_some(placed.base),
        adjusted_phnum: None,
        unused_phdrs: 0,
        order: None,
        segments: placed.segments,
        vaddr: placed.memory,
        file_data_end: placed.file,
        block_bases: Default::default(),
        script: PreparedScript { script_writes, ..PreparedScript::default() },
        script_syms: Default::default(),
        script_sym_sections: Default::default(),
        relro_addr: placed.relro.address,
        relro_offset: placed.relro.offset,
        relro_size: placed.relro.size,
    })
}
