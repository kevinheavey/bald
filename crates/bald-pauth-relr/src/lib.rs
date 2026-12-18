//! Address-dependent AUTH RELR planning and joined output edits.
#![cfg_attr(all(test, kani), feature(allocator_api, vec_push_within_capacity))]

use anyhow::Result;
use bald_aarch64_auth_relr::{Hints, State};
use bald_aarch64_pauth::SHT_AARCH64_AUTH_RELR;
use bald_aarch64_pauth_got::{DynamicGot, write_dynamic};
use bald_address_domains::FileOffset;
use bald_elf_abi::Rela;
use bald_elf_types::SHF_ALLOC;
use bald_input_types::FileRef;
use bald_layout_script_types::OutSecs;
use bald_layout_types::{DynInfo, Layout};
use bald_pauth_data::{Binding, Record, View};
use bald_resolve_types::Resolution;
use bald_script_claim::Claim;
use bald_script_sections::{Place, Sections};

const NAME: &[u8] = b".relr.auth.dyn";

/// The initial pass keeps every authenticated relocation in RELA. Only the
/// address-settlement loop can know which final addends fit its 32-bit field.
pub fn configure(
    outputs: &mut OutSecs,
    dynamic: &mut DynInfo,
    script: Option<&Sections>,
    enabled: bool,
    hints: Hints,
) -> Result<()> {
    if !enabled || script.is_some_and(|script| script.claim_linker_made(NAME) == Some(Place::Discard)) {
        return Ok(());
    }
    if hints.packed != 0 {
        let rela = dynamic
            .layout
            .rela_dyn_sec
            .ok_or_else(|| bald_error::implementation::missing("AUTH RELR has no RELA source table"))?;
        outputs.secs[rela].size = remaining_rela(outputs.secs[rela].size, hints.packed)?;
        if outputs.secs[rela].size == 0 {
            dynamic.layout.rela_dyn_sec = None;
        }
        if dynamic.layout.android_reloc_count != 0 {
            dynamic.layout.android_reloc_count = dynamic
                .layout
                .android_reloc_count
                .checked_sub(hints.packed)
                .ok_or_else(|| bald_error::implementation::missing("AUTH RELR exceeds packed relocation count"))?;
        }
    }
    let state = State::reserve(hints, |bytes| {
        let section = outputs.get_sec(NAME, SHF_ALLOC, SHT_AARCH64_AUTH_RELR);
        outputs.secs[section].sh_type = SHT_AARCH64_AUTH_RELR;
        outputs.secs[section].size = bytes;
        outputs.secs[section].set_generated_alignment(8);
        dynamic.layout.dyn_count += 3;
        outputs.secs[dynamic.layout.dynamic_sec].size += 3 * 16;
        section
    });
    dynamic.layout.auth_relr = Some(Box::new(state));
    Ok(())
}

fn remaining_rela(size: u64, packed: u64) -> Result<u64> {
    let removed =
        packed.checked_mul(24).ok_or_else(|| bald_error::implementation::missing("AUTH RELR count overflows"))?;
    size.checked_sub(removed)
        .ok_or_else(|| bald_error::implementation::literal("AUTH RELR exceeds the RELA source table"))
}

pub struct Plan {
    pub words: Vec<u64>,
    pub packed: u64,
}

fn data_view<'a, 'link>(
    files: &'a [FileRef<'link>],
    resolution: &'a Resolution<'link>,
    layout: &'a Layout<'link>,
    dynamic: &'a DynInfo,
) -> View<'a, 'link> {
    View {
        lld: layout.target.lld,
        ifuncs: (&layout.synthetic.iplt, &layout.synthetic.iplt_resolvers),
        binding: Binding {
            files,
            resolution,
            global_flags: &layout.relocations.global_flags,
            preemptible: &dynamic.metadata.preemptible,
        },
        outsecs: &layout.sections.outsecs,
        placements: &layout.sections.placements,
        values: &layout.symbols.values,
        merge: &layout.sections.merge,
        deletions: &layout.relocations.deletions,
    }
}

fn got_view<'a, 'link>(files: &'a [FileRef<'link>], layout: &'a Layout<'link>) -> DynamicGot<'a, 'link> {
    DynamicGot {
        outsecs: &layout.sections.outsecs,
        placements: &layout.sections.placements,
        deletions: &layout.relocations.deletions,
        got: &layout.synthetic.got,
        got_sec: layout.synthetic.got_sec,
        files,
        global_flags: &layout.relocations.global_flags,
        values: &layout.symbols.values,
        iplt: &layout.synthetic.iplt,
        iplt_resolvers: &layout.synthetic.iplt_resolvers,
        got_addr: layout.synthetic.got_sec.map_or(0, |id| layout.sections.outsecs[id].addr),
    }
}

/// Both planning and patching must visit the same cold records. The GOT
/// schema comes from the joined output, data schemas from the input.
#[derive(Clone, Copy)]
enum Site {
    Data(Record),
    Got { record: Rela, backed: bool },
}

impl Site {
    fn address(self) -> Option<u64> {
        match self {
            Self::Data(record) => record.packable().then_some(record.address),
            Self::Got { record, backed } => bald_aarch64_pauth_got::packed(backed, record).then_some(record.r_offset),
        }
    }
}

fn visit<'link>(
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
    dynamic: &DynInfo,
    mut emit: impl FnMut(Site) -> Result<()>,
) -> Result<()> {
    if let Some(sites) = &layout.relocations.auth_data_sites {
        data_view(files, resolution, layout, dynamic).visit(sites, |record| emit(Site::Data(record)))?;
    }
    let got = got_view(files, layout);
    let backed = got.file_backed();
    write_dynamic::<false>(resolution, got, &dynamic.metadata.dynsym_map, |record| emit(Site::Got { record, backed }))
}

struct Addresses(Vec<u64>);

impl Addresses {
    fn push(&mut self, site: Site) -> Result<()> {
        if let Some(address) = site.address() {
            self.0.push(address);
        }
        Ok(())
    }
}

fn collect(fallback: bool, gather: impl FnOnce(&mut Addresses) -> Result<()>) -> Result<Plan> {
    if fallback {
        return Ok(Plan { words: Vec::new(), packed: 0 });
    }
    let mut addresses = Addresses(Vec::new());
    gather(&mut addresses)?;
    let packed = addresses.0.len() as u64;
    Ok(Plan { words: bald_elf_relr::encode_auth(&mut addresses.0), packed })
}

/// Walk only the cold authenticated indices; ordinary relocation sites never
/// enter this pass. The count includes duplicate records, the encoding does not.
pub fn plan<'link>(
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
) -> Result<Option<Plan>> {
    let Some(dynamic) = layout.dynamic.info.as_ref().filter(|d| d.layout.auth_relr.is_some()) else {
        return Ok(None);
    };
    let fallback = dynamic.layout.auth_relr.as_ref().unwrap().fallback;
    collect(fallback, |sites| visit(files, resolution, layout, dynamic, |site| sites.push(site))).map(Some)
}

fn write_word(output: &mut [u8], at: u64, value: u64, big: bool) -> Result<()> {
    let at = usize::try_from(at)?;
    let end = at.checked_add(8).ok_or_else(|| bald_error::implementation::missing("AUTH output word overflows"))?;
    let bytes = output
        .get_mut(at..end)
        .ok_or_else(|| bald_error::implementation::missing("AUTH output word exceeds the image"))?;
    bytes.copy_from_slice(&if big { value.to_be_bytes() } else { value.to_le_bytes() });
    Ok(())
}

fn write_table(output: &mut [u8], offset: FileOffset, size: u64, words: &[u64], big: bool) -> Result<()> {
    let slots = size / 8;
    if words.len() as u64 > slots {
        return Err(bald_error::implementation::literal("AUTH RELR exceeds its section"));
    }
    if slots == 0 {
        return Ok(());
    }
    let end = offset
        .checked_add(slots * 8)
        .ok_or_else(|| bald_error::implementation::missing("AUTH output word overflows"))?;
    let table = output
        .get_mut(usize::try_from(offset)?..usize::try_from(end)?)
        .ok_or_else(|| bald_error::implementation::missing("AUTH output word exceeds the image"))?;
    for (index, slot) in table.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let word = words.get(index).copied().unwrap_or(1);
        slot.copy_from_slice(&if big { word.to_be_bytes() } else { word.to_le_bytes() });
    }
    Ok(())
}

fn patch(output: &mut [u8], site: Site, got_offset: impl FnOnce(u64) -> Result<u64>, big: bool) -> Result<bool> {
    let Some(address) = site.address() else { return Ok(false) };
    let (at, encoded, addend) = match site {
        Site::Data(record) => (record.file_offset, record.encoded, record.addend),
        Site::Got { record, .. } => {
            let at = got_offset(address)?;
            let bytes: [u8; 8] = output
                .get(at as usize..at as usize + 8)
                .ok_or_else(|| bald_error::implementation::missing("AUTH GOT exceeds the image"))?
                .try_into()?;
            let encoded = if big { u64::from_be_bytes(bytes) } else { u64::from_le_bytes(bytes) };
            (at, encoded, record.r_addend as u64)
        }
    };
    write_word(output, at, (encoded & 0xffff_ffff_0000_0000) | u64::from(addend as u32), big)?;
    Ok(true)
}

/// Run after both content and synthetic writes join, before build-id hashing.
/// This avoids racing the copy of data places with dynamic-table emission.
pub fn patch_and_write<'link>(
    output: &mut [u8],
    files: &[FileRef<'link>],
    resolution: &Resolution<'link>,
    layout: &Layout<'link>,
) -> Result<()> {
    let Some(dynamic) = layout.dynamic.info.as_ref() else {
        return Ok(());
    };
    let Some(state) = dynamic.layout.auth_relr.as_ref() else {
        return Ok(());
    };
    let Some(section) = state.section else {
        return Ok(());
    };
    let big = layout.target.arch.big_endian();
    let section = &layout.sections.outsecs[section];
    let words = state.words.as_ref().ok_or_else(|| bald_error::implementation::missing("AUTH RELR was not settled"))?;
    write_table(output, section.offset, section.size, words, big)?;
    if state.fallback {
        return Ok(());
    }
    let mut patched = 0u64;
    let got_offset = |address: u64| {
        let got_section = &layout.sections.outsecs
            [layout.synthetic.got_sec.ok_or_else(|| bald_error::implementation::missing("AUTH GOT absent"))?];
        Ok(got_section.offset.get() + (address - got_section.addr))
    };
    visit(files, resolution, layout, dynamic, |site| {
        patched += u64::from(patch(output, site, got_offset, big)?);
        Ok(())
    })?;
    if patched != state.packed {
        return Err(bald_error::implementation::literal("AUTH RELR partition changed after layout"));
    }
    Ok(())
}

#[cfg(test)]
mod partition;
