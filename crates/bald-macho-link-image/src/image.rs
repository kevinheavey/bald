use anyhow::Result;
use anyhow::{Context, bail};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_error::implementation::integer_context as int_context;
use bald_macho_core::{Arch, Def, Imports, OutSec};
use bald_macho_input::MachoObject;
use bald_macho_link_synthetics::common::Symbol as CommonSymbol;
use bald_macho_reloc_target::final_addr;
use bald_macho_stubs::{
    write_objc_stub, write_objc_stub_arm, write_objc_stub_small, write_objc_stub_x86_64, write_stub,
};
use rustc_hash::FxHashMap;

use crate::addresses::ResolvedAddresses;
use bald_arithmetic::align_up_pow2 as align_up;
use bald_macho_core::MachoPlacements;
use bald_macho_ids::{AtomId, DylibOrdinal, InputSymbolId, OutputSectionId, TlvpSlotId};
use bald_macho_link_synthetics::{ObjcEncoding, SyntheticSections};
use bald_macho_names::{NameId, NameTable, diagnostic_symbol};

pub struct ImageRequest<'a> {
    pub options: ImageOptions<'a>,
    pub link: ImageLink<'a>,
    pub synthetics: ImageSynthetics<'a>,
    pub out_secs: Vec<OutSec>,
    pub addresses: ResolvedAddresses<'a>,
    /// The output file, to build the image in.
    pub early_output: Option<&'a bald_macho_output_early::EarlyOutput<'a>>,
}

pub struct ImageOptions<'a> {
    pub arch: Arch,
    pub page: u64,
    pub init: Option<&'a str>,
    pub demangle: bool,
    pub sectcreate: &'a [(String, String, Vec<u8>)],
    pub stub_size: usize,
    pub linkedit_fileoff: u64,
    pub flat_ok: bool,
}

pub struct ImageLink<'a> {
    pub objects: &'a [MachoObject<'a>],
    pub placements: &'a MachoPlacements,
    pub names: &'a NameTable<'a>,
    pub globals: &'a bald_macho_names::map::NameMap<Def>,
    pub import_ordinal: &'a FxHashMap<NameId, DylibOrdinal>,
}

pub struct ImageSynthetics<'a> {
    pub synthetic: &'a SyntheticSections,
    pub stub_names: &'a [NameId],
    pub objc_stub_names: &'a [NameId],
    pub objc_msg_send: Option<NameId>,
    pub got_names: &'a [NameId],
    pub local_got: &'a bald_macho_link_synthetics::LocalGot,
}

pub struct BuiltImage {
    // Input sections with relocations are initialized by finish's relocation
    // jobs; only relocation-free inputs and synthetic data are populated here.
    pub output: bald_macho_output_early::ImageBytes,
    pub out_secs: Vec<OutSec>,
    pub imports: Imports,
    pub common_symbols: Vec<CommonSymbol>,
    pub section_order: Vec<OutputSectionId>,
    pub entry: u64,
    pub init_routine: Option<u64>,
    pub local_got_rebases: Vec<u64>,
    pub tlvp_rebases: Vec<(u64, u64)>,
    pub tlvp_imports: Vec<(TlvpSlotId, NameId)>,
}

struct LinkView<'a> {
    arch: Arch,
    names: &'a NameTable<'a>,
    globals: &'a bald_macho_names::map::NameMap<Def>,
    placements: &'a MachoPlacements,
    objects: &'a [MachoObject<'a>],
    out_secs: &'a [OutSec],
}

impl LinkView<'_> {
    fn address(&self, definition: Def) -> u64 {
        final_addr(self.out_secs, self.placements, self.objects, definition)
    }

    /// What a slot holds the address of: a non-external symbol's own
    /// definition, else the name's resolved one, else the referencing
    /// object's.
    fn definition(&self, name: NameId, local: Option<Def>, owner: Option<InputSymbolId>) -> Option<Def> {
        if owner.is_some() {
            return local;
        }
        self.globals.get(&name).copied().or(local)
    }
}

pub fn build(par: &bald_par::Par, request: ImageRequest<'_>) -> Result<BuiltImage> {
    let ImageRequest {
        options: ImageOptions { arch, page, init, demangle, sectcreate, stub_size, linkedit_fileoff, flat_ok },
        link: ImageLink { objects, placements, names, globals, import_ordinal },
        synthetics: ImageSynthetics { synthetic, stub_names, objc_stub_names, objc_msg_send, got_names, local_got },
        out_secs,
        addresses,
        early_output,
    } = request;
    // Parsing proved every input section's bytes lie in its file, so the
    // image is bounded by its inputs and synthetic tables. Its only hard
    // limit is the 32-bit file offset: large but valid images (a debug
    // browser framework, an incremental image with its reserves) may well
    // exceed any smaller "sanity" cap.
    u32::try_from(linkedit_fileoff).map_err(|e| int_context(e, "Mach-O __LINKEDIT offset exceeds u32"))?;
    let length = align_up(linkedit_fileoff, page) as usize;
    let mut output = match early_output {
        Some(early) => early.image(length),
        None => bald_macho_output_early::ImageBytes::Heap(vec![0; length]),
    };
    copy_sections(par, &mut output, objects, &out_secs);
    for (&(section, relative), (_, _, data)) in synthetic.sectcreate.iter().zip(sectcreate) {
        let section = &out_secs[section.index()];
        if section.zerofill {
            continue;
        }
        let offset = usize::try_from(
            u64::from(section.offset).checked_add(relative).context("created-section offset exceeds u64")?,
        )?;
        let end = offset.checked_add(data.len()).context("created-section size exceeds usize")?;
        output.get_mut(offset..end).context("created-section bytes exceed output")?.copy_from_slice(data);
    }
    let linked = LinkView { arch, names, globals, placements, objects, out_secs: &out_secs };
    let init_routine = init_address(init, demangle, &linked)?;
    write_stubs(
        &mut output,
        arch,
        (synthetic.stubs, addresses.stubs),
        stub_size,
        stub_names,
        &addresses.imports,
        &out_secs,
    )?;
    if let Some((id, targets)) = &synthetic.thumb_tails {
        let section = &out_secs[id.index()];
        let imports = &addresses.imports;
        for name in targets {
            let stub = imports
                .objc_stub
                .get(name)
                .or_else(|| imports.stub.get(name))
                .context("missing ARM stub for Thumb tail jump")?;
            let address = imports.thumb_tails[name];
            let code =
                bald_macho_arm::thumb_tail_entry(address, *stub).context("Thumb tail veneer cannot reach ARM stub")?;
            let offset = section.offset as usize + (address - section.addr) as usize;
            output[offset..offset + code.len()].copy_from_slice(&code);
        }
    }
    let mut local_got_rebases = write_objc(
        &mut output,
        synthetic,
        objc_stub_names,
        objc_msg_send,
        names,
        &addresses.imports,
        &out_secs,
        &linked,
    )?;
    write_local_got(
        &mut output,
        synthetic.got,
        got_names.len(),
        local_got,
        addresses.local_got,
        &linked,
        &mut local_got_rebases,
    );
    let TlvpFixups { rebases: tlvp_rebases, imports: tlvp_imports } = write_tlvp(
        &mut output,
        (synthetic.tlvp, addresses.tlvp),
        addresses.tlvp_slots,
        (import_ordinal, flat_ok, demangle),
        &linked,
    )?;
    Ok(BuiltImage {
        output,
        out_secs,
        imports: addresses.imports,
        common_symbols: addresses.common_symbols,
        section_order: addresses.section_order,
        entry: addresses.entry,
        init_routine,
        local_got_rebases,
        tlvp_rebases,
        tlvp_imports,
    })
}

/// Each file-backed section with the image from its start to the next one's.
fn section_regions<'a>(output: &'a mut [u8], out_secs: &'a [OutSec]) -> Vec<(&'a OutSec, &'a mut [u8])> {
    let mut sections: Vec<&OutSec> = out_secs.iter().filter(|section| !section.zerofill).collect();
    // An empty section can start where another does: it must come first, so
    // that the other one gets the bytes.
    sections.sort_by_key(|section| (section.offset, section.extent.allocated()));
    let mut rest = output;
    let mut regions = Vec::with_capacity(sections.len());
    for section in sections.into_iter().rev() {
        let (before, region) = rest.split_at_mut(section.offset as usize);
        regions.push((section, region));
        rest = before;
    }
    regions
}

fn copy_sections(par: &bald_par::Par, output: &mut [u8], objects: &[MachoObject], out_secs: &[OutSec]) {
    use rayon::prelude::*;
    let regions = section_regions(output, out_secs);
    let plans = objects.iter().find_map(|object| object.copy_hashes);
    if let Some(plans) = plans {
        let sources =
            out_secs.iter().filter(|section| !section.zerofill).flat_map(|section| &section.parts).filter_map(
                |&(atom, _)| {
                    let object = &objects[atom.object().index()];
                    let section = &object.sections[atom.section().index()];
                    section.relocs.is_empty().then(|| {
                        let bytes = object.section_bytes(section);
                        (bytes.as_ptr() as usize, bytes.len())
                    })
                },
            );
        plans.prepare(sources, true);
    }
    // One section (a program's constants, say) can hold most of the bytes, so
    // each is copied, and its new pages touched, in several jobs.
    let jobs: Vec<_> = (regions.into_iter())
        .flat_map(|(section, region)| part_runs(&section.parts, region).map(move |(parts, run)| (section, parts, run)))
        .collect();
    par.into_iter(jobs).with_max_len(1).for_each(|(output_section, parts, (base, region))| {
        for &(atom, offset) in parts {
            let object = &objects[atom.object().index()];
            let section = &object.sections[atom.section().index()];
            // Relocated sections are copied by their relocation job, keeping
            // the freshly written bytes local to the worker that patches them.
            if !section.relocs.is_empty() {
                continue;
            }
            let bytes = object.section_bytes(section);
            let start = offset as usize - base;
            let destination = &mut region[start..start + bytes.len()];
            let output_offset = output_section.offset as usize + offset as usize;
            if !plans.is_some_and(|plans| plans.copy_deferred(bytes, destination, output_offset)) {
                destination.copy_from_slice(bytes);
            }
        }
    });
}

/// Parts of a section, the section offset their bytes start at, and the bytes.
type PartRun<'a> = (&'a [(AtomId, u64)], (usize, &'a mut [u8]));

/// A section's parts, which are in offset order, in runs of about 512 KiB,
/// each with the section offset its part of `region` starts at.
fn part_runs<'a>(mut parts: &'a [(AtomId, u64)], region: &'a mut [u8]) -> impl Iterator<Item = PartRun<'a>> {
    const RUN: u64 = 1 << 19;
    let mut rest = region;
    let mut base = 0;
    std::iter::from_fn(move || {
        let &(_, first) = parts.first()?;
        let count = parts.partition_point(|&(_, offset)| offset < first.saturating_add(RUN)).max(1);
        let (run, later) = parts.split_at(count);
        parts = later;
        let end = later.first().map_or(base + rest.len(), |&(_, offset)| offset as usize);
        let (region, after) = std::mem::take(&mut rest).split_at_mut(end - base);
        rest = after;
        Some((run, (std::mem::replace(&mut base, end), region)))
    })
}

fn init_address(init_name: Option<&str>, demangle: bool, linked: &LinkView<'_>) -> Result<Option<u64>> {
    let Some(name) = init_name else {
        return Ok(None);
    };
    let address = match linked.names.find(name.as_bytes()).and_then(|name| linked.globals.get(&name)) {
        Some(&Def::Section { obj, sect, value }) => {
            linked.placements.get(bald_macho_ids::AtomId::new(obj, sect)).map(|placement| {
                let address = linked.out_secs[placement.out_sec.index()].addr
                    + placement.offset
                    + (value - linked.objects[obj.index()].sections[sect.index()].addr);
                address | u64::from(linked.objects[obj.index()].thumb_at(value))
            })
        }
        Some(&Def::Common { addr }) => Some(addr),
        Some(&Def::Absolute { .. }) => {
            bail!("-init symbol `{}` is absolute, not code in this image", diagnostic_symbol(name.as_bytes(), demangle))
        }
        None => None,
    };
    let Some(address) = address else {
        bail!("-init symbol `{}` is not defined in this link", diagnostic_symbol(name.as_bytes(), demangle));
    };
    // LC_ROUTINES_64 runs first with both classic and chained fixups. An
    // offset section would run after source pointer-array initializers.
    Ok(Some(address))
}

fn write_stubs(
    output: &mut [u8],
    arch: Arch,
    section_and_address: (Option<OutputSectionId>, u64),
    stub_size: usize,
    names: &[NameId],
    imports: &Imports,
    out_secs: &[OutSec],
) -> Result<()> {
    let (section, stubs_address) = section_and_address;
    let Some(section) = section else {
        return Ok(());
    };
    let base_offset = out_secs[section.index()].offset as u64;
    for (index, name) in names.iter().enumerate() {
        let stub_address = stubs_address + (index * stub_size) as u64;
        let slot = stub_slot(imports, name)?;
        let field = (base_offset + (index * stub_size) as u64) as usize;
        write_stub(output, arch, field, stub_address, slot)?;
    }
    Ok(())
}

fn stub_slot(imports: &Imports, name: &NameId) -> Result<u64> {
    // A weak definition can indirect through a local slot rebound by dyld.
    imports.got.get(name).or_else(|| imports.local_got.get(name)).copied().context("Mach-O stub has no GOT slot")
}

#[expect(clippy::too_many_arguments)]
fn write_objc(
    output: &mut [u8],
    synthetic: &SyntheticSections,
    names: &[NameId],
    objc_msg_send: Option<NameId>,
    name_table: &NameTable,
    imports: &Imports,
    out_secs: &[OutSec],
    linked: &LinkView<'_>,
) -> Result<Vec<u64>> {
    if names.is_empty() {
        return Ok(Vec::new());
    }
    let (Some(methname), Some(stubs), Some(selrefs)) =
        (synthetic.objc_methname, synthetic.objc_stubs, synthetic.objc_selrefs)
    else {
        bail!("Objective-C stubs are missing their synthetic sections");
    };
    let stubs_address = out_secs[stubs.index()].addr + synthetic.objc_stubs_base;
    let objc_msg_send = objc_msg_send.context("Objective-C stubs are missing _objc_msgSend")?;
    let msg_send_got = imports
        .got
        .get(&objc_msg_send)
        .or_else(|| imports.local_got.get(&objc_msg_send))
        .copied()
        .context("Objective-C stubs are missing the _objc_msgSend GOT slot")?;
    let encoding = synthetic.objc_encoding;
    let target = match encoding {
        ObjcEncoding::Arm64Small => imports
            .stub
            .get(&objc_msg_send)
            .copied()
            .or_else(|| linked.globals.get(&objc_msg_send).map(|&def| linked.address(def)))
            .context("compact Objective-C stub has no dispatcher")?,
        ObjcEncoding::Arm64Full | ObjcEncoding::X86 | ObjcEncoding::Arm => msg_send_got,
    };
    let plan = ObjcStubs {
        names,
        methname,
        selrefs,
        stubs,
        stubs_address,
        method_base: synthetic.objc_methname_base,
        selector_base: synthetic.objc_selrefs_base,
        stub_base: synthetic.objc_stubs_base,
        encoding,
        target,
    };
    emit_objc(plan, output, name_table, out_secs)
}
struct ObjcStubs<'a> {
    names: &'a [NameId],
    methname: OutputSectionId,
    selrefs: OutputSectionId,
    stubs: OutputSectionId,
    stubs_address: u64,
    method_base: u64,
    selector_base: u64,
    stub_base: u64,
    encoding: ObjcEncoding,
    target: u64,
}
fn emit_objc(plan: ObjcStubs<'_>, output: &mut [u8], name_table: &NameTable, out_secs: &[OutSec]) -> Result<Vec<u64>> {
    let ObjcStubs {
        names,
        methname,
        selrefs,
        stubs,
        stubs_address,
        method_base,
        selector_base,
        stub_base,
        encoding,
        target,
    } = plan;
    let stride = encoding.stride();
    let width = if encoding == ObjcEncoding::Arm { 4 } else { 8 };
    let mut rebases = Vec::with_capacity(names.len());
    let mut meth_offset = 0usize;
    for (index, &name) in names.iter().enumerate() {
        let selector = &name_table[name][b"_objc_msgSend$".len()..];
        let meth_field = out_secs[methname.index()].offset as usize + method_base as usize + meth_offset;
        output[meth_field..meth_field + selector.len()].copy_from_slice(selector);
        let meth_address = out_secs[methname.index()].addr + method_base + meth_offset as u64;
        let selref_address = out_secs[selrefs.index()].addr + selector_base + (index * width) as u64;
        let selref_field = out_secs[selrefs.index()].offset as usize + selector_base as usize + index * width;
        if width == 4 {
            Le::put_at(output, selref_field, u32::try_from(meth_address)?);
        } else {
            Le::put_at(output, selref_field, meth_address);
        }
        rebases.push(selref_address);
        let stub_address = stubs_address + (index * stride) as u64;
        let stub_field = out_secs[stubs.index()].offset as usize + stub_base as usize + index * stride;
        // As the incremental writer: a cell out of reach is an error, not
        // a wrapped displacement.
        let reach = |target: u64| {
            let delta = i128::from(target) - i128::from(stub_address);
            let fits = match encoding {
                ObjcEncoding::X86 => i32::try_from(delta - 13).is_ok() && i32::try_from(delta - 7).is_ok(),
                ObjcEncoding::Arm64Full => {
                    ((i128::from(target & !0xfff) - i128::from(stub_address & !0xfff)) >> 12).unsigned_abs() < 1 << 20
                }
                ObjcEncoding::Arm64Small | ObjcEncoding::Arm => true,
            };
            anyhow::ensure!(fits, "Mach-O selector stub at {stub_address:#x} cannot reach {target:#x}");
            Ok(())
        };
        reach(selref_address)?;
        reach(target)?;
        match encoding {
            ObjcEncoding::X86 => write_objc_stub_x86_64(output, stub_field, stub_address, selref_address, target),
            ObjcEncoding::Arm64Small => {
                write_objc_stub_small(output, stub_field, stub_address, selref_address, target)?;
            }
            ObjcEncoding::Arm64Full => write_objc_stub(output, stub_field, stub_address, selref_address, target),
            ObjcEncoding::Arm => write_objc_stub_arm(output, stub_field, stub_address, selref_address, target),
        }
        meth_offset += selector.len() + 1;
    }
    Ok(rebases)
}

fn write_local_got(
    output: &mut [u8],
    section: Option<OutputSectionId>,
    imported: usize,
    entries: &bald_macho_link_synthetics::LocalGot,
    local_base: u64,
    linked: &LinkView<'_>,
    rebases: &mut Vec<u64>,
) {
    let Some(section) = section else {
        return;
    };
    let width = linked.arch.ptr_size();
    let base_offset = linked.out_secs[section.index()].offset as u64 + imported as u64 * width;
    for (index, (name, def, owner)) in entries.slots().enumerate() {
        let Some(definition) = linked.definition(name, def, owner) else {
            continue;
        };
        let mut address = linked.address(definition);
        if linked.arch == Arch::Arm
            && let Def::Section { obj, value, .. } = definition
        {
            address |= u64::from(linked.objects[obj.index()].thumb_at(value));
        }
        let field = (base_offset + index as u64 * width) as usize;
        if linked.arch.is_64() {
            Le::put_at(output, field, address);
        } else {
            Le::put_at(output, field, address as u32);
        }
        // An absolute value does not move with the image.
        if !matches!(definition, Def::Absolute { .. }) {
            rebases.push(local_base + index as u64 * width);
        }
    }
}

struct TlvpFixups {
    rebases: Vec<(u64, u64)>,
    imports: Vec<(TlvpSlotId, NameId)>,
}

fn write_tlvp(
    output: &mut [u8],
    section_and_address: (Option<OutputSectionId>, u64),
    tlvp: &bald_macho_discover::TlvpSlots,
    imports_and_mode: (&FxHashMap<NameId, DylibOrdinal>, bool, bool),
    linked: &LinkView<'_>,
) -> Result<TlvpFixups> {
    let (section, section_address) = section_and_address;
    let (import_ordinal, flat_ok, demangle) = imports_and_mode;
    let Some(section) = section else {
        return Ok(TlvpFixups { rebases: Vec::new(), imports: Vec::new() });
    };
    let base_offset = linked.out_secs[section.index()].offset as u64;
    let mut rebases = Vec::new();
    let mut imports = Vec::new();
    for (index, (name, local, owner)) in tlvp.slots().enumerate() {
        let field = (base_offset + (index * 8) as u64) as usize;
        if let Some(definition) = linked.definition(name, local, owner) {
            Le::put_at::<u64>(output, field, linked.address(definition));
            rebases.push((field as u64, section_address + (index * 8) as u64));
        } else if import_ordinal.contains_key(&name) || flat_ok {
            imports.push((TlvpSlotId::from_usize_unchecked(index), name));
        } else {
            // Neither defined nor imported: the slot would stay null and the
            // access would call through a null descriptor. ld64 and ld64.lld
            // report the name.
            return Err(bald_error::resolution(format!(
                "undefined symbol {}, referenced from a thread-local variable access",
                diagnostic_symbol(&linked.names[name], demangle)
            )));
        }
    }
    Ok(TlvpFixups { rebases, imports })
}

#[test]
fn stubs_prefer_imports_then_weak_local_slots() {
    let mut imports = Imports::default();
    let name = NameTable::default().intern_unchecked(b"_weak");
    assert!(stub_slot(&imports, &name).is_err());
    imports.local_got.insert(name, 5);
    assert_eq!(stub_slot(&imports, &name).unwrap(), 5);
    imports.got.insert(name, 7);
    assert_eq!(stub_slot(&imports, &name).unwrap(), 7);
}

#[cfg(test)]
mod tests {
    use super::{AtomId, OutSec, part_runs, section_regions};

    #[test]
    fn part_runs_tile_the_region_and_keep_every_part() {
        let atom = |index| AtomId::from_indices_unchecked(index, 0);
        let offsets = [4u64, 4, 1 << 18, 1 << 19, (1 << 19) + 4, 3 << 20, 3 << 20];
        let parts: Vec<_> = offsets.iter().enumerate().map(|(index, &offset)| (atom(index), offset)).collect();
        let mut region = vec![0u8; (3 << 20) + 9];
        let length = region.len();
        let (mut seen, mut at) = (Vec::new(), 0);
        for (run, (base, bytes)) in part_runs(&parts, &mut region) {
            assert_eq!(base, at);
            at += bytes.len();
            assert!(run.iter().all(|&(_, offset)| (base..=at).contains(&(offset as usize))));
            seen.extend_from_slice(run);
        }
        assert_eq!((seen, at), (parts, length));
        assert_eq!(part_runs(&[], &mut [0; 3]).count(), 0);
    }

    #[test]
    fn regions_end_at_the_next_section_and_skip_empty_ones() {
        let section = |offset: u32, size: u64, zerofill| OutSec {
            segname: "__DATA".into(),
            sectname: format!("s{offset}_{size}"),
            flags: 0,
            align_pow2: 0,
            extent: size.into(),
            addr: 0,
            offset,
            zerofill,
            reserved1: 0,
            reserved2: 0,
            parts: Vec::new(),
        };
        // Out of order, with an empty section on either side of the one
        // whose offset it shares.
        let sections = [
            section(8, 4, false),
            section(2, 0, false),
            section(2, 5, false),
            section(2, 0, false),
            section(0, 9, true),
        ];
        let mut image: Vec<u8> = (0..16).collect();
        let mut found: Vec<_> = section_regions(&mut image, &sections)
            .into_iter()
            .map(|(section, bytes)| (section.offset, section.extent.allocated(), bytes.to_vec()))
            .collect();
        found.sort();
        let bytes = |range: std::ops::Range<u8>| range.collect::<Vec<u8>>();
        assert_eq!(found, [(2, 0, vec![]), (2, 0, vec![]), (2, 5, bytes(2..8)), (8, 4, bytes(8..16))]);
    }
}
