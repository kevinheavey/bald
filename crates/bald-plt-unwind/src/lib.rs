use bald_parallel_write::image::ImageMut;
mod ppc32;
mod ppc64;
pub mod ppc64_stubs;
pub mod x86;
use anyhow::Result;
use bald_elf_types::Arch;
use bald_error::implementation::{integer_context as integer, missing};
use bald_input_types::FileRef;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_script_types::{EhFrames, FragKind};
use bald_layout_types::{DynInfo, PltSections};
use bald_plt_unwind_types::{Hints, Plan};
use x86::Entries;

/// Reserve a record before the terminator. By default it owns its CIE.
fn empty_plan(eh: &EhFrames, section: OutputSectionId, span: u64) -> Plan {
    let offset = eh.size.saturating_sub(4);
    Plan {
        next: None,
        offset,
        section,
        span,
        code_offset: 0,
        bytes: [0; 128],
        len: 0,
        wide: false,
        x64: false,
        big: false,
        cie: offset,
        fde: 0,
        phase: 0,
        mask: 0,
        bias: None,
    }
}

/// Select the actual PLT only for the enabled GNU unwind feature.
#[cold]
pub fn prepare(
    eh: &mut EhFrames,
    info: Option<&DynInfo>,
    files: &[FileRef<'_>],
    sections: &[OutputSection],
    (arch, hints): (Arch, Hints),
    ppc64_power10: bool,
) -> Result<()> {
    let Some(plt) = info.and_then(|info| info.layout.plt.entries()) else {
        return Ok(());
    };
    attach(eh, plt, sections, (arch, files, hints))?;
    if matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) && eh.input == bald_eh_frame_policy::Input::Gnu {
        ppc64_stubs::plt(eh, info.unwrap(), ppc64_power10, arch.big_endian(), hints)?;
    }
    Ok(())
}

/// Append one CIE/FDE before the rebuilt frame stream's final terminator.
#[cold]
pub fn attach(
    eh: &mut EhFrames,
    plt: PltSections,
    sections: &[OutputSection],
    (arch, files, hints): (Arch, &[FileRef<'_>], Hints),
) -> Result<()> {
    if arch == Arch::Ppc32 || arch.is_ppc64() {
        if eh.input != bald_eh_frame_policy::Input::Gnu || sections[plt.code].size == 0 {
            return Ok(());
        }
        return if arch == Arch::Ppc32 {
            ppc32::attach(eh, plt, sections[plt.code].size)
        } else {
            ppc64::attach(eh, plt, arch, hints)
        };
    }
    if let Some(lazy) = plt.lazy {
        let resolver = PltSections { code: lazy, header_size: 16, entry_size: 16, ..plt };
        attach_one(eh, resolver, sections, (arch, files, hints))?;
    }
    attach_one(eh, plt, sections, (arch, files, hints))
}

fn attach_one(
    eh: &mut EhFrames,
    plt: PltSections,
    sections: &[OutputSection],
    (arch, files, hints): (Arch, &[FileRef<'_>], Hints),
) -> Result<()> {
    // Retpolines are an LLD extension. GNU ld has no such generated CFI.
    // Both personalities write it on x86 (gold PR 12571), after the input
    // records, before the terminator each writes.
    if eh.input == bald_eh_frame_policy::Input::None || plt.retpoline || !arch.is_x86_family() {
        return Ok(());
    }
    let span = sections[plt.code].size;
    if span == 0 {
        return Ok(());
    }
    let (x64, wide) = (arch.is_x86_64(), hints.wide);
    let mut plan = Box::new(Plan { wide, x64, phase: plt.header_size as u8, ..empty_plan(eh, plt.code, span) });
    let standard = x86::standard(x64, wide);
    let mut reusable = None;
    for frag in eh.frags.iter() {
        if !matches!(frag.kind, FragKind::Cie { relative_at: 0 })
            || plan.offset.checked_sub(frag.out_off).is_none_or(|n| n > u64::from(u32::MAX) - 4)
        {
            continue;
        }
        let object = files[frag.section.file().index()];
        let section = frag.section.section().index();
        let raw = object.section_bytes(section)?;
        let record = eh.rewrite_record(frag.out_off).map_or_else(
            || raw.get(frag.in_off as usize..frag.in_off as usize + frag.len as usize),
            |record| Some(record.bytes.as_slice()),
        );
        if record == Some(standard.as_slice())
            && !object.relas_for(section)?.iter().any(|rela| {
                (u64::from(frag.in_off)..u64::from(frag.in_off) + u64::from(frag.len)).contains(&{ rela.r_offset })
            })
        {
            reusable = Some(frag.out_off);
            break;
        }
    }
    let entries = Entries { split: plt.lazy.is_some(), header: plt.header_size != 0, ibt: plt.ibt, bias: hints.bias };
    x86::describe(&mut plan, reusable, entries)?;
    eh.size = plan
        .offset
        .checked_add(u64::from(plan.len))
        .and_then(|n| n.checked_add(4))
        .ok_or_else(|| missing("generated PLT unwind size overflows"))?;
    eh.fde_count = eh.fde_count.checked_add(1).ok_or_else(|| missing("generated PLT FDE count overflows"))?;
    plan.next = eh.generated.take();
    eh.generated = Some(plan);
    Ok(())
}

/// Copy and relocate the synthetic FDE, then join the ordinary header entries.
#[cold]
pub fn write(
    out: &mut ImageMut<'_>,
    eh: &EhFrames,
    section: &OutputSection,
    sections: &[OutputSection],
    fdes: &mut Vec<(u64, u64)>,
) -> Result<()> {
    let mut current = eh.generated.as_deref();
    while let Some(plan) = current {
        write_plan(out, eh, section, sections, fdes, plan)?;
        current = plan.next.as_deref();
    }
    Ok(())
}

fn write_plan(
    out: &mut ImageMut<'_>,
    eh: &EhFrames,
    section: &OutputSection,
    sections: &[OutputSection],
    fdes: &mut Vec<(u64, u64)>,
    plan: &Plan,
) -> Result<()> {
    let offset = eh.base.checked_add(plan.offset).ok_or_else(|| missing("PLT unwind offset overflows"))?;
    let file = section.offset.checked_add(offset).ok_or_else(|| missing("PLT unwind file offset overflows"))?;
    let at = usize::try_from(file).map_err(|error| integer(error, "PLT unwind file offset exceeds usize"))?;
    let end = at.checked_add(usize::from(plan.len)).ok_or_else(|| missing("PLT unwind file range overflows"))?;
    let bytes = out.get_mut(at..end).ok_or_else(|| missing("PLT unwind records exceed output"))?;
    bytes.copy_from_slice(&plan.bytes[..usize::from(plan.len)]);
    let pc = sections[plan.section].addr.wrapping_add(plan.code_offset);
    let record = section.addr.checked_add(offset).ok_or_else(|| missing("PLT unwind address overflows"))?;
    x86::relocate(bytes, plan, record, pc)?;
    fdes.push((pc, section.addr + eh.base + plan.fde_offset()));
    Ok(())
}

/// Append generated x86-64 PLT rows to an existing SFrame table.
pub fn sframe(
    arch: Arch,
    metadata: &mut bald_layout_types::MetadataLayout,
    sections: &mut [OutputSection],
    info: Option<&DynInfo>,
) {
    let plt = info.and_then(|info| info.layout.plt.entries().filter(|plt| !plt.retpoline));
    if let (Some(sframe), Some(plt)) = (metadata.sframe.as_mut(), plt)
        && arch.is_x86_64()
    {
        if let Some(lazy) = plt.lazy {
            (sframe.value).add_x86_64_ibt_lazy(lazy, sections[lazy].size);
        }
        let size = sections[plt.code].size;
        (sframe.value).add_x86_64_plt(plt.code, size, plt.header_size, plt.entry_size, plt.ibt);
        sections[sframe.section].size = sframe.value.size();
    }
}
