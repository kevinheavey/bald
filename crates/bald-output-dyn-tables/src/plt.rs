use bald_binary_read::endian::{ByteOrder, Le};
use bald_parallel_write::image::ImageMut;
mod nobits;
mod split_ibt;
mod tlsdesc;
use anyhow::Result;
use bald_elf_types::Arch;
use bald_input_types::GlobalId;
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_types::{DynsymMap, GlobalSet, PltSections};
use bald_output_plt::{
    PltSymbols, put_reloc, write_plt_aarch64, write_plt_arm, write_plt_i386, write_plt_loongarch, write_plt_m68k,
    write_plt_ppc32, write_plt_riscv64, write_plt_s390x, write_plt_sh4, write_plt_sparc64, write_word,
};

#[derive(Clone, Copy)]
pub struct PltLayout<'a> {
    pub sections: Option<PltSections>,
    pub reserved_got_plt: Option<OutputSectionId>,
    pub dynamic_sec: OutputSectionId,
    pub symbols: &'a [GlobalId],
    pub dynsym_map: &'a DynsymMap,
    /// `.got`'s address: what ppc64's stubs reach `.got.plt` from (the TOC
    /// pointer, `.got` + 0x8000).
    pub got_addr: u64,
    /// `-z mark-plt`: each x86-64 JUMP_SLOT's addend names its PLT entry.
    pub mark_plt: bool,
    /// The protected GOT word filled with the GNU TLS resolver.
    pub tlsdesc_got: u64,
    pub ppc64_power10_stubs: bool,
    pub canonical_plts: Option<&'a GlobalSet>,
    pub lld: bool,
    pub thunk_targets: &'a [u64],
}

#[derive(Clone, Copy)]
struct Emission<'a> {
    arch: Arch,
    pic: bool,
    layout: PltLayout<'a>,
    sections: PltSections,
    dynamic_addr: u64,
}

pub fn write(
    out: &mut ImageMut<'_>,
    arch: Arch,
    outsecs: &[OutputSection],
    pic: bool,
    layout: PltLayout<'_>,
) -> Result<()> {
    if let Some(id) = layout.reserved_got_plt {
        let got = &outsecs[id];
        if got.sh_type != bald_elf_types::SHT_NOBITS {
            write_word(out, arch, got.offset.get() as usize, outsecs[layout.dynamic_sec].addr);
        }
    }
    let Some(sections) = layout.sections else {
        return Ok(());
    };
    let plt = &outsecs[sections.code];
    let got_plt = &outsecs[sections.got];
    let rela_plt = &outsecs[sections.relocations];
    if arch.is_x86_64() {
        check_x86_64_reach(plt, sections.lazy.map(|lazy| &outsecs[lazy]), got_plt)?;
    }
    if sections.tlsdesc {
        tlsdesc::write(out, outsecs, sections, layout.symbols.len(), layout.tlsdesc_got)?;
    }
    if let Some(lazy) = sections.lazy {
        return split_ibt::write(
            out,
            arch,
            [plt, &outsecs[lazy], got_plt, rela_plt],
            pic,
            layout,
            outsecs[layout.dynamic_sec].addr,
        );
    }
    let streams = [plt, got_plt, rela_plt];
    let emission = Emission { arch, pic, layout, sections, dynamic_addr: outsecs[layout.dynamic_sec].addr };
    if streams.iter().any(|section| section.is_nobits()) {
        return nobits::write(out, streams, emission);
    }
    write_payloads(out, streams, emission)
}

/// x86-64 PLT code reaches `.got.plt` with signed 32-bit RIP-relative
/// displacements. Checking the sections' extremes once covers every entry:
/// a layout out of that reach is an error, as ld.lld reports it, rather than
/// truncated displacements (gold PRs 17593, 17619).
fn check_x86_64_reach(plt: &OutputSection, lazy: Option<&OutputSection>, got_plt: &OutputSection) -> Result<()> {
    for code in std::iter::once(plt).chain(lazy) {
        let low = i128::from(got_plt.addr) - i128::from(code.addr) - i128::from(code.size);
        let high = i128::from(got_plt.addr) + i128::from(got_plt.size) - i128::from(code.addr);
        if low < i128::from(i32::MIN) || high > i128::from(i32::MAX) {
            anyhow::bail!(
                "relocation R_X86_64_PC32 out of range: {} at {:#x} cannot reach {} at {:#x} with a 32-bit \
                 displacement",
                String::from_utf8_lossy(&code.name),
                code.addr,
                String::from_utf8_lossy(&got_plt.name),
                got_plt.addr
            );
        }
    }
    Ok(())
}

/// Each RV64 PLT entry, and PLT0, reaches its `.got.plt` slot with an
/// `auipc` pair (±2 GiB), which a linker script can exceed: refuse rather
/// than wrap. RV32's auipc wraps with the address space.
fn riscv_plt_reach(arch: Arch, pads: bool, plt: &OutputSection, got_plt: &OutputSection, entries: usize) -> Result<()> {
    let first = plt.addr + 32 + if pads { bald_riscv_encoding::PAD_SIZE } else { 0 };
    if arch.is_32bit()
        || bald_riscv_encoding::stubs_reach(plt.addr, got_plt.addr, 1)
            && bald_riscv_encoding::stubs_reach(first, got_plt.addr + 16, entries as u64)
    {
        return Ok(());
    }
    Err(bald_error::unsupported(format!(
        "the PLT at {:#x} cannot reach .got.plt at {:#x}: an auipc spans only +-2 GiB",
        plt.addr, got_plt.addr
    )))
}

/// Each ppc64 call stub loads its `.got.plt` slot TOC-relative with an
/// `addis`/`ld` pair (+-2 GiB), which a linker script can exceed: refuse
/// rather than wrap, as GNU ld does.
fn ppc64_plt_reach(got_plt: &OutputSection, got_addr: u64) -> Result<()> {
    let toc = got_addr + bald_elf_ppc64::TOC_BIAS;
    let reach = |slot: u64| bald_elf_ppc64::fits_ha(slot.wrapping_sub(toc) as i64);
    if got_plt.size == 0 || reach(got_plt.addr) && reach(got_plt.addr + got_plt.size - 8) {
        return Ok(());
    }
    Err(bald_error::unsupported(format!(
        "linkage table error: .got.plt at {:#x} is out of reach of the TOC at {toc:#x}",
        got_plt.addr
    )))
}

#[inline]
fn write_payloads(
    out: &mut ImageMut<'_>,
    streams @ [plt, got_plt, rela_plt]: [&OutputSection; 3],
    emission: Emission<'_>,
) -> Result<()> {
    if rela_plt
        .offset
        .get()
        .checked_add(emission.layout.symbols.len() as u64 * emission.arch.reloc_entry_size())
        .is_none_or(|end| end > out.len() as u64)
    {
        return Err(bald_error::internal("PLT relocation payload exceeds output file"));
    }
    let Emission { arch, pic, layout, sections, dynamic_addr } = emission;
    let symbols = PltSymbols { symbols: layout.symbols, dynsym_map: layout.dynsym_map };
    let ppc64_sections = bald_output_plt_ppc64::PltSections {
        plt,
        got_plt,
        rela_plt,
        header_size: sections.header_size,
        got_addr: layout.got_addr,
        power10: layout.ppc64_power10_stubs,
        canonical_plts: layout.canonical_plts,
    };
    if arch.is_ppc64() {
        ppc64_plt_reach(got_plt, layout.got_addr)?;
    }
    match arch {
        Arch::Amdgpu => return Err(bald_error::unsupported("AMDGPU has no PLT")),
        Arch::Ppc64 => bald_output_plt_ppc64::write_plt::<bald_elf_ppc64::V2>(
            out,
            layout.symbols,
            layout.dynsym_map,
            ppc64_sections,
        ),
        Arch::Ppc64Be => bald_output_plt_ppc64::write_plt::<bald_elf_ppc64::V2Be>(
            out,
            layout.symbols,
            layout.dynsym_map,
            ppc64_sections,
        ),
        Arch::Ppc64V1 => bald_output_plt_ppc64::v1::write_plt(out, layout.symbols, layout.dynsym_map, ppc64_sections),
        Arch::Riscv64 | Arch::Riscv32 | Arch::Riscv64Be | Arch::Riscv32Be => {
            // riscv .got.plt[0]/[1] are loader-filled (resolver, link_map),
            // left zero here; entry slots begin at [2].
            riscv_plt_reach(arch, sections.ibt, plt, got_plt, layout.symbols.len())?;
            write_plt_riscv64(out, arch, symbols, sections.ibt, plt, got_plt, rela_plt)?;
        }
        Arch::LoongArch64 | Arch::LoongArch32 => {
            write_plt_loongarch(out, arch, symbols, plt, got_plt, rela_plt)?;
        }
        Arch::Aarch64 | Arch::Aarch64Be => {
            if !bald_output_plt::reach::adrp(plt, got_plt) {
                return Err(bald_error::unsupported(format!(
                    "relocation R_AARCH64_ADR_PREL_PG_HI21 out of range: the PLT at {:#x} cannot reach .got.plt at \
                     {:#x}",
                    plt.addr, got_plt.addr
                )));
            }
            // .got.plt[0] = &.dynamic (loader convention); [1], [2] filled.
            Le::put_at::<u64>(out, got_plt.offset.get() as usize, dynamic_addr);
            let tables = [plt, got_plt, rela_plt];
            write_plt_aarch64(
                out,
                symbols,
                tables,
                (sections.header_ibt, sections.ibt),
                sections.pac,
                |id, address| {
                    !layout.lld
                        || layout.canonical_plts.is_some_and(|set| set.contains(&id))
                        || layout.thunk_targets.binary_search(&address).is_ok()
                },
            );
        }
        Arch::X86_64 | Arch::X32 | Arch::X86 if sections.retpoline => {
            write_word(out, arch, got_plt.offset.get() as usize, dynamic_addr);
            let tables = [plt, got_plt, rela_plt];
            write_retpoline(out, arch, symbols, tables, pic, sections.entry_size)?;
        }
        Arch::X86 => {
            // .got.plt[0] = &.dynamic, as on x86-64; [1] and [2] are the
            // loader's.
            write_word(out, Arch::X86, got_plt.offset.get() as usize, dynamic_addr);
            write_plt_i386(out, symbols, plt, got_plt, rela_plt, pic, sections.ibt)?;
        }
        Arch::Ppc32 => write_plt_ppc32(out, symbols, plt, got_plt, rela_plt, dynamic_addr)?,
        Arch::S390x => {
            // .got.plt[0] = &.dynamic, as mold and GNU ld write it.
            Le::put_at::<u64>(out, got_plt.offset.get() as usize, dynamic_addr);
            write_plt_s390x(out, symbols, plt, got_plt, rela_plt);
        }
        // No `.got.plt`: `got_plt` is `.plt` itself.
        Arch::Sparc64 => write_plt_sparc64(out, symbols, plt, rela_plt),
        Arch::Sh4 | Arch::Sh4Be => {
            write_word(out, arch, got_plt.offset.get() as usize, dynamic_addr);
            let tables = [plt, got_plt, rela_plt];
            let big = arch.big_endian();
            write_plt_sh4(out, symbols, tables, sections.header_size, pic, big)?;
        }
        Arch::M68k => {
            // .got.plt[0] = &.dynamic, as mold and GNU ld write it.
            write_word(out, Arch::M68k, got_plt.offset.get() as usize, dynamic_addr);
            write_plt_m68k(out, symbols, plt, got_plt, rela_plt)?;
        }
        Arch::Arm | Arch::ArmBe => {
            write_word(out, arch, got_plt.offset.get() as usize, dynamic_addr);
            let big = arch.big_endian();
            let long = sections.entry_size == 20;
            if sections.thumb {
                bald_output_plt::thumb::write(out, symbols, [plt, got_plt, rela_plt], big)?;
            } else {
                write_plt_arm(out, symbols, plt, got_plt, rela_plt, big, long)?;
            }
        }
        Arch::X86_64 => write_x86_64::<false>(out, symbols, streams, dynamic_addr, layout.mark_plt, sections.ibt)?,
        Arch::X32 => write_x86_64::<true>(out, symbols, streams, dynamic_addr, layout.mark_plt, sections.ibt)?,
    }
    Ok(())
}

/// lld's `-z retpolineplt` PLT (see `bald_x86_retpoline`): x86-64's has
/// 16-byte entries under `-z now`, and i386's reaches `.got.plt` through
/// %ebx in a PIC image. Each slot's `JUMP_SLOT` record follows, as in the
/// ordinary forms.
fn write_retpoline(
    out: &mut ImageMut<'_>,
    arch: Arch,
    symbols: PltSymbols<'_>,
    [plt, got_plt, rela_plt]: [&OutputSection; 3],
    pic: bool,
    entry_size: u64,
) -> Result<()> {
    use bald_x86_retpoline::{
        i386_lazy_slot, plt_geometry, write_i386_entry, write_i386_header, write_x86_64_entry, write_x86_64_header,
        x86_64_lazy_slot,
    };
    let x86_64 = arch.is_x86_64();
    let now = x86_64 && entry_size == 16;
    let header = plt_geometry(x86_64, now).0;
    let start = plt.offset.get() as usize;
    let code = &mut out[start..start + header as usize];
    if x86_64 {
        write_x86_64_header(code, plt.addr, got_plt.addr, now);
    } else {
        write_i386_header(code, got_plt.addr, pic);
    }
    let word = arch.got_entry_size();
    let mut at = rela_plt.offset.get() as usize;
    for (index, &global) in symbols.symbols.iter().enumerate() {
        let index = index as u64;
        let offset = header + index * entry_size;
        let (entry, slot) = (plt.addr + offset, got_plt.addr + (3 + index) * word);
        let start = (plt.offset + offset).get() as usize;
        let code = &mut out[start..start + entry_size as usize];
        let lazy = if x86_64 {
            write_x86_64_entry(code, [plt.addr, entry, slot], index, now);
            x86_64_lazy_slot(entry, now)
        } else {
            let operand = if pic { slot - got_plt.addr } else { slot };
            // The pushed index is a byte offset into `.rel.plt`.
            write_i386_entry(code, [plt.addr, entry, operand], index * 8, pic);
            i386_lazy_slot(entry, pic)
        };
        write_word(out, arch, (got_plt.offset + (3 + index) * word).get() as usize, lazy);
        let relocation = symbols.jump_slot(arch, global, slot, 0);
        put_reloc(out, arch, None, &mut at, relocation)?;
    }
    Ok(())
}

fn write_x86_64<const X32: bool>(
    out: &mut ImageMut<'_>,
    symbols: PltSymbols<'_>,
    [plt, got_plt, rela_plt]: [&OutputSection; 3],
    dynamic_addr: u64,
    mark_plt: bool,
    ibt: bool,
) -> Result<()> {
    if ibt {
        return write_x86_64_ibt::<X32>(out, symbols, plt, got_plt, rela_plt, dynamic_addr, mark_plt);
    }
    let arch = if X32 { Arch::X32 } else { Arch::X86_64 };
    let mut at = rela_plt.offset.get() as usize;
    Le::put_at::<u64>(out, got_plt.offset.get() as usize, dynamic_addr);
    // PLT0: push .got.plt[1]; jmp *.got.plt[2]; pad
    let plt0 = plt.offset.get() as usize;
    out[plt0] = 0xff;
    out[plt0 + 1] = 0x35;
    Le::put_at::<u32>(out, plt0 + 2, (got_plt.addr as i64 + 8 - (plt.addr as i64 + 6)) as u32);
    out[plt0 + 6] = 0xff;
    out[plt0 + 7] = 0x25;
    Le::put_at::<u32>(out, plt0 + 8, (got_plt.addr as i64 + 16 - (plt.addr as i64 + 12)) as u32);
    out[plt0 + 12..plt0 + 16].fill(0x90);
    for (index, &global_index) in symbols.symbols.iter().enumerate() {
        let entry_addr = plt.addr + (1 + index as u64) * 16;
        let slot_addr = got_plt.addr + (3 + index as u64) * 8;
        let entry_offset = (plt.offset + (1 + index as u64) * 16).get() as usize;
        // jmp *slot(%rip); push $i; jmp PLT0
        out[entry_offset] = 0xff;
        out[entry_offset + 1] = 0x25;
        Le::put_at::<u32>(out, entry_offset + 2, (slot_addr as i64 - (entry_addr as i64 + 6)) as u32);
        out[entry_offset + 6] = 0x68;
        Le::put_at::<u32>(out, entry_offset + 7, index as u32);
        out[entry_offset + 11] = 0xe9;
        Le::put_at::<u32>(out, entry_offset + 12, (plt.addr as i64 - (entry_addr as i64 + 16)) as u32);
        // Lazy slot: points at the push, so first call resolves.
        Le::put_at::<u64>(out, (got_plt.offset + (3 + index as u64) * 8).get() as usize, entry_addr + 6);
        // `-z mark-plt`: the entry the loader may rewrite, as GNU ld marks it.
        let addend = if mark_plt { entry_addr as i64 } else { 0 };
        let relocation = symbols.jump_slot(arch, global_index, slot_addr, addend);
        put_reloc(out, arch, None, &mut at, relocation)?;
    }
    Ok(())
}

/// The IBT PLT mold writes: every entry starts with `endbr64`, loads its
/// relocation index into %r11 and jumps through its slot, and a lazy slot
/// points at PLT0, which pushes %r11 and then the link map for the resolver.
/// Entries stay 16 bytes; PLT0 grows to 32.
fn write_x86_64_ibt<const X32: bool>(
    out: &mut ImageMut<'_>,
    symbols: PltSymbols<'_>,
    plt: &OutputSection,
    got_plt: &OutputSection,
    rela_plt: &OutputSection,
    dynamic_addr: u64,
    mark_plt: bool,
) -> Result<()> {
    let arch = if X32 { Arch::X32 } else { Arch::X86_64 };
    let mut at = rela_plt.offset.get() as usize;
    const ENDBR64: [u8; 4] = [0xf3, 0x0f, 0x1e, 0xfa];
    Le::put_at::<u64>(out, got_plt.offset.get() as usize, dynamic_addr);
    let plt0 = plt.offset.get() as usize;
    out[plt0..plt0 + 4].copy_from_slice(&ENDBR64);
    // push %r11; push .got.plt[1](%rip); jmp *.got.plt[2](%rip)
    out[plt0 + 4..plt0 + 8].copy_from_slice(&[0x41, 0x53, 0xff, 0x35]);
    Le::put_at::<u32>(out, plt0 + 8, (got_plt.addr as i64 + 8 - (plt.addr as i64 + 12)) as u32);
    out[plt0 + 12..plt0 + 14].copy_from_slice(&[0xff, 0x25]);
    Le::put_at::<u32>(out, plt0 + 14, (got_plt.addr as i64 + 16 - (plt.addr as i64 + 18)) as u32);
    out[plt0 + 18..plt0 + 32].fill(0xcc);
    for (index, &global_index) in symbols.symbols.iter().enumerate() {
        let entry_addr = plt.addr + 32 + index as u64 * 16;
        let slot_addr = got_plt.addr + (3 + index as u64) * 8;
        let entry = (plt.offset + 32 + index as u64 * 16).get() as usize;
        // endbr64; mov $index, %r11d; jmp *slot(%rip)
        out[entry..entry + 4].copy_from_slice(&ENDBR64);
        out[entry + 4..entry + 6].copy_from_slice(&[0x41, 0xbb]);
        Le::put_at::<u32>(out, entry + 6, index as u32);
        out[entry + 10..entry + 12].copy_from_slice(&[0xff, 0x25]);
        Le::put_at::<u32>(out, entry + 12, (slot_addr as i64 - (entry_addr as i64 + 16)) as u32);
        Le::put_at::<u64>(out, (got_plt.offset + (3 + index as u64) * 8).get() as usize, plt.addr);
        // `-z mark-plt`: past the `endbr64`, as GNU ld marks an IBT entry.
        let addend = if mark_plt { entry_addr as i64 + 4 } else { 0 };
        let relocation = symbols.jump_slot(arch, global_index, slot_addr, addend);
        put_reloc(out, arch, None, &mut at, relocation)?;
    }
    Ok(())
}

/// Address of GNU's descriptor resolver, after ordinary lazy PLT entries.
pub fn tlsdesc_address(outsecs: &[OutputSection], sections: PltSections, symbols: usize) -> u64 {
    let (section, offset) = tlsdesc::position(sections, symbols);
    outsecs[section].addr + offset
}
