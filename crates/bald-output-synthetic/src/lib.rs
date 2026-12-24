use bald_aarch64_errata_types::PatchKind;
use bald_binary_read::endian::{Be, ByteOrder, Le};
use bald_elf_abi::{Elf32RangeError, Rel32, Rela, Rela32};
use bald_elf_arch_dynamic::r_irelative;
use bald_elf_byteorder::swap_records;
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR};
use bald_layout_merge_types::{OutputSection, OutputSectionId};
use bald_layout_records::Veneer;
use bald_layout_script_types::ScriptWrite;
use bald_layout_types::OutputRelocationSection;
use bald_layout_types::{IfuncSections, IpltTail, Layout};
use bald_output_build::DebugBlob;
use bald_output_bytes::copy_bytes;
use bald_parallel_write::image::ImageMut;
use bald_x86_retpoline::{
    write_i386_any_caller_stub, write_i386_any_caller_tail, write_i386_iplt_stub, write_x86_64_iplt_stub,
};

#[derive(Clone, Copy)]
pub struct IpltLayout<'a> {
    pub ppc64_power10_stubs: bool,
    pub arch: Arch,
    pub arm_thumb: bool,
    pub outsecs: &'a [OutputSection],
    pub sections: IfuncSections,
    pub resolvers: &'a [u64],
    pub table: &'a bald_iplt_table::IpltTable,
    pub pic: bool,
    pub got_base: u64,
    /// The output claims IBT or BTI, so an address-taken stub needs a
    /// landing pad.
    pub ibt: bool,
    /// `--no-apply-dynamic-relocs`: the slots, which IRELATIVE fills, stay
    /// zero.
    pub unapplied: bool,
}

#[derive(Clone, Copy)]
pub struct VeneerLayout<'a> {
    /// PIE/shared or --pic-veneer: long XO branches keep the runtime load bias.
    pub pic: bool,
    /// LLD's position-dependent AArch64 stubs load an absolute target.
    pub aarch64_absolute: bool,
    pub ppc64_toc: u64,
    pub ppc64_tocs: &'a [u64],
    pub ppc64_save_restore: Option<u64>,
    pub ppc64_power10_stubs: bool,
    pub outsecs: &'a [OutputSection],
    pub veneers: &'a [Veneer],
    /// 32-bit ARM thunks (two-state entries) and ppc64 ones (by kind as
    /// well as target, see `bald_reloc_scan_ppc64_calls`) are not aarch64
    /// veneers.
    pub arch: Arch,
    /// Cortex-A53 erratum stubs, written once the moved instructions are
    /// relocated in place.
    pub patches: &'a [bald_aarch64_errata_types::Patch],
    /// 32-bit ARM's thunk code (see `BranchContext`).
    pub arm_thunks: bald_elf_arm::branch::ThunkStyle,
}

// Length calculation and emission must select the same architecture and payload.
enum PatchAction {
    PpcGot(u32),
    Arm(ArmPatch),
    Aarch64,
}
enum ArmPatch {
    Moved,
    V4bx,
    Vfp11,
    Stm32l4xx,
}

impl<'a> VeneerLayout<'a> {
    pub fn of(layout: &'a Layout<'_>) -> Self {
        Self {
            pic: layout.image.pie || layout.dynamic.shared || layout.target.arm.pic_veneer,
            aarch64_absolute: layout.target.arch.is_aarch64()
                && layout.target.lld
                && !(layout.image.pie || layout.dynamic.shared || layout.target.arm.pic_veneer),
            ppc64_toc: layout.synthetic.ppc64_toc,
            ppc64_tocs: layout.synthetic.ppc64_tocs.as_ref().map_or(&[], |tocs| &tocs.pointers),
            ppc64_save_restore: layout.synthetic.ppc64_save_restore,
            ppc64_power10_stubs: layout.target.ppc64_power10_stubs,
            outsecs: &layout.sections.outsecs,
            veneers: &layout.relocations.veneers,
            patches: &layout.relocations.erratum_patches,
            arch: layout.target.arch,
            arm_thunks: bald_elf_arm::branch::ThunkStyle::new(
                layout.target.arm_cpu_arch,
                layout.target.arm_m_profile,
                layout.image.pie || layout.dynamic.shared || layout.target.arm.pic_veneer,
            )
            .without_literals(layout.sections.outsecs.iter().any(|s| s.flags & 0x2000_0000 != 0)),
        }
    }

    /// Bytes `write` writes for `veneer`: code fill, which runs beside it,
    /// must leave exactly these alone.
    #[expect(clippy::wildcard_enum_match_arm)]
    pub fn veneer_len(&self, veneer: &Veneer) -> u64 {
        let (addr, target) = (veneer.address, veneer.target);
        if self.arch.is_ppc64() {
            if let Some(call) = bald_elf_ppc64::toc_switch::TocSwitch::of(target) {
                return call.len(addr, self.arch == Arch::Ppc64V1) as u64;
            }
            let (to, kind) = bald_elf_ppc64::thunk_parts(target);
            if let Some(len) = bald_output_plt_ppc64::copied_helper_len(
                to,
                kind,
                bald_elf_ppc64::ThunkPolicy {
                    toc: self.ppc64_toc,
                    power10: self.ppc64_power10_stubs,
                    save_restore: self.ppc64_save_restore,
                },
            ) {
                return len as u64;
            }
        }
        match self.arch {
            arch if arch.is_arm() => bald_elf_arm::branch::thunk_len(target, self.arm_thunks),
            Arch::Ppc32 => bald_elf_ppc32::THUNK_SIZE,
            Arch::Ppc64 | Arch::Ppc64Be => {
                let (to, kind) = bald_elf_ppc64::thunk_parts(target);
                bald_output_plt_ppc64::thunk_code_with_policy_in::<bald_elf_ppc64::V2>(
                    addr,
                    to,
                    kind,
                    bald_elf_ppc64::ThunkPolicy {
                        toc: self.ppc64_toc,
                        power10: self.ppc64_power10_stubs,
                        save_restore: self.ppc64_save_restore,
                    },
                )
                .1 as u64
            }
            Arch::Ppc64V1 => {
                let (to, kind) = bald_elf_ppc64::thunk_parts(target);
                bald_output_plt_ppc64::v1::thunk_code(addr, to, kind, 0).1 as u64
            }
            _ if self.aarch64_absolute && target & bald_veneer_pads::PAD_TAG == 0 => {
                if self.purecode(veneer) {
                    20
                } else {
                    16
                }
            }
            _ if target & bald_veneer_pads::PAD_TAG == 0
                && !(-(1 << 20)..(1 << 20)).contains(&((target & !0xfff).wrapping_sub(addr & !0xfff) as i64 >> 12)) =>
            {
                if self.purecode(veneer) {
                    bald_aarch64_encoding::thunk::xo_size(self.pic)
                } else {
                    24 + (addr & 4)
                }
            }
            _ => 16,
        }
    }

    fn purecode(&self, veneer: &Veneer) -> bool {
        veneer
            .section()
            .and_then(|s| self.outsecs.get(s.index()))
            .or_else(|| {
                self.outsecs.iter().find(|s| {
                    s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR
                        && (s.addr..s.addr + s.size).contains(&veneer.address)
                })
            })
            .is_some_and(|s| s.flags & 0x2000_0000 != 0)
    }

    /// Bytes `write` writes for an erratum patch's stub (see `veneer_len`).
    pub fn patch_len(&self, patch: &bald_aarch64_errata_types::Patch) -> u64 {
        match self.patch_action(patch.kind) {
            PatchAction::PpcGot(_) => 16,
            PatchAction::Aarch64 => bald_aarch64_errata::STUB_SIZE,
            PatchAction::Arm(arm) => match arm {
                ArmPatch::Moved | ArmPatch::V4bx => bald_arm_a8::STUB_SIZE,
                ArmPatch::Vfp11 => bald_arm_errata::vfp11::VENEER_SIZE,
                ArmPatch::Stm32l4xx => bald_arm_errata::stm32l4xx::VENEER_SIZE,
            },
        }
    }

    fn patch_action(&self, kind: PatchKind) -> PatchAction {
        let arm = match kind {
            PatchKind::PpcGot(got) => return PatchAction::PpcGot(got),
            PatchKind::Moved => ArmPatch::Moved,
            PatchKind::V4bx => ArmPatch::V4bx,
            PatchKind::Vfp11 => ArmPatch::Vfp11,
            PatchKind::Stm32l4xx => ArmPatch::Stm32l4xx,
        };
        if self.arch.is_arm() { PatchAction::Arm(arm) } else { PatchAction::Aarch64 }
    }
}

/// File offset of an address in executable code. Large non-allocated debug
/// sections also have address zero and can numerically cover a stub
/// address; they never own executable code.
fn code_offset(outsecs: &[OutputSection], addr: u64) -> Option<usize> {
    let sec = outsecs.iter().find(|s| {
        s.flags & (SHF_ALLOC | SHF_EXECINSTR) == SHF_ALLOC | SHF_EXECINSTR
            && !s.is_nobits()
            && addr >= s.addr
            && addr - s.addr < s.size
    })?;
    Some((sec.offset + (addr - sec.addr)).get() as usize)
}

/// File offset of `veneer`, in its own output section when it names one:
/// OVERLAY members share addresses.
pub fn veneer_offset(outsecs: &[OutputSection], veneer: &Veneer) -> Option<usize> {
    match veneer.section() {
        Some(section) => offset_in(outsecs, section.get(), veneer.address),
        None => code_offset(outsecs, veneer.address),
    }
}

/// File offset of `addr` in output section `section`, or with `u32::MAX`
/// in the code section there (see `code_offset`).
pub fn offset_in(outsecs: &[OutputSection], section: u32, addr: u64) -> Option<usize> {
    let Some(sec) = outsecs.get(section as usize) else {
        return code_offset(outsecs, addr);
    };
    let at = addr.checked_sub(sec.addr).filter(|&at| at < sec.size);
    Some((sec.offset + at.filter(|_| !sec.is_nobits())?).get() as usize)
}

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn write(
    par: &bald_par::Par,
    out: &mut ImageMut<'_>,
    debug_blobs: &[DebugBlob],
    outsecs: &[OutputSection],
    iplt: Option<IpltLayout<'_>>,
    veneers: VeneerLayout<'_>,
    notes: bald_output_notes::NoteLayout<'_>,
    linker_contents: &[(OutputSectionId, u64, u64)],
) -> anyhow::Result<()> {
    write_debug_blobs(par, out, outsecs, debug_blobs);
    if let Some(iplt) = iplt {
        let (stubs, slots) = (iplt.outsecs[iplt.sections.iplt].addr, iplt.outsecs[iplt.sections.igot].addr);
        // An RV64 stub's auipc pair reaches ±2 GiB, which a script can exceed.
        let auipc = stubs + if iplt.ibt { bald_riscv_encoding::PAD_SIZE } else { 0 };
        let reach = bald_riscv_encoding::stubs_reach(auipc, slots, iplt.resolvers.len() as u64);
        if matches!(iplt.arch, Arch::Riscv64 | Arch::Riscv64Be) && !reach {
            anyhow::bail!("the .iplt at {stubs:#x} cannot reach .igot at {slots:#x}");
        }
        let (stub_area, slot_area) = (&iplt.outsecs[iplt.sections.iplt], &iplt.outsecs[iplt.sections.igot]);
        // x86-64 stubs jump through a disp32, aarch64 ones load with ADRP:
        // a script can put the slots out of either's reach (GNU ld refuses
        // x86-64's: "PC-relative offset overflow in PLT entry").
        let reaches = if iplt.arch.is_x86_64() {
            bald_output_plt::reach::disp32(stub_area, slot_area)
        } else if matches!(iplt.arch, Arch::Aarch64 | Arch::Aarch64Be) {
            bald_output_plt::reach::adrp(stub_area, slot_area)
        } else {
            true
        };
        if !reaches {
            return Err(bald_error::unsupported(format!(
                "PC-relative offset overflow: the .iplt at {stubs:#x} cannot reach its slots at {slots:#x}"
            )));
        }
        write_iplt(par, out, iplt)?;
    }
    write_veneers(out, veneers)?;
    bald_output_notes::write_notes(out, notes, linker_contents);
    Ok(())
}

fn write_debug_blobs(
    par: &bald_par::Par,
    out: &mut ImageMut<'_>,
    outsecs: &[OutputSection],
    debug_blobs: &[DebugBlob],
) {
    // No copy jobs target compressed sections. Join the header and
    // compressed shards directly in the output, in stream order.
    for blob in debug_blobs {
        let off = outsecs[blob.section].offset.get() as usize;
        let dst = &mut out[off..off + blob.size() as usize];
        copy_parts(par, dst, &blob.parts);
    }
}

fn copy_parts(par: &bald_par::Par, mut dst: &mut [u8], parts: &[Vec<u8>]) {
    // Split only at shard boundaries. Parts have different encoded
    // lengths, so size the two disjoint destinations in bytes.
    if dst.len() >= 512 << 10 && parts.len() > 1 {
        let (left, right) = parts.split_at(parts.len() / 2);
        let (a, b) = dst.split_at_mut(left.iter().map(Vec::len).sum());
        par.join(|par| copy_parts(par, a, left), |par| copy_parts(par, b, right));
    } else {
        for part in parts {
            copy_bytes(dst.split_off_mut(..part.len()).unwrap(), part);
        }
    }
}

#[expect(clippy::wildcard_enum_match_arm)]
fn write_iplt(par: &bald_par::Par, out: &mut ImageMut<'_>, layout: IpltLayout<'_>) -> Result<(), Elf32RangeError> {
    // IFUNC machinery: .iplt stubs (jmp through .igot) and .igot initial
    // contents. The IRELATIVE records go in .rela.iplt for a static link
    // (crt processes them) or .rela.dyn for a dynamic/PIE link (ld.so does);
    // the latter is emitted in write_dynamic.
    let sections = layout.sections;
    let iplt = &layout.outsecs[sections.iplt];
    let igot = &layout.outsecs[sections.igot];
    // ppc32's stubs are PLT entries; everyone else's fit in 16 bytes.
    let stride = if layout.arch == Arch::Ppc32 {
        bald_elf_ppc32::PLT_ENTRY_SIZE
    } else if sections.pac {
        24
    } else {
        16
    };
    // A stub that is only called gets %ebx from its callers in this module.
    let every = sections.tail == IpltTail::AnyCaller(true);
    let some = sections.tail == IpltTail::AnyCaller(false);
    let any_caller = if some { layout.table.address_taken() } else { Vec::new() };
    for (i, &resolver) in layout.resolvers.iter().enumerate() {
        let stub_addr = iplt.addr + i as u64 * stride;
        // One slot per resolver, at the target's word size — or an ELFv1
        // descriptor, which the loader copies the resolver's choice into.
        let word = match layout.arch {
            Arch::Ppc64V1 => bald_elf_ppc64::V1_DESCRIPTOR,
            _ => layout.arch.got_entry_size(),
        };
        let slot_addr = igot.addr + i as u64 * word;
        let stub = (iplt.offset + i as u64 * stride).get() as usize;
        if layout.arch == Arch::Ppc32 {
            out[stub..stub + stride as usize].copy_from_slice(&bald_elf_ppc32::load_stub(stub_addr, slot_addr));
        } else if layout.arch == Arch::Ppc64V1 {
            bald_output_plt_ppc64::v1::write_iplt_stub(
                out,
                iplt,
                layout.resolvers.len(),
                i,
                slot_addr,
                layout.got_base,
            );
        } else if layout.arch == Arch::Ppc64Be {
            bald_output_plt_ppc64::write_iplt_stub::<bald_elf_ppc64::V2Be>(
                out,
                iplt,
                layout.resolvers.len(),
                i,
                slot_addr,
                layout.got_base,
                layout.ppc64_power10_stubs,
            );
        } else if layout.arch == Arch::Ppc64 {
            bald_output_plt_ppc64::write_iplt_stub::<bald_elf_ppc64::V2>(
                out,
                iplt,
                layout.resolvers.len(),
                i,
                slot_addr,
                layout.got_base,
                layout.ppc64_power10_stubs,
            );
        } else if layout.arch.is_riscv() {
            // The same stub as a lazy PLT entry, but loading the
            // resolver-filled .igot slot (`lw` on RV32).
            let distance = slot_addr as i64 - stub_addr as i64;
            let words = bald_riscv_encoding::plt_entry(distance, layout.arch.is_32bit(), layout.ibt);
            for (k, word) in words.into_iter().enumerate() {
                Le::put_at::<u32>(out, stub + k * 4, word);
            }
        } else if layout.arch.is_loongarch() {
            // The PLT entry's shape, loading the resolver-filled .igot slot.
            for (k, word) in
                bald_elf_loongarch::plt_entry(slot_addr, stub_addr, layout.arch.is_32bit()).iter().enumerate()
            {
                Le::put_at::<u32>(out, stub + k * 4, *word);
            }
        } else if layout.arch.is_aarch64() {
            // adrp x16, page(slot); ldr x17, [x16, #:lo12:slot];
            // add x16, x16, #:lo12:slot; br x17. A stub can be an IFUNC's
            // canonical address, so a BTI image opens it with `bti c` and
            // drops the `add` (no lazy resolver reads x16 here).
            let page_addr = stub_addr + u64::from(layout.ibt) * 4;
            let page = ((slot_addr as i64 & !0xfff) - (page_addr as i64 & !0xfff)) >> 12;
            let adrp = bald_aarch64_encoding::patch_adr(0x9000_0010, page); // adrp x16
            let ldr = 0xf940_0211 | ((((slot_addr & 0xfff) >> 3) as u32) << 10); // ldr x17,[x16,#lo12]
            let add = 0x9100_0210 | (((slot_addr & 0xfff) as u32) << 10); // add x16,x16,#lo12
            let br = 0xd61f_0220; // br x17
            let words = if sections.pac {
                if layout.ibt {
                    [bald_aarch64_encoding::BTI_C, adrp, ldr, add, bald_aarch64_encoding::AUTIA1716, br]
                } else {
                    [adrp, ldr, add, bald_aarch64_encoding::AUTIA1716, br, bald_aarch64_encoding::NOP]
                }
            } else if layout.ibt {
                [bald_aarch64_encoding::BTI_C, adrp, ldr, br, 0, 0]
            } else {
                [adrp, ldr, add, br, 0, 0]
            };
            for (k, word) in words.into_iter().take((stride / 4) as usize).enumerate() {
                Le::put_at::<u32>(out, stub + k * 4, word);
            }
        } else if layout.arch == Arch::S390x {
            // mold's PLT-GOT entry: larl %r1, slot; lg %r1, 0(%r1); br %r1.
            let larl = (slot_addr.wrapping_sub(stub_addr) as i64 >> 1) as u32;
            out[stub..stub + 16]
                .copy_from_slice(&[0xc0, 0x10, 0, 0, 0, 0, 0xe3, 0x10, 0x10, 0x00, 0x00, 0x04, 0x07, 0xf1, 0x00, 0x00]);
            Be::put_at::<u32>(out, stub + 2, larl);
        } else if layout.arch == Arch::Sparc64 {
            // A 16-byte canonical stub that calls a body past all the stubs;
            // see `bald_elf_sparc64::iplt_stub`.
            let count = layout.resolvers.len() as u64;
            let (at, stub_words, body_at, body) = bald_elf_sparc64::iplt_stub(iplt.addr, count, i as u64, slot_addr);
            let mut put = |at: u64, words: &[u32]| {
                for (k, word) in words.iter().enumerate() {
                    let o = (iplt.offset + at).get() as usize + k * 4;
                    Be::put_at::<u32>(out, o, *word);
                }
            };
            put(at, &stub_words);
            put(body_at, &body);
        } else if layout.arch.is_arm() && layout.arm_thumb {
            bald_output_plt::thumb::write_entry(out, stub, stub_addr, slot_addr);
        } else if layout.arch.is_arm() {
            // ARM code that loads the slot through a PC-relative literal,
            // mold's form: the stub is an IFUNC's canonical address, so it
            // starts with an ARM instruction, and Thumb callers `blx` it.
            // Code is little-endian in a BE8 image too; the literal is data.
            Le::put_at::<u32>(out, stub, 0xe59f_c004); // ldr ip, [pc, #4]
            Le::put_at::<u32>(out, stub + 4, 0xe08c_c00f); // add ip, ip, pc
            Le::put_at::<u32>(out, stub + 8, 0xe59c_f000); // ldr pc, [ip]
            let literal = slot_addr.wrapping_sub(stub_addr + 12) as u32;
            bald_elf_byteorder::write(out, stub + 12, 4, layout.arch.big_endian(), literal.into());
        } else if every || any_caller.get(i) == Some(&true) {
            let tail = iplt.addr + layout.resolvers.len() as u64 * 16;
            write_i386_any_caller_stub(&mut out[stub..stub + 16], layout.ibt, [stub_addr, slot_addr, tail]);
        } else if sections.tail == IpltTail::Retpoline {
            // `-z retpolineplt`: through the thunk past the stubs.
            let thunk = iplt.addr + layout.resolvers.len() as u64 * 16;
            let (code, ibt) = (&mut out[stub..stub + 16], layout.ibt);
            if layout.arch == Arch::X86 {
                let slot = if layout.pic { slot_addr.wrapping_sub(layout.got_base) } else { slot_addr };
                write_i386_iplt_stub(code, ibt, layout.pic, [stub_addr, slot, thunk]);
            } else {
                write_x86_64_iplt_stub(code, ibt, [stub_addr, slot_addr, thunk]);
            }
        } else if layout.arch == Arch::X86 {
            // i386 has no PC-relative addressing: the stub names
            // its slot outright in an absolute image, and reaches
            // it through the GOT base in %ebx in a PIC one — the
            // same two forms the PLT has.
            let at = stub + 4 * usize::from(layout.ibt);
            out[stub..at].copy_from_slice(&[0xf3, 0x0f, 0x1e, 0xfb][..at - stub]);
            out[at] = 0xff;
            if layout.pic {
                out[at + 1] = 0xa3; // jmp *disp(%ebx)
                Le::put_at::<u32>(out, at + 2, slot_addr.wrapping_sub(layout.got_base) as u32);
            } else {
                out[at + 1] = 0x25; // jmp *slot
                Le::put_at::<u32>(out, at + 2, slot_addr as u32);
            }
            out[at + 6..stub + 16].fill(0x90);
        } else {
            // [endbr64] ff 25 rel32: jmp *slot(%rip), then nop padding to
            // 16 bytes. A stub can be the canonical address of an IFUNC, so
            // an IBT image needs its landing pad.
            let at = stub + 4 * usize::from(layout.ibt);
            out[stub..at].copy_from_slice(&[0xf3, 0x0f, 0x1e, 0xfa][..at - stub]);
            out[at] = 0xff;
            out[at + 1] = 0x25;
            let next = stub_addr + (at - stub) as u64 + 6;
            Le::put_at::<u32>(out, at + 2, (slot_addr as i64 - next as i64) as u32);
            out[at + 6..stub + 16].fill(0x90);
        }
        // The slot starts as the resolver's address (the first word of an
        // ELFv1 descriptor): harmless before startup processing, and where a
        // REL record's addend lives. In the target's order directly.
        let slot_off = (igot.offset + i as u64 * word).get() as usize;
        let word = word.min(layout.arch.got_entry_size());
        let big = layout.arch.big_endian();
        if !layout.unapplied {
            bald_elf_byteorder::write(out, slot_off, word as usize, big, resolver);
        }
        if let Some(rela_sec) = sections.rela_iplt {
            let rela = &layout.outsecs[rela_sec];
            let r = Rela { r_offset: slot_addr, r_info: r_irelative(layout.arch) as u64, r_addend: resolver as i64 };
            if layout.arch.is_32bit() {
                // REL: the resolver address is already in the
                // slot above, which is where the startup code
                // reads it from. RV32 says it in its RELA addend.
                let off = (rela.offset + i as u64 * layout.arch.reloc_entry_size()).get() as usize;
                let len = bald_elf_abi::put_reloc32(
                    &mut out[off..off + layout.arch.reloc_entry_size() as usize],
                    &r,
                    layout.arch.uses_rela(),
                )?;
                if big {
                    swap_records(par, &mut out[off..off + len], reloc_fields(layout.arch));
                }
            } else {
                let off = (rela.offset + i as u64 * 24).get() as usize;
                out[off..off + 24].copy_from_slice(bytemuck::bytes_of(&r));
                if big {
                    swap_records(par, &mut out[off..off + 24], reloc_fields(layout.arch));
                }
            }
        }
    }
    if sections.tail != IpltTail::None {
        let thunk = (iplt.offset + layout.resolvers.len() as u64 * 16).get() as usize;
        let thunk = thunk..thunk + bald_x86_retpoline::IPLT_THUNK_SIZE as usize;
        if every || some {
            write_i386_any_caller_tail(&mut out[thunk]);
        } else {
            bald_x86_retpoline::write_iplt_thunk(&mut out[thunk], layout.arch.is_x86_64());
        }
    }
    Ok(())
}

fn write_veneers(out: &mut ImageMut<'_>, layout: VeneerLayout<'_>) -> anyhow::Result<()> {
    // AArch64 range-extension veneers: adrp x16, target; add x16, x16,
    // #:lo12:target; br x16. Reached from an out-of-range CALL26/JUMP26 that
    // the applier redirected here; the stub bridges the remaining distance
    // (up to ±4 GB). The file offset of each veneer address is found through
    // its (executable) output section.
    let toc = layout.ppc64_toc;
    for veneer in layout.veneers {
        let (addr, target) = (veneer.address, veneer.target);
        let Some(o) = veneer_offset(layout.outsecs, veneer) else {
            continue;
        };
        if layout.arch.is_arm() {
            let big = layout.arch.big_endian();
            let code = bald_elf_arm::branch::thunk_code(addr, target, big, layout.arm_thunks);
            out[o..o + code.len()].copy_from_slice(&code);
            continue;
        }
        if layout.arch == Arch::Ppc32 {
            let code = bald_elf_ppc32::branch_stub(addr, target);
            out[o..o + code.len()].copy_from_slice(&code);
            continue;
        }
        if layout.arch.is_ppc64() {
            if let Some(call) = bald_elf_ppc64::toc_switch::TocSwitch::of(target) {
                let code = if layout.arch == Arch::Ppc64V1 {
                    call.code::<bald_elf_ppc64::V1>(addr, layout.ppc64_tocs)
                } else if layout.arch.big_endian() {
                    call.code::<bald_elf_ppc64::V2Be>(addr, layout.ppc64_tocs)
                } else {
                    call.code::<bald_elf_ppc64::V2>(addr, layout.ppc64_tocs)
                };
                let Some((code, len)) = code else {
                    let to = call.address;
                    return Err(bald_error::message(
                        bald_error_core::ErrorKind::InvalidInput,
                        format!("the ppc64 thunk at {addr:#x} cannot reach {to:#x} from the TOC pointer"),
                    )
                    .into_anyhow());
                };
                out[o..o + len].copy_from_slice(&code[..len]);
                continue;
            }
            let (to, kind) = bald_elf_ppc64::thunk_parts(target);
            let policy = bald_elf_ppc64::ThunkPolicy {
                toc,
                power10: layout.ppc64_power10_stubs,
                save_restore: layout.ppc64_save_restore,
            };
            if let Some(len) = bald_output_plt_ppc64::copied_helper_len(to, kind, policy) {
                let big = layout.arch.big_endian();
                let v1 = layout.arch == Arch::Ppc64V1;
                bald_output_plt_ppc64::write_copied_helper(&mut out[o..o + len], to, kind, policy, big, v1);
                continue;
            }
            if !bald_output_plt_ppc64::thunk_reaches_with_policy(addr, to, kind, policy) {
                let how = if kind == 1 { "with a 34-bit PC-relative offset" } else { "from the TOC pointer" };
                return Err(bald_error::message(
                    bald_error_core::ErrorKind::InvalidInput,
                    format!(
                        "the ppc64 thunk at {addr:#x} cannot reach the call's target \
                         {to:#x} {how}: it is out of range"
                    ),
                )
                .into_anyhow());
            }
            let (code, len) = if layout.arch == Arch::Ppc64V1 {
                bald_output_plt_ppc64::v1::thunk_code(addr, to, kind, toc)
            } else if layout.arch == Arch::Ppc64Be {
                bald_output_plt_ppc64::thunk_code_with_policy_in::<bald_elf_ppc64::V2Be>(addr, to, kind, policy)
            } else {
                bald_output_plt_ppc64::thunk_code_with_policy_in::<bald_elf_ppc64::V2>(addr, to, kind, policy)
            };
            out[o..o + len].copy_from_slice(&code[..len]);
            continue;
        }
        // A BTI landing pad for a target without one: `bti c; b target`.
        if target & bald_veneer_pads::PAD_TAG != 0 {
            let code = bald_veneer_pads::pad_code(addr, target & !bald_veneer_pads::PAD_TAG);
            for (k, word) in code.into_iter().enumerate() {
                Le::put_at::<u32>(out, o + k * 4, word);
            }
            continue;
        }
        if layout.aarch64_absolute {
            if layout.purecode(veneer) {
                for (k, word) in
                    bald_aarch64_encoding::thunk::xo_words(addr, target, false)[..5].iter().copied().enumerate()
                {
                    Le::put_at::<u32>(out, o + k * 4, word);
                }
            } else {
                Le::put_at::<u32>(out, o, 0x5800_0050); // ldr x16, .+8
                Le::put_at::<u32>(out, o + 4, 0xd61f_0200); // br x16
                bald_elf_byteorder::write(out, o + 8, 8, layout.arch.big_endian(), target);
            }
            continue;
        }
        let page = (target & !0xfff).wrapping_sub(addr & !0xfff) as i64 >> 12;
        if !(-(1 << 20)..(1 << 20)).contains(&page) {
            if layout.purecode(veneer) {
                let words = bald_aarch64_encoding::thunk::xo_words(addr, target, layout.pic);
                let count = bald_aarch64_encoding::thunk::xo_size(layout.pic) as usize / 4;
                for (k, word) in words[..count].iter().copied().enumerate() {
                    Le::put_at::<u32>(out, o + k * 4, word);
                }
                continue;
            }
            // Veneers need only instruction alignment. Align the literal
            // independently for targets that enable strict data alignment.
            let literal = 16 + (addr as usize & 4);
            Le::put_at::<u32>(out, o, 0x5800_0010 | ((literal as u32) << 3)); // ldr x16
            Le::put_at::<u32>(out, o + 4, 0x1000_0011); // adr x17, .
            Le::put_at::<u32>(out, o + 8, 0x8b10_0230); // add x16, x17, x16
            Le::put_at::<u32>(out, o + 12, 0xd61f_0200); // br x16
            if literal == 20 {
                Le::put_at::<u32>(out, o + 16, bald_aarch64_encoding::NOP);
            }
            bald_elf_byteorder::write(out, o + literal, 8, layout.arch.big_endian(), target.wrapping_sub(addr + 4));
            continue;
        }
        Le::put_at::<u32>(out, o, bald_aarch64_encoding::patch_adr(0x9000_0010, page)); // adrp x16
        Le::put_at::<u32>(out, o + 4, 0x9100_0210 | (((target & 0xfff) as u32) << 10)); // add x16,x16,#lo12
        Le::put_at::<u32>(out, o + 8, 0xd61f_0200); // br x16
        Le::put_at::<u32>(out, o + 12, bald_aarch64_encoding::NOP); // nop (pad to 16)
    }
    // Cortex-A53 erratum stubs: each site's relocated instruction moves
    // to its stub, followed by a branch back, and the site branches there.
    for &patch in layout.patches {
        if let (Some(site), Some(stub)) =
            (offset_in(layout.outsecs, patch.section, patch.site), offset_in(layout.outsecs, patch.section, patch.stub))
        {
            match layout.patch_action(patch.kind) {
                PatchAction::PpcGot(got) => {
                    bald_reloc_scan_ppc32::protected::write_stub(out, (site, patch.site), (stub, patch.stub), got)?;
                }
                // 32-bit ARM's stubs make the site's branch or load themselves.
                // A big-endian site is still BE32 here (see `bald_arm_a8`).
                PatchAction::Arm(arm) => {
                    let (big, site, stub) = (layout.arch.big_endian(), (site, patch.site), (stub, patch.stub));
                    let (written, what) = match arm {
                        ArmPatch::Vfp11 => {
                            (bald_arm_errata::vfp11::write(out, site, stub, big), "VFP11 erratum veneer")
                        }
                        ArmPatch::Stm32l4xx => {
                            (bald_arm_errata::stm32l4xx::write(out, site, stub, big), "STM32L4xx erratum veneer")
                        }
                        ArmPatch::V4bx => {
                            (bald_arm_a8::write_v4bx(out, site, stub, big), "--fix-v4bx-interworking glue")
                        }
                        ArmPatch::Moved => (bald_arm_a8::write(out, site, stub, big), "Cortex-A8 erratum stub"),
                    };
                    if !written {
                        anyhow::bail!(
                            "cannot write the {what} at {:#x} for {:#x}: a branch is out of range \
                         or the instruction is not the one scanned",
                            patch.stub,
                            patch.site
                        );
                    }
                }
                PatchAction::Aarch64 => {
                    // The ADR fix where one reaches; otherwise (and under `=adrp`)
                    // the stub, which layout reserved in either case. An unused
                    // stub stays zero, as GNU ld leaves it, over a reused output too.
                    if patch.adr && bald_aarch64_errata::adr_fix(out, site, patch.site) {
                        out[stub..stub + bald_aarch64_errata::STUB_SIZE as usize].fill(0);
                    } else {
                        bald_aarch64_errata::write(out, site, stub, patch);
                    }
                }
            }
        }
    }
    Ok(())
}

/// The byte-swap layout of `arch`'s relocation records.
fn reloc_fields(arch: Arch) -> bald_elf_byteorder::Fields {
    let class = bald_elf_byteorder::Class::of(arch.is_32bit());
    if arch.uses_rela() { class.rela } else { class.rel }
}

/// `--emit-relocs` tables and a script's `BYTE`/`SHORT`/`LONG`/`QUAD` data,
/// both in the target's byte order.
pub fn write_auxiliary(
    par: &bald_par::Par,
    out: &mut [u8],
    arch: Arch,
    outsecs: &[OutputSection],
    emit_relocs: &[OutputRelocationSection],
    script_writes: &[ScriptWrite],
) -> anyhow::Result<()> {
    write_auxiliary_remapped(par, out, arch, outsecs, emit_relocs, script_writes, None, None)
}

type ExidxOffsets = Vec<(u64, Option<u64>)>;

#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn write_auxiliary_remapped(
    par: &bald_par::Par,
    out: &mut [u8],
    arch: Arch,
    outsecs: &[OutputSection],
    emit_relocs: &[OutputRelocationSection],
    script_writes: &[ScriptWrite],
    offsets: Option<&bald_par::Mutex<ExidxOffsets>>,
    stubs: Option<VeneerLayout<'_>>,
) -> anyhow::Result<()> {
    let offsets = offsets.filter(|_| arch.is_arm()).map(|m| m.with(|offsets| offsets.clone()));
    for relocations in emit_relocs {
        let section = &outsecs[relocations.section];
        let start = section.offset.get() as usize;
        let mut remapped;
        let entries =
            if outsecs[relocations.target].sh_type == 0x7000_0001 && offsets.as_ref().is_some_and(|m| !m.is_empty()) {
                let offsets = offsets.as_ref().unwrap();
                remapped = relocations.entries.to_vec();
                for entry in &mut remapped {
                    let old_offset = entry.r_offset;
                    if let Ok(index) = offsets.binary_search_by_key(&old_offset, |e| e.0) {
                        if let Some(offset) = offsets[index].1 {
                            entry.r_offset = offset;
                        } else {
                            entry.r_info = 0;
                        }
                    }
                }
                remapped.as_slice()
            } else {
                &relocations.entries[..]
            };
        let narrowed: Vec<Rel32>;
        let narrowed_rela: Vec<Rela32>;
        let bytes: &[u8] = if arch.is_32bit() && arch.uses_rela() {
            narrowed_rela = entries.iter().map(Rela32::try_from).collect::<std::result::Result<_, _>>()?;
            bytemuck::cast_slice(&narrowed_rela)
        } else if arch.is_32bit() {
            narrowed = entries.iter().map(Rel32::try_from).collect::<std::result::Result<_, _>>()?;
            bytemuck::cast_slice(&narrowed)
        } else {
            bytemuck::cast_slice(entries)
        };
        if start + bytes.len() <= out.len() {
            let table = &mut out[start..start + bytes.len()];
            bald_output_build::copy_section_bytes(par, table, bytes);
            if arch.big_endian() {
                swap_records(par, table, reloc_fields(arch));
            }
        }
    }

    // Linker-owned code is not a script hole, including a reservation before
    // an empty input. Use the writer's actual extents on every architecture.
    let mut reserved = stubs.map_or_else(Vec::new, |layout| {
        let veneers = layout.veneers.iter().filter_map(|veneer| {
            let at = veneer_offset(outsecs, veneer)?;
            Some((at, at + layout.veneer_len(veneer) as usize))
        });
        let patches = layout.patches.iter().filter_map(|patch| {
            let at = offset_in(outsecs, patch.section, patch.stub)?;
            Some((at, at + layout.patch_len(patch) as usize))
        });
        veneers.chain(patches).collect::<Vec<_>>()
    });
    reserved.sort_unstable();
    let mut count = 0;
    for index in 0..reserved.len() {
        let range = reserved[index];
        if count != 0 && range.0 <= reserved[count - 1].1 {
            reserved[count - 1].1 = reserved[count - 1].1.max(range.1);
        } else {
            reserved[count] = range;
            count += 1;
        }
    }
    reserved.truncate(count);
    for write in script_writes {
        let section = &outsecs[write.out_sec];
        if section.is_nobits() || write.pattern.is_empty() {
            continue;
        }
        let start = (section.offset + write.offset).get() as usize;
        let end = start + write.len as usize;
        if end > out.len() {
            continue;
        }
        // Stored in target order: data values turned for a big-endian
        // target, fill patterns most significant byte first everywhere.
        let pattern = &write.pattern;
        let mut at = start;
        let first = reserved.partition_point(|&(_, end)| end <= start);
        for &(from, to) in &reserved[first..] {
            if from >= end {
                break;
            }
            if from > at {
                fill_pattern(&mut out[at..from], pattern, (at - start) % pattern.len());
            }
            at = at.max(to).min(end);
        }
        fill_pattern(&mut out[at..end], pattern, (at - start) % pattern.len());
    }
    Ok(())
}

fn fill_pattern(table: &mut [u8], pattern: &[u8], phase: usize) {
    if pattern.len() == 1 {
        table.fill(pattern[0]);
        return;
    }
    let mut filled = pattern.len().min(table.len());
    let first = filled.min(pattern.len() - phase);
    table[..first].copy_from_slice(&pattern[phase..phase + first]);
    table[first..filled].copy_from_slice(&pattern[..filled - first]);
    while filled < table.len() {
        let count = filled.min(table.len() - filled);
        table.copy_within(..count, filled);
        filled += count;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use bald_address_domains::FileOffset;
    use bald_elf_arm::branch::ThunkStyle;

    #[test]
    fn debug_shards_keep_stream_order_and_leave_neighbouring_bytes_untouched() {
        let parts = vec![
            vec![0x11; 24],
            vec![0x22; 262_149],
            Vec::new(),
            vec![0x33; 262_121],
            vec![0x44; 17],
            vec![0x55; 524_289],
            vec![0x66; 131_079],
            vec![0x77; 7],
        ];
        let stream = parts.concat();
        let section = |offset, size| OutputSection {
            offset: FileOffset::new(offset),
            ..bald_test_support_output_section::section(b".debug_info", 0, bald_elf_types::SHT_PROGBITS, size, 8, 0)
        };
        let sections = [section(8, stream.len() as u64), section(0, 3)];
        let blobs = [
            DebugBlob { section: OutputSectionId::from_u32(0), parts },
            DebugBlob { section: OutputSectionId::from_u32(1), parts: vec![vec![1, 2, 3]] },
        ];
        let mut bytes = vec![0xa5; stream.len() + 16];
        bald_test_support_par::par(|par| write_debug_blobs(par, &mut ImageMut::new(&mut bytes), &sections, &blobs));
        assert_eq!(bytes[..3], [1, 2, 3]);
        assert_eq!(bytes[3..8], [0xa5; 5]);
        assert!(bytes[8..8 + stream.len()] == stream);
        assert_eq!(bytes[8 + stream.len()..], [0xa5; 8]);
    }

    #[test]
    fn veneers_ignore_debug_ranges_and_write_the_entire_stub() {
        let section = |name: &[u8], flags, addr, offset, size| OutputSection {
            inputs: bald_output_section_bits::HostedInputs::NONE,
            offset,
            ..bald_test_support_output_section::section(name, flags, bald_elf_types::SHT_PROGBITS, size, 4, addr)
        };
        // As in Chrome ARM64, the debug range precedes a later executable
        // section in the internal table and numerically covers its address.
        let sections = [
            section(b".debug_gnu_pubnames", 0, 0, FileOffset::new(64), 256),
            section(b"malloc_hook", SHF_ALLOC | SHF_EXECINSTR, 128, FileOffset::new(0), 32),
        ];
        let mut bytes = vec![0xa5; 320];
        write_veneers(
            &mut ImageMut::new(&mut bytes),
            VeneerLayout {
                pic: false,
                aarch64_absolute: false,
                ppc64_toc: 0x8000,
                ppc64_tocs: &[],
                ppc64_save_restore: None,
                ppc64_power10_stubs: true,
                outsecs: &sections,
                veneers: &[Veneer::new(128, 4096)],
                arch: Arch::Aarch64,
                patches: &[],
                arm_thunks: ThunkStyle::Interworking,
            },
        )
        .unwrap();
        let words: Vec<u32> = bytes[..16].as_chunks::<4>().0.iter().map(|word| u32::from_le_bytes(*word)).collect();
        assert_eq!(words, [0xb000_0010, 0x9100_0210, 0xd61f_0200, bald_aarch64_encoding::NOP]);
        assert!(bytes[16..].iter().all(|&byte| byte == 0xa5));
    }

    /// The bytes code fill leaves alone for each veneer and erratum stub are
    /// the ones written: a 20-byte pre-ARMv7 thunk or a 12-byte v4bx glue
    /// counted as 16 or 8 had its last word turned into a no-op whenever
    /// the fill ran after the writer beside it.
    #[test]
    fn veneer_and_patch_lengths_cover_what_is_written() {
        use bald_aarch64_errata_types::Patch;
        let sections = [OutputSection {
            inputs: bald_output_section_bits::HostedInputs::NONE,
            ..bald_test_support_output_section::section(
                b".text",
                SHF_ALLOC | SHF_EXECINSTR,
                bald_elf_types::SHT_PROGBITS,
                256,
                4,
                0x1000,
            )
        }];
        // The highest byte at or after the stub (offset 64) that `write`
        // touches, whatever was there before.
        let written = |arch, style, veneers: &[Veneer], patches: &[Patch], site: &[u8]| {
            let layout = VeneerLayout {
                pic: false,
                aarch64_absolute: false,
                ppc64_toc: 0x8000,
                ppc64_tocs: &[],
                ppc64_save_restore: None,
                ppc64_power10_stubs: true,
                outsecs: &sections,
                veneers,
                arch,
                patches,
                arm_thunks: style,
            };
            let extent = [0xa5, 0x5a].map(|fill| {
                let mut bytes = vec![fill; 256];
                bytes[..site.len()].copy_from_slice(site);
                write_veneers(&mut ImageMut::new(&mut bytes), layout).unwrap();
                bytes[64..].iter().rposition(|&b| b != fill).map_or(0, |at| at + 1)
            });
            let len = veneers
                .iter()
                .map(|veneer| layout.veneer_len(veneer))
                .chain(patches.iter().map(|patch| layout.patch_len(patch)))
                .sum::<u64>();
            (extent[0].max(extent[1]) as u64, len)
        };
        let tlsdesc = bald_elf_arm::branch::TLSDESC_TRAMPOLINE;
        let (interworking, pre_v7) = (ThunkStyle::Interworking, ThunkStyle::PreV7);
        for (arch, style, target) in [
            (Arch::Arm, pre_v7, 0x1001),
            (Arch::Arm, interworking, 0x1001),
            (Arch::Arm, pre_v7, tlsdesc),
            (Arch::ArmBe, pre_v7, 0x1000),
            (Arch::Arm, ThunkStyle::ThumbMovw { pic: false }, 0x1001),
            (Arch::Arm, ThunkStyle::ThumbMovw { pic: true }, 0x1001),
            (Arch::Arm, ThunkStyle::ThumbV6m { pic: false }, 0x1001),
            (Arch::Arm, ThunkStyle::ThumbV6m { pic: true }, 0x1001),
            (Arch::Ppc32, interworking, 0x1000),
            (Arch::Ppc64, interworking, 0x1000),
            (Arch::Ppc64, interworking, 0x1001),
            (Arch::Ppc64V1, interworking, 0x1000),
            (Arch::Aarch64, interworking, 0x1000),
        ] {
            let (extent, len) = written(arch, style, &[Veneer::new(0x1040, target)], &[], &[]);
            assert_eq!(extent, len, "{arch:?} {style:?} {target:#x}");
            if arch.is_arm() {
                assert!(len <= style.slot(), "{style:?}");
            }
        }
        let thumb = |insn: u32| [(insn >> 16) as u16, insn as u16].map(u16::to_le_bytes).concat();
        for (kind, site) in [
            (PatchKind::V4bx, 0xe12f_ff10u32.to_le_bytes().to_vec()), // bx r0
            (PatchKind::Vfp11, 0xee20_0a20u32.to_le_bytes().to_vec()), // vmul.f32
            (PatchKind::Stm32l4xx, thumb(0xecb0_0b10)),               // vldmia r0!, {d0-d7}
            (PatchKind::Stm32l4xx, thumb(0xe890_1ffe)),               // ldmia r0, {r1-r12}
            (PatchKind::Moved, thumb(0xf000_b800)),                   // b.w .+4
        ] {
            let patch = Patch { site: 0x1000, stub: 0x1040, adr: false, kind, section: u32::MAX };
            let (extent, len) = written(Arch::Arm, interworking, &[], &[patch], &site);
            assert_eq!(extent, len, "{kind:?}");
        }
    }
}
