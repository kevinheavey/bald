use bald_elf_arch_dynamic::{SH4_ABSOLUTE_PLT0_SIZE, plt_entry_size, plt0_size};
use bald_elf_types::{Arch, SHF_ALLOC, SHF_EXECINSTR, SHF_WRITE, SHT_PROGBITS, SHT_REL, SHT_RELA};
use bald_iplt_table::IpltTable;
use bald_layout_dyn_got::IfuncRouting;
use bald_layout_merge_types::OutputSectionId;
use bald_layout_script_types::OutSecs;
use bald_layout_types::{DynamicMetadata, GlobalSet, PltSections};
use bald_script_claim::Claim;

/// The PLT's relocation section and, when there are entries, its sections.
#[derive(Clone, Copy, Default)]
pub struct PltLayout {
    pub relocations: Option<OutputSectionId>,
    pub sections: Option<PltSections>,
}

/// What the PLT's entries guard against: landing pads (IBT, BTI) and
/// AArch64 pointer authentication.
#[derive(Clone, Copy)]
pub struct PltProtection {
    pub pads: bool,
    /// A GNU shared library whose code all reaches the PLT needs BTI on PLT0
    /// only. A veneer's `br` to an entry needs a pad, and so does an address
    /// an executable takes.
    pub aarch64_near: bool,
    pub pac: bool,
    /// ARM `--long-plt`: four ARM instructions reach any `.got.plt` slot.
    pub arm_long: bool,
    pub arm_thumb: bool,
    pub ppc64_power10_stubs: bool,
    /// `-z retpolineplt` (x86 only), which takes the place of landing pads
    /// as in lld; under `bind_now` x86-64's entries have no lazy path.
    pub retpoline: bool,
    pub bind_now: bool,
    /// A shared library or PIE, whose SH-4 PLT0 computes its own address.
    pub pic: bool,
    /// GNU ARM combines the PLT header/slots and normal entries in .got.
    pub arm_got: bool,
}

/// ARM's default script collects PLT slots into `.got`. An explicit script
/// can claim the linker-created `.got.plt` input into another output instead.
pub fn gnu_arm_combined_got(script: Option<&bald_script_sections::Sections>) -> bool {
    script.is_none_or(|script| match script.place(script.linker_file(), b".got.plt", SHF_ALLOC | SHF_WRITE) {
        None => true,
        Some(bald_script_sections::Place::Into { name, .. }) => name == b".got",
        Some(bald_script_sections::Place::Discard) => false,
    })
}

/// Size `.rel[a].plt` and the PLT's code and slot sections.
pub fn configure_plt_relocations(
    metadata: &DynamicMetadata,
    outsecs: &mut OutSecs,
    iplt: &IpltTable,
    routing: IfuncRouting,
    arch: Arch,
    protection: PltProtection,
    tlsdesc_count: u64,
) -> PltLayout {
    let x86 = arch.is_x86_family();
    let retpoline = protection.retpoline && x86;
    let ibt = protection.pads && !retpoline;
    let ifunc_count = if routing.in_jmprel { iplt.keys.len() as u64 } else { 0 };
    let plt_count = metadata.plt_syms.len() as u64;
    let records = plt_count + ifunc_count + tlsdesc_count;
    if records == 0 {
        return PltLayout::default();
    }
    let rela_plt = relocation_table(outsecs, arch, records);
    let entries = plt_count != 0 || tlsdesc_count != 0 && !protection.bind_now;
    if !entries {
        return PltLayout { relocations: Some(rela_plt), sections: None };
    }
    // SPARC's loader binds a symbol by rewriting its PLT entry's code, so its
    // `.plt` is writable.
    let sparc = arch == Arch::Sparc64;
    let plt_flags =
        SHF_ALLOC | SHF_EXECINSTR | if sparc { SHF_WRITE } else { 0 } | aarch64_purecode(arch, metadata.lld);
    // PowerPC's names are GNU ld's (ppc64, and ppc32's secure PLT): the
    // call stubs and lazy-binding resolver are `.glink`, which ld's scripts
    // put in `.text`, and `.plt` is the psABI's table of loader-filled
    // slots (the `.got.plt` of other targets), RELRO under `-z now`.
    let gnu_ppc = arch.is_ppc64() || arch == Arch::Ppc32;
    let split_ibt = x86 && ibt;
    let lazy = if split_ibt { Some(lazy_entries(outsecs, plt_flags, plt_count)) } else { None };
    // AArch64's `bti c` and `autia1716` do not fit the 16-byte entry; like
    // GNU ld, every entry then takes 24 bytes.
    let aarch64 = arch.is_aarch64();
    let entry_pads = ibt && !(aarch64 && protection.aarch64_near);
    let sizes = if retpoline {
        let (header, entry) = bald_x86_retpoline::plt_geometry(arch.is_x86_64(), protection.bind_now);
        EntrySizes { header, stub: 0, entry }
    } else if split_ibt {
        EntrySizes { header: 0, stub: 0, entry: 16 }
    } else {
        entry_sizes(arch, protection, plt_count, aarch64 && (entry_pads || protection.pac))
    };
    let code_name = if split_ibt {
        b".plt.sec".as_slice()
    } else if gnu_ppc {
        b".glink".as_slice()
    } else {
        b".plt".as_slice()
    };
    let payload_alignment =
        if protection.arm_got || !metadata.lld && (matches!(arch, Arch::S390x | Arch::M68k) || arch.is_sh4()) {
            4
        } else {
            16
        };
    let plt = outsecs.get_payload_sec(code_name, plt_flags, SHT_PROGBITS);
    let section = &mut outsecs.secs[plt];
    section.flags |= plt_flags;
    section.size = sizes.header - sizes.stub + plt_count * sizes.entry;
    section.set_generated_alignment(payload_alignment);
    // The x86 backends record each PLT's entry size, as ld.lld does here
    // (LLD #168720). GNU ld gave i386's lazy PLT 4, as UnixWare did, though
    // its entries are 16 bytes (GNU ld PR 33369).
    if x86 {
        section.entsize = sizes.entry;
    }
    if matches!(arch, Arch::Ppc64 | Arch::Ppc64Be) {
        section.size += bald_elf_ppc64::plt_notoc_shift(plt_count)
            + if protection.ppc64_power10_stubs && is_empty(&metadata.canonical_plts) { 0 } else { 32 };
    }
    // It doubles as the `.got.plt` the other targets keep: DT_PLTGOT names it.
    if sparc {
        section.set_generated_alignment(256);
        return PltLayout {
            relocations: Some(rela_plt),
            sections: Some(PltSections {
                lazy: None,
                code: plt,
                got: plt,
                relocations: rela_plt,
                header_size: sizes.header,
                entry_size: sizes.entry,
                ibt: false,
                header_ibt: false,
                pac: false,
                retpoline: false,
                thumb: false,
                tlsdesc: false,
            }),
        };
    }
    let table_name = if gnu_ppc {
        b".plt".as_slice()
    } else if protection.arm_got {
        b".got".as_slice()
    } else {
        b".got.plt".as_slice()
    };
    let got_plt = slot_table(outsecs, table_name, (arch, gnu_ppc, x86 && !metadata.lld), plt_count);
    PltLayout {
        relocations: Some(rela_plt),
        sections: Some(PltSections {
            lazy,
            code: plt,
            got: got_plt,
            relocations: rela_plt,
            header_size: sizes.header,
            entry_size: sizes.entry,
            ibt: entry_pads && (aarch64 || x86 || arch.is_riscv()),
            header_ibt: ibt && (aarch64 || x86),
            pac: protection.pac && aarch64,
            retpoline,
            thumb: arch.is_arm() && protection.arm_thumb,
            tlsdesc: false,
        }),
    }
}

fn is_empty(names: &GlobalSet) -> bool {
    match names {
        GlobalSet::Sparse(set) => set.is_empty(),
        GlobalSet::Dense(flags) => flags.iter().all(|&member| member == 0),
    }
}

/// `.rel[a].plt` for `count` records.
#[inline(always)]
fn relocation_table(outsecs: &mut OutSecs, arch: Arch, count: u64) -> OutputSectionId {
    let (name, section_type) =
        if arch.uses_rela() { (b".rela.plt".as_slice(), SHT_RELA) } else { (b".rel.plt".as_slice(), SHT_REL) };
    let id = outsecs.get_payload_sec(name, SHF_ALLOC, section_type);
    let section = &mut outsecs.secs[id];
    section.size = count * arch.reloc_entry_size();
    section.set_generated_alignment(arch.word_size());
    id
}

/// With IBT, x86's `.plt` holds only the header and the lazy path of each entry. The code calls `.plt.sec`.
#[inline(always)]
fn lazy_entries(outsecs: &mut OutSecs, plt_flags: u64, plt_count: u64) -> OutputSectionId {
    let id = outsecs.get_payload_sec(b".plt", plt_flags, SHT_PROGBITS);
    let section = &mut outsecs.secs[id];
    section.size = 16 + plt_count * 16;
    section.set_generated_alignment(16);
    section.entsize = 16;
    id
}

struct EntrySizes {
    header: u64,
    /// An ARM entry opens with a 4-byte Thumb stub; the entry's address, which
    /// is also an import's canonical address, is the ARM code after it. The header counts one.
    stub: u64,
    entry: u64,
}

/// The sizes without a retpoline and without x86's IBT.
#[expect(clippy::wildcard_enum_match_arm)]
#[inline(always)]
fn entry_sizes(arch: Arch, protection: PltProtection, plt_count: u64, guarded: bool) -> EntrySizes {
    let stub = if arch.is_arm() && !protection.arm_thumb { 4 } else { 0 };
    let header = match arch {
        Arch::Arm | Arch::ArmBe if protection.arm_thumb => 32,
        // ppc64's header carries a lazy-binding stub per entry, and its call
        // stubs are repeated for Power10 callers after the ordinary ones.
        Arch::Ppc64 | Arch::Ppc64Be => bald_elf_ppc64::plt_header_size(plt_count),
        Arch::Ppc64V1 => bald_elf_ppc64::v1_plt_header_size(plt_count),
        Arch::Sh4 | Arch::Sh4Be if !protection.pic => SH4_ABSOLUTE_PLT0_SIZE,
        _ => plt0_size(arch) + stub,
    };
    let entry = if guarded {
        24
    } else if arch.is_arm() {
        use bald_layout_types::ArmPlt;
        let form =
            if protection.arm_thumb { ArmPlt::Thumb } else { ArmPlt::Interworking { long: protection.arm_long } };
        form.entry_size()
    } else {
        plt_entry_size(arch)
    };
    EntrySizes { header, stub, entry }
}

/// The words that the loader fills with the addresses that the entries call, behind its own ones.
#[expect(clippy::wildcard_enum_match_arm)]
#[inline(always)]
fn slot_table(
    outsecs: &mut OutSecs,
    name: &[u8],
    (arch, gnu_ppc, gnu_x86): (Arch, bool, bool),
    plt_count: u64,
) -> OutputSectionId {
    let id = outsecs.get_payload_sec(name, SHF_ALLOC | SHF_WRITE, SHT_PROGBITS);
    let section = &mut outsecs.secs[id];
    section.flags |= SHF_ALLOC | SHF_WRITE;
    section.inputs.set_lazy_binding_slots::<true>();
    if gnu_ppc {
        // A script's `.plt : { *(.plt) }` made it with the flags other
        // targets' `.plt` has; ppc64's holds data, not code.
        section.flags = section.flags & !SHF_EXECINSTR | SHF_WRITE;
    }
    let word = arch.got_entry_size();
    section.size = match arch {
        // Descriptors, not words.
        Arch::Ppc64V1 => bald_elf_ppc64::v1_got_plt_size(plt_count),
        _ => (arch.got_plt_reserved() + plt_count) * word,
    };
    section.set_generated_alignment(word);
    if gnu_x86 {
        section.entsize = word;
    }
    id
}

/// Reserve the loader's GOT/PLT words without call entries. `loader_fills`:
/// DT_JMPREL exists for IRELATIVE records alone, and glibc then reads
/// DT_PLTGOT, and on LoongArch and RISC-V writes the words it names.
/// uClibc-ng's SH-4 loader, an image without a PLT, finds `_DYNAMIC` in the
/// first word.
#[cold]
pub fn configure_reserved_got_plt(
    outsecs: &mut OutSecs,
    arch: Arch,
    gnu: bool,
    loader_fills: bool,
    script: Option<&bald_script_sections::Sections>,
) -> Option<OutputSectionId> {
    if !(arch.is_x86_family() || arch.is_sh4() || gnu && arch.is_aarch64() || loader_fills)
        || script.is_some_and(|script| {
            matches!(
                script.place(script.linker_file(), b".got.plt", SHF_ALLOC | SHF_WRITE),
                Some(bald_script_sections::Place::Discard)
            )
        })
    {
        return None;
    }
    let id = outsecs.get_payload_sec(b".got.plt", SHF_ALLOC | SHF_WRITE, SHT_PROGBITS);
    let section = &mut outsecs.secs[id];
    section.flags |= SHF_ALLOC | SHF_WRITE;
    let payload_alignment = arch.got_entry_size();
    section.size = arch.got_plt_reserved() * payload_alignment;
    if gnu && arch.is_x86_64() {
        section.entsize = payload_alignment;
    }
    section.set_generated_alignment(payload_alignment);
    Some(id)
}

/// lld marks AArch64's `.plt` and `.iplt` SHF_AARCH64_PURECODE: their
/// entries only load from `.got.plt`.
fn aarch64_purecode(arch: Arch, lld: bool) -> u64 {
    if lld && arch.is_aarch64() { 0x2000_0000 } else { 0 }
}
