#![cfg(kani)]

use bald_elf_types::Arch;
use bald_got_key::{GotEntry, GotTarget};
use bald_got_types::GotTable;
use bald_input_types::{FileId, GlobalId, SectionRelocationId};
use bald_layout_dyn_init::configure_dynamic_flags;

#[derive(Clone, Copy, kani::Arbitrary)]
enum Slot {
    Address,
    Descriptor,
    PositiveOffset,
    SiteOffset,
    NegativeOffset,
}

impl Slot {
    fn entry(self) -> GotEntry {
        let global = GotTarget::Global(GlobalId::from_usize_unchecked(0));
        match self {
            Self::Address => GotEntry::Addr(global),
            Self::Descriptor => GotEntry::TlsDesc(global),
            Self::PositiveOffset => GotEntry::TpOff(global),
            Self::SiteOffset => {
                GotEntry::TpOffAt(FileId::from_usize_unchecked(0), SectionRelocationId::from_usize_unchecked(0, 0))
            }
            Self::NegativeOffset => GotEntry::NegTpOff(global),
        }
    }

    fn needs_static_tls(self) -> bool {
        matches!(self, Self::PositiveOffset | Self::NegativeOffset | Self::SiteOffset)
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn dynamic_flags_preserve_requests_and_apply_driver_and_tls_policy() {
    use Arch::{
        Aarch64, Aarch64Be, Amdgpu, Arm, ArmBe, LoongArch32, LoongArch64, M68k, Ppc32, Ppc64, Ppc64Be, Ppc64V1,
        Riscv32, Riscv32Be, Riscv64, Riscv64Be, S390x, Sh4, Sh4Be, Sparc64, X32, X86, X86_64,
    };
    let arches = [
        X86_64,
        X32,
        X86,
        Aarch64,
        Aarch64Be,
        Arm,
        ArmBe,
        Riscv32,
        Riscv32Be,
        Riscv64,
        Riscv64Be,
        LoongArch32,
        LoongArch64,
        M68k,
        Ppc32,
        Ppc64,
        Ppc64Be,
        Ppc64V1,
        S390x,
        Sh4,
        Sh4Be,
        Sparc64,
        Amdgpu,
    ];
    let arch = arches[kani::any_where(|i: &usize| *i < arches.len())];
    let (shared, pie, lld, now, symbolic): (bool, bool, bool, bool, bool) = kani::any();
    let old: u64 = kani::any::<u64>() & !0x1a; // Binding and static-TLS bits are synthesized here.
    let modern: u64 = kani::any::<u64>() & !0x0800_0001; // NOW and PIE.
    let slots: [Option<Slot>; 2] = kani::any();
    let mut got = GotTable::new(arch);
    let mut static_tls = false;
    for slot in slots.into_iter().flatten() {
        let entry = slot.entry();
        got.entries.push((entry, got.size));
        got.size += entry.size(got.word);
        static_tls |= slot.needs_static_tls();
    }
    let (flags, flags1) = configure_dynamic_flags(&got, (shared, pie, lld, arch), now, symbolic, old, modern);
    let tls_allowed = match arch {
        Aarch64 | Aarch64Be => shared && lld,
        Sh4 | Sh4Be | LoongArch32 | LoongArch64 => shared || pie && !lld,
        X86 | X86_64 | X32 | Amdgpu | Arm | ArmBe | Riscv32 | Riscv32Be | Riscv64 | Riscv64Be | M68k | Ppc32
        | Ppc64 | Ppc64Be | Ppc64V1 | S390x | Sparc64 => shared,
    };
    assert_eq!(flags & !0x1a, old);
    assert_eq!(flags & 2 != 0, symbolic);
    assert_eq!(flags & 8 != 0, now);
    assert_eq!(flags & 16 != 0, static_tls && tls_allowed);
    assert_eq!(flags1 & 1 != 0, now);
    assert_eq!(flags1 & 0x0800_0000 != 0, pie && !shared);
    // NODELETE, INITFIRST and NOOPEN are restricted to DSOs by GNU ld.
    assert_eq!(flags1 & 0x68, if lld || shared { modern & 0x68 } else { 0 });
    assert_eq!(flags1 & !0x0800_0069, modern & !0x68);
    kani::cover!(pie && !shared && !lld && flags & 16 != 0 && modern & 0x68 != 0);
    kani::cover!(shared && !lld && matches!(arch, Aarch64 | Aarch64Be) && static_tls && flags & 16 == 0);
}
