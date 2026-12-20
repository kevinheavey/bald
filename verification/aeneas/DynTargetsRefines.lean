import ElfTypes
import ElfArchDynamic
import DynWireMir

/-! The two Cargo extractions give Arch separate Lean names. Match every
constructor in both directions so adding a new target requires a case here.
The model chooses fixture flags and whether the jump slot is one data word. -/
open Aeneas Aeneas.Std Result
namespace Relr.Dynamic.Wire.Extracted

abbrev TypeArch := bald_elf_types.Arch
abbrev CodeArch := bald_elf_arch_dynamic.bald_elf_types.Arch

def fromRust : TypeArch → Layout
  | .X86_64 => layout .X86_64 | .X86 => layout .X86
  | .Aarch64 => layout .Aarch64 | .Aarch64Be => layout .Aarch64Be
  | .Arm => layout .Arm | .ArmBe => layout .ArmBe
  | .Riscv64 => layout .Riscv64 | .Riscv64Be => layout .Riscv64Be
  | .Riscv32 => layout .Riscv32 | .Riscv32Be => layout .Riscv32Be
  | .Sh4 => layout .Sh4 | .Sh4Be => layout .Sh4Be | .S390x => layout .S390x
  | .LoongArch64 => layout .LoongArch64 | .LoongArch32 => layout .LoongArch32
  | .Ppc64 => layout .Ppc64 | .Ppc64Be => layout .Ppc64Be | .Ppc64V1 => layout .Ppc64V1
  | .Ppc32 => layout .Ppc32 | .Sparc64 => layout .Sparc64 | .M68k => layout .M68k
  | .Amdgpu => device
  | .X32 => x32

def platform : Arch → CodeArch
  | .X86_64 => .X86_64 | .X86 => .X86
  | .Aarch64 => .Aarch64 | .Aarch64Be => .Aarch64Be
  | .Arm => .Arm | .ArmBe => .ArmBe
  | .Riscv64 => .Riscv64 | .Riscv64Be => .Riscv64Be
  | .Riscv32 => .Riscv32 | .Riscv32Be => .Riscv32Be
  | .Sh4 => .Sh4 | .Sh4Be => .Sh4Be | .S390x => .S390x
  | .LoongArch64 => .LoongArch64 | .LoongArch32 => .LoongArch32
  | .Ppc64 => .Ppc64 | .Ppc64Be => .Ppc64Be | .Ppc64V1 => .Ppc64V1
  | .Ppc32 => .Ppc32 | .Sparc64 => .Sparc64 | .M68k => .M68k

def dimensions (a : TypeArch) : Result (Nat × Nat × Bool × Bool × Nat) := do
  let m ← a.e_machine
  let w ← a.word_size
  let b ← a.big_endian
  let rela ← a.uses_rela
  let s ← a.reloc_entry_size
  ok (m.val,w.val,b,!rela,s.val)

set_option maxHeartbeats 3000000 in
theorem formats (a : TypeArch) :
    let l := fromRust a
    dimensions a = ok (l.machine,l.t.width,l.t.be,l.t.rel,l.step) := by
  cases a <;> simp [dimensions, bald_elf_types.Arch.e_machine, bald_elf_types.Arch.big_endian,
    bald_elf_types.Arch.word_size, bald_elf_types.Arch.is_32bit, bald_elf_types.Arch.uses_rela,
    bald_elf_types.Arch.reloc_entry_size, bald_elf_types.Arch.reloc_format] <;>
    repeat' first | apply And.intro | rfl'

theorem got_width (a : TypeArch) :
    let w := match a with | .X32 => 8 | _ => (fromRust a).t.width
    (a.got_entry_size >>= fun n => ok n.val) = ok w := by
  cases a <;> simp [bald_elf_types.Arch.got_entry_size, bald_elf_types.Arch.word_size,
    bald_elf_types.Arch.is_32bit] <;> rfl'

theorem x86_family (a : TypeArch) :
    a.is_x86_family = ok (match a with | .X86 | .X86_64 | .X32 => true | _ => false) := by
  cases a <;> simp [bald_elf_types.Arch.is_x86_family, bald_elf_types.Arch.is_x86_64]

open bald_elf_arch_dynamic

def entries (a : CodeArch) (base : Abi.Target) : Result (Abi.Target × Parity.Codes) := do
  let relative ← r_relative a
  let absolute ← r_abs64 a
  let glob ← r_glob_dat a
  let jump ← r_jump_slot a
  let copy ← r_copy a
  let irel ← r_irelative a
  let tpoff ← r_tpoff64 a
  let desc ← r_tlsdesc a
  let modId ← r_dtpmod a
  let dtpoff ← r_dtpoff a
  let bias ← dtv_bias a
  ok ({base with relative := relative.val, absolute := absolute.val, glob := glob.val, jump := jump.val},
    ⟨copy.val,irel.val,tpoff.val,desc.val,modId.val,dtpoff.val,bias.val⟩)

set_option maxHeartbeats 4000000 in
theorem codes (a : Arch) :
    let l := layout a
    entries (platform a) l.t = ok (l.t,l.codes) := by
  cases a <;> simp only [entries,platform,r_relative,r_abs64,r_glob_dat,r_jump_slot,r_copy,
    r_irelative,r_tpoff64,r_tlsdesc,r_dtpmod,r_dtpoff,dtv_bias,dynamic,LOONGARCH64,LOONGARCH32,loongarch,
    bald_elf_loongarch.r_word, bald_elf_loongarch.r_tpoff, bald_elf_loongarch.r_tlsdesc,
    bald_elf_loongarch.r_dtpmod, bald_elf_loongarch.r_dtpoff,ite_false,ite_true,
    Bool.false_eq_true,bind_ok] <;> rfl'

theorem device_codes :
    entries .Amdgpu device.t = ok (device.t,device.codes) := by
  simp only [entries,r_relative,r_abs64,r_glob_dat,r_jump_slot,r_copy,
    r_irelative,r_tpoff64,r_tlsdesc,r_dtpmod,r_dtpoff,dtv_bias,dynamic,bind_ok]
  rfl'

theorem x32_codes :
    entries .X32 x32.t = ok (x32.t,x32.codes) := by
  simp only [entries,r_relative,r_abs64,r_glob_dat,r_jump_slot,r_copy,
    r_irelative,r_tpoff64,r_tlsdesc,r_dtpmod,r_dtpoff,dtv_bias,dynamic,bind_ok]
  rfl'

#print axioms got_width
#print axioms x86_family
#print axioms x32_codes
#print axioms device_codes
#print axioms formats
#print axioms codes
end Relr.Dynamic.Wire.Extracted
