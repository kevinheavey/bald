import HeaderPhdr
import HeaderSizes
import LayoutUnloaded
import HeaderVisibility
import DynWireMir

/-! The visibility decision uses the actual equality implementation for
Magic and the filter recovered from prepare. Sizes are for the extraction
target, with the two layout constants evaluated by rustc. -/
open Aeneas Aeneas.Std Result
open bald_layout_segments bald_layout_placement

namespace Relr.Dynamic.Headers.Extracted

abbrev Magic := bald_args_elf.Magic

def mode (f : Features) : Magic → Features
  | .Normal => { f with normal := true, nmagic := false }
  | .NMagic => { f with normal := false, nmagic := true }
  | .OMagic => { f with normal := false, nmagic := false }

def visible (f : Features) (m : Magic) : Result (Option Bool) := do
  let n ← bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq m .NMagic
  match HeaderVisibility.filtered { f with nmagic := n } with
  | none => ok none
  | some present =>
    let b ← has_phdr_header present f.lld m f.headerless
    ok (some b)

theorem programHeader (f : Features) (m : Magic) :
    visible f m = ok (some (advertise (mode f m))) := by
  cases m <;> cases hl : f.lld <;> cases hh : f.headerless <;> cases hi : f.interp <;>
    simp [visible, HeaderVisibility.interpreter_eq, has_phdr_header, mode,
      bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq, Discriminant.read_discriminant,
      bald_args_elf.Magic.read_discriminant, advertise, interpreter, hl, hh, hi]

abbrev RustArch := bald_elf_types.Arch

open Wire (layout device x32) in
def target : RustArch → Wire.Layout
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

def dimensions (a : RustArch) : Result (Nat × Nat × Nat × Nat) := do
  let e ← ehdr_size a
  let p ← phdr_size a
  let s ← shdr_size a
  let y ← sym_size a
  ok (e.val,p.val,s.val,y.val)

set_option maxHeartbeats 2000000 in
theorem sizes (a : RustArch) :
    let small := (target a).t.width == 4
    dimensions a = ok (ehdr small,phdr small,shdr small,sym small) := by
  cases a <;> simp [dimensions, ehdr_size, elf_class, bald_elf_abi.layout.ElfClass.header_size,
    phdr_size, shdr_size, sym_size, bald_elf_types.Arch.is_32bit] <;> decide +kernel

theorem slack (size : Std.U64) :
    bald_layout_unloaded.room size ⦃ r => r.val = room size.val ⦄ := by
  unfold bald_layout_unloaded.room room
  have shift : 64#u64 <<< 10#i32 = ok 65536#u64 := by rfl
  simp only [shift]
  step*

#print axioms programHeader
#print axioms sizes
#print axioms slack

end Relr.Dynamic.Headers.Extracted
