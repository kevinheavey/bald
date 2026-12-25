import HeaderSizes
import LayoutUnloaded
import DynHeadersRust
import DynWireMir

/-! The sizes of the records are for the extraction target, with the two layout constants evaluated by rustc. -/
open Aeneas Aeneas.Std Result
open bald_layout_placement

namespace Relr.Dynamic.Headers.Extracted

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

theorem clamped {size lo hi : Std.U64} (h : lo.val ≤ hi.val) :
    core.cmp.impls.OrdU64.clamp size lo hi ⦃ r => r.val = max lo.val (min size.val hi.val) ⦄ := by
  simp only [core.cmp.impls.OrdU64.clamp, UScalar.clamp, massert, h, ite_true, bind_tc_ok]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem slack (size : Std.U64) :
    bald_layout_unloaded.room size ⦃ r => r.val = room size.val ⦄ := by
  unfold bald_layout_unloaded.room room
  have least : 4#u64 <<< 10#i32 = ok 4096#u64 := by rfl
  have most : 64#u64 <<< 10#i32 = ok 65536#u64 := by rfl
  rw [least, most]
  step as ⟨half, h⟩
  step with clamped as ⟨more, m⟩
  step as ⟨sum, s⟩
  · scalar_tac
  · omega

#print axioms sizes
#print axioms slack

end Relr.Dynamic.Headers.Extracted
