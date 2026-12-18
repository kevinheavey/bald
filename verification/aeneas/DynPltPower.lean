import DynPltBits
import DynPltArchRust
import ElfPpc32
import ElfPpc64
import OutputPltPpc64
import X86Retpoline
import IteratorIndex

/-! Both PowerPC ABIs use the adjusted high half. The branch mask
discards the two instruction alignment bits after wrapping subtraction. -/
open Aeneas Aeneas.Std Result
namespace Relr.Dynamic.PltArch.Extracted
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def halves (hi lo : Std.U64 → Result Std.U16) (v : Std.U64) :=
  do let h ← hi v
     let l ← lo v
     ok ((h.val : Int),(l.val : Int))

theorem power32 (x : Std.U64) :
    halves bald_elf_ppc32.ha bald_elf_ppc32.lo x =
      ok (Rust.ha x.val,(x.val : Int) % 65536) := by
  let y := core.num.U64.wrapping_add x 32768#u64
  let z : Std.U64 := ⟨y.bv >>> 16⟩
  have hy : y.val = (x.val + 32768) % 2^64 := by
    unfold y
    simp [core.num.U64.wrapping_add_val_eq,Std.U64.size,Std.U64.numBits]
  have hz : z.val = y.val / 65536 := right y 16
  have shift : core.num.U64.wrapping_add x 32768#u64 >>> 16#i32 = ok z := rfl
  simp only [halves,bald_elf_ppc32.ha,bald_elf_ppc32.lo,lift,bind_ok,bind_tc_ok,shift,
    UScalar.cast_val_eq,Rust.ha]
  change ok ((↑(z.val % 65536) : Int),(↑(x.val % 65536) : Int)) = _
  apply congrArg Result.ok
  apply Prod.ext <;> dsimp only <;> omega

theorem power64 (x : Std.U64) :
    halves bald_elf_ppc64.ha bald_elf_ppc64.lo x =
      ok (Rust.ha x.val,(x.val : Int) % 65536) :=
  power32 x

theorem branch (pc dest : Std.U64) :
    (do let op ← bald_output_plt_ppc64.branch pc dest
        ok (op.val : Int)) = ok (Rust.branch pc.val dest.val) := by
  let d := core.num.U64.wrapping_sub dest pc
  have hd : d.val = (dest.val + (2^64 - pc.val)) % 2^64 := by
    unfold d
    simp [core.num.U64.wrapping_sub_val_eq,Std.U64.size,Std.U64.numBits]
  have bound : pc.val < 2^64 := pc.bv.isLt
  let y := (UScalar.cast .U32 d).val
  have hy : y = d.val % 2^32 := UScalar.cast_val_eq _ _
  have hm : y &&& 67108860 = y / 4 % 16777216 * 4 :=
    clearBottom y 67108860 2 24 (by decide) (by decide)
  have bit := insert 2 24 1207959552 (y / 4 % 16777216) (by decide) (by omega)
  simp only [bald_output_plt_ppc64.branch,lift,bind_ok,Rust.branch]
  change ok (↑(1207959552 ||| (y &&& 67108860)) : Int) = _
  simp only [Nat.reducePow] at bit
  rw [hm,bit]
  congr 1
  omega

theorem lazySlot (entry : Std.U64) (pic : Bool) (room : entry.val + 17 < 2^64) :
    (do let slot ← bald_x86_retpoline.i386_lazy_slot entry pic
        ok slot.val) = ok (entry.val + if pic then 17 else 16) := by
  cases pic
  · obtain ⟨v,h,hv⟩ := Relr.Dynamic.Extracted.returned
      (U64.add_spec (x := entry) (y := 16#u64) (by scalar_tac))
    simp [bald_x86_retpoline.i386_lazy_slot,h,hv]
  · obtain ⟨v,h,hv⟩ := Relr.Dynamic.Extracted.returned
      (U64.add_spec (x := entry) (y := 17#u64) (by scalar_tac))
    simp [bald_x86_retpoline.i386_lazy_slot,h,hv]

#print axioms power32
#print axioms power64
#print axioms branch
#print axioms lazySlot
end Relr.Dynamic.PltArch.Extracted
