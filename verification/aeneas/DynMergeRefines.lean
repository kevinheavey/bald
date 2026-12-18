import DynSectionNames
import DynSlotRefines
import ElfCodeFill

/-! Connect slot selection, trap exclusions and the reserve calculation
to the contract used by Claim.room and the image checker. -/
open Aeneas Aeneas.Std Result bald_layout_bin_order
namespace Relr.Dynamic.Merge.Extracted

theorem eligible (k : Std.U32) (f : Std.U64) (s : Slice Std.U8) :
    bald_layout_bin_names.incremental_pad_eligible k f s =
      ok (Rust.eligible k.val f.val (bytes s)) := by
  have progbits : (k = bald_elf_types.SHT_PROGBITS) ↔ (k.val == 1) = true := by
    rw [beq_iff_eq,show bald_elf_types.SHT_PROGBITS = 1#u32 by rfl']
    exact ⟨fun e => by rw [e];rfl',fun e => UScalar.eq_of_val_eq e⟩
  have mask : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by rfl'
  have exec : (f &&& 4#u64 != 0#u64) = (f.val &&& 4 != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    apply not_congr
    exact ⟨fun e => congrArg UScalar.val e,fun e => UScalar.eq_of_val_eq e⟩
  have text : bytes (Array.to_slice
      (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8])) = str ".text" := by
    simp only [bytes,Array.val_to_slice]
    rfl'
  simp only [bald_layout_bin_names.incremental_pad_eligible, progbits,mask,bind_ok,
    exec,lift,starts,text,Rust.eligible]
  cases (k.val == 1) <;> cases (f.val &&& 4 != 0) <;> rfl

theorem advance (k : Std.U32) (f : Std.U64) (s : Slice Std.U8) (n : Std.U64) :
    slot_advance k f s n ⦃ v => v.val = Rust.room k.val f.val (bytes s) n.val ⦄ := by
  simp only [slot_advance,eligible,bind_ok,Rust.room]
  split
  · exact reserve n
  · simp

private theorem matchFive (x y : Slice Std.U8) (hx : x.length = 5) (hy : y.length = 5) :
    core.intrinsics.slice_prefix_mismatch x y 5#usize =
      ok (if bytes x = bytes y then 0#i32 else 1#i32) := by
  unfold core.intrinsics.slice_prefix_mismatch
  simp only [hx,hy,bytes,same]
  rw [ite_eq_left (by decide),show (5#usize).val = 5 by rfl, List.take_of_length_le (show x.val.length ≤ 5 from hx.le),
    List.take_of_length_le (show y.val.length ≤ 5 from hy.le)]

private def init := Array.to_slice (Array.make 5#usize [46#u8,105#u8,110#u8,105#u8,116#u8])
private def fini := Array.to_slice (Array.make 5#usize [46#u8,102#u8,105#u8,110#u8,105#u8])

theorem traps (lld : Bool) (s : Slice Std.U8) :
    bald_elf_code_fill.traps lld s = ok (Rust.traps lld (bytes s)) := by
  cases lld
  · simp [bald_elf_code_fill.traps,Rust.traps]
  simp only [bald_elf_code_fill.traps,Rust.traps,ite_true,lift,bind_ok,Bool.true_and]
  split
  · rename_i h
    have hx : s.length = 5 := by scalar_tac
    have mi := matchFive s init hx (by simp [init])
    have mf := matchFive s fini hx (by simp [fini])
    have bi : bytes init = str ".init" := by simp only [init,bytes,Array.val_to_slice]; rfl'
    have bf : bytes fini = str ".fini" := by simp only [fini,bytes,Array.val_to_slice]; rfl'
    rw [bi] at mi
    rw [bf] at mf
    unfold init at mi
    unfold fini at mf
    have zero : 0#i32 = (⟨0#32⟩ : Std.I32) := by rfl
    have one : 1#i32 = (⟨1#32⟩ : Std.I32) := by rfl
    by_cases i : bytes s = str ".init"
    · simp only [mi,i,ite_true,bind_ok,zero]
      rfl'
    by_cases f : bytes s = str ".fini"
    · simp [mi,mf,f,zero,one,show str ".fini" ≠ str ".init" by decide]
    simp [mi,mf,i,f,one]
  · rename_i h
    have different (n : Name) (len : n.length = 5) : bytes s ≠ n := by
      intro eq
      have l := congrArg List.length eq
      rw [len] at l
      simp only [bytes,List.length_map] at l
      apply h
      exact UScalar.eq_of_val_eq (by rw [Slice.len_val]; exact l)
    simp [different _ (show (str ".init").length = 5 by decide),
      different _ (show (str ".fini").length = 5 by decide)]

#print axioms advance
#print axioms traps
end Relr.Dynamic.Merge.Extracted
