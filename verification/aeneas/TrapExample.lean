import TrapFill
import TrapCases

/-! `trapped` for the file of [the cases](TrapCases.lean): the traps go into the code at 4, which takes four bytes, and all other bytes are still zero. -/
open Aeneas Aeneas.Std Result bald_pe_write_image TrapCases
open LinkBytes (bytes)
namespace TrapExample

#guard traps == some [4,5,6,7]

private theorem width {w : Std.U64} (h : (do let n ← bald_pe_write_plan.OutSec.raw_size (part 32#u32 3#u64 4#u64); bald_pe_write_plan.aligned_size n 4#u64) = ok (.Ok w)) :
    w.val = 4 := by
  have is : (do let n ← bald_pe_write_plan.OutSec.raw_size (part 32#u32 3#u64 4#u64); bald_pe_write_plan.aligned_size n 4#u64) = ok (.Ok 4#u64) := by
    simp only [bald_pe_write_plan.OutSec.raw_size,part,ite_true,core.option.Option.unwrap_or,bind_ok]
    unfold bald_pe_write_plan.aligned_size bald_arithmetic.checked_align_up
    obtain ⟨a,one,av⟩ := Straight.result (UScalar.rem_spec (x := 3#u64) (y := 4#u64) (by decide))
    obtain rfl : a = 3#u64 := UScalar.eq_of_val_eq av
    obtain ⟨b,two,bv,_⟩ := Straight.result (UScalar.sub_spec (x := 4#u64) (y := 3#u64) (by decide))
    obtain rfl : b = 1#u64 := UScalar.eq_of_val_eq (by rw [bv]; rfl)
    rw [ite_eq_right (by decide),one,bind_ok]
    change (do let i ← 4#u64 - 3#u64; ok (U64.checked_add 3#u64 i)) >>= _ = _
    simp only [two,bind_tc_ok]
    rfl
  have := h.symm.trans is
  obtain rfl : w = 4#u64 := by simpa using this
  rfl

private theorem rest_zero_all {par : bald_par.Par} {r out} (run : filled par = ok (r,out)) :
    ∀ i, i < 12 → i < 4 ∨ 8 ≤ i → (bytes out.val).data[i]? = some 0 := by
  intro i lt free
  obtain ⟨edits,edited,all⟩ := TrapFill.trapped run
  refine (edited.others i fun e mem => ?_).trans ?_
  · obtain ⟨id,own,s,w,hs,_,code,_,size,rfl⟩ := all e mem
    have own : id ∈ [0#u32,1#u32] := own
    simp only [List.mem_cons,List.not_mem_nil,or_false] at own
    rcases own with rfl | rfl
    · obtain rfl : part 64#u32 2#u64 0#u64 = s := Option.some.inj hs
      exact absurd (by decide +kernel) code
    · obtain rfl : part 32#u32 3#u64 4#u64 = s := Option.some.inj hs
      have := width size
      change i < 4 ∨ 4+w.val ≤ i
      omega
  · have : i ∈ List.range 12 := List.mem_range.mpr lt
    clear free lt
    revert i
    decide +kernel

theorem rest_zero {par : bald_par.Par} {r out} (run : filled par = ok (r,out)) : [0,1,2,3,8,9,10,11].map (fun i => (bytes out.val).data[i]?) = [0,1,2,3,8,9,10,11].map fun _ => some 0 :=
  List.map_congr_left fun i mem => rest_zero_all run i (by revert i; decide) (by revert i; decide)

#print axioms rest_zero
end TrapExample
