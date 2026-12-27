import DriverCopyGaps
import DriverPositiveExampleView

/-! The two-object GNU fixture has lea f(%rip), %rax followed by ret.
Use the opened output itself, independently of the whole-file audit. -/
namespace DriverCopyGaps.Examples
open LinkReference.Equivalence.DriverPositiveExample.PC
open SystemLink SystemLink.Meaning Relr.Elf

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

private def row : Reloc := ⟨3,2,2,-4,none,none⟩
private def input : ByteArray := ⟨#[72,141,5,0,0,0,0,195]⟩
/-- Replay into initially unrelated bytes. Both gaps contain nonzero data. -/
theorem replay : Replay case (case.data 0) 4096 3 := by
  have data : (case.data 0).data = input := by kernel_rfl
  have len : (case.data 0).size = 8 := by kernel_rfl
  refine ofStores (b := ⟨Array.replicate 10 0⟩) (q := 1) (v := 1)
    (later := [(0,7),(9,9)]) (by rw [data,len]; rfl) (by rw [len]; decide)
    (by rw [len]; decide) (by decide +kernel) ?_ ?_
  · rw [data,len]
    change file.extract 4096 4104 = _
    rw [file_extract]
    decide_cbv
  · rw [len]
    simp

theorem stored : case.copies (case.data 0) 4096 [(3,4)] = true ∧
    case.holds 0 0x401000 = true := by
  refine ⟨copies replay,holds (r := row) ?_ (by kernel_rfl) rfl replay ?_ ?_⟩
  · constructor
    · decide_cbv
    · decide_cbv
    · decide_cbv
    · decide_cbv
    · intro tls; have no : (case.data 0).tls = false := by decide_cbv
      rw [no] at tls; contradiction
    · decide_cbv
    · right; left; decide_cbv
  · decide_cbv
  · decide_cbv

private noncomputable def edit (j : Nat) := file.set! j 0

private theorem editSize (j : Nat) : (edit j).size = file.size := ByteArray.size_set! _ _ _

private theorem editByte (j i : Nat) : bytes (edit j) i = if j = i then 0 else bytes file i := by
  unfold bytes
  by_cases h : i < file.size
  · rw [dite_eq_left (by rw [editSize]; exact h),dite_eq_left h]
    split
    · subst j
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_self file i 0 h)
    · rename_i ne
      exact congrArg UInt8.toNat (ByteArray.getElem_set!_ne file j i 0 ne h)
  · rw [dite_eq_right (by rw [editSize]; exact h),dite_eq_right h,ite_self]

attribute [cbv_opaque] edit
attribute [cbv_eval] editSize editByte

/-- Reopen after zeroing one byte. Keep the original placement and input. -/
private noncomputable def check (j : Nat) : Option (Bool × Bool) :=
  match File.open (edit j) places.startup with
  | .error _ => none
  | .ok f =>
    let c := {case with file := f}
    some (c.copies (c.data 0) 4096 [(3,4)],c.holds 0 0x401000)

private theorem reopened (j : Nat) (h : View.read (edit j) .x86 places.startup = .ok view) :
    File.open (edit j) places.startup =
      .ok ⟨edit j,view,(View.read_sound h).1,view.spans (edit j),rfl⟩ := by
  unfold File.open
  split
  · rename_i v read
    cases h.symm.trans read
    rfl
  · rename_i e read
    cases h.symm.trans read

/-- Zeroing the displacement passes the gap test but misses f. Changing
either adjacent byte fails even the gap test. All three images open. -/
theorem mutations : check 4099 = some (true,false) ∧
    check 4098 = some (false,false) ∧ check 4103 = some (false,false) := by
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold check
    rw [reopened _ (by cbv)]
    decide_cbv

#print axioms replay
#print axioms stored
#print axioms mutations
end DriverCopyGaps.Examples
