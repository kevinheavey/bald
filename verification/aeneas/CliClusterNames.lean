import CliCluster.Funs
import CliGnuKnown
import IteratorStream

/-! The spelling table and the vector emitted for a successful cluster.
A short switch is a two-byte word with its own leading dash. -/
open Aeneas Aeneas.Std Result CliText core.iter.traits.iterator
namespace CliCluster
attribute [local implicit_reducible] Str
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def switches := bytes (toStr "dEgiMnNqrsStvVwxX()")
def valued := bytes (toStr "aAbcefFGhIlLmOoRTuYyz")

def short (b : Std.U8) : Str := Slice.from [45#u8, b] (by change 2 ≤ Usize.max; scalar_tac)
def nameOfByte (b : Std.U8) := if b ∈ switches then some (short b) else none

private def check (n : Nat) :=
  let b : Std.U8 := ⟨BitVec.ofNat 8 n⟩
  match (flag b).match with
  | .ok word => decide (word = nameOfByte b)
  | _ => false

private theorem table : (List.range 256).all check = true := by decide +kernel

theorem spelling (b : Std.U8) : flag b = ok (nameOfByte b) := by
  have hit := List.all_eq_true.mp table b.val (List.mem_range.mpr b.hBounds)
  have sameByte : (⟨BitVec.ofNat 8 b.val⟩ : Std.U8) = b := by
    apply UScalar.eq_of_val_eq
    change b.val % 256 = b.val
    exact Nat.mod_eq_of_lt b.hBounds
  simp only [check, sameByte] at hit
  cases eq : flag b using Result.cases <;> simp_all

theorem yields {T : Type} (s : Slice T) :
    (IteratorSliceIter T).Yields ⟨s,0⟩ s.val := by
  have run : IteratorStream.Reads (IteratorSliceIter T).next ⟨s,0⟩ s.val :=
    IteratorStream.slice s
  generalize (⟨s,0⟩ : core.slice.iter.Iter T) = it at run ⊢
  generalize s.val = xs at run ⊢
  induction run with
  | nil stop => exact .nil stop
  | cons step _ ih => exact .cons step ih

private abbrev convert := spell.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8OptionShared2Str

theorem emitted (s : Slice Std.U8) :
    ∃ v, spell s = ok v ∧ v.val = s.val.filterMap nameOfByte := by
  have h := Iterator.Yields.filterMap convert () nameOfByte (yields s) (by
    intro b _
    simp [
      spell.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8OptionShared2Str.call_mut, spelling])
  simp only [spell, core.slice.Slice.iter, Iterator.filter_map.default, bind_ok]
  exact h.collect ((List.length_filterMap_le _ _).trans (Slice.length_ineq s))

theorem commands (s : Slice Std.U8) (valid : ∀ b ∈ s.val, b ∈ switches) :
    ∃ v, spell s = ok v ∧ v.val = s.val.map short := by
  obtain ⟨v,call,words⟩ := emitted s
  refine ⟨v,call,words.trans ?_⟩
  generalize s.val = xs at valid ⊢
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at valid
    simp [List.filterMap, nameOfByte, valid.1, ih valid.2]

end CliCluster
