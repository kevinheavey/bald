import Names
import OverflowMode
import WasmDigits

/-! X85. Recover exactly the requested subslice and absolute cursor. The
calculation is independent of element values and of the host word width. -/
open Aeneas Aeneas.Std Result names
open OverflowMode
namespace Wasm.Room

abbrev window {T : Type} (s : Slice T) (i j : Std.Usize) :=
  core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice T) s
    { start := i, «end» := j }

theorem bounds {T : Type} (s : Slice T) (i j : Std.Usize) :
    (window s i j = ok none ∧ ¬(i.val ≤ j.val ∧ j.val ≤ s.val.length)) ∨
    ∃ t, window s i j = ok (some t) ∧ i.val ≤ j.val ∧ j.val ≤ s.val.length ∧
      t.val = s.val.slice i.val j.val := by
  unfold window core.slice.Slice.get
  simp only
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get
  split
  · rename_i h
    refine .inr ⟨_,rfl,?_,?_,by simp⟩
    · exact h.1
    · exact h.2
  · rename_i h
    exact .inl ⟨rfl,by simpa using h⟩

def view {T : Type} (answer : Option (Slice T × Std.Usize)) : Option (List T × Nat) :=
  answer.map fun (s,k) => (s.val,k.val)

def readName {T : Type} (payload : List T) (base used size : Nat) : Option (List T × Nat) :=
  if used + size ≤ payload.length then
    some (payload.slice used (used + size),base + (used + size))
  else none

theorem exactName {T : Type} (s : Slice T) (base used : Std.Usize) (size : Std.U64)
    (cap : base.val + s.val.length ≤ Std.Usize.max) :
    take_name s base used size ⦃ r =>
      view r = readName s.val base.val used.val size.val ⦄ := by
  unfold take_name
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec size)
  rintro r ⟨good,bad⟩
  by_cases fit : size.val ≤ Std.Usize.max
  case neg =>
    have never : ¬ used.val + size.val ≤ s.val.length := by omega
    rw [bad (by omega)]
    simp [view,readName,never,core.result.Result.ok,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  obtain ⟨n,rfl,len⟩ := good fit
  have check := Std.Usize.checked_add_bv_spec used n
  cases ha : Std.Usize.checked_add used n with
  | none =>
    rw [ha] at check
    have never : ¬ used.val + size.val ≤ s.val.length := by omega
    simp [view,readName,never,ha,lift,core.result.Result.ok,core.option.Try.branch,
      core.option.FromResidual.from_residual]
  | some j =>
    rw [ha] at check
    have endAt : j.val = used.val + size.val := by rw [check.2.1,len]
    simp only [core.result.Result.ok,core.option.Try.branch,bind_ok,lift,ha]
    rcases bounds s used j with ⟨miss,invalid⟩ | ⟨t,read,_,within,part⟩
    · have never : ¬ used.val + size.val ≤ s.val.length := by omega
      unfold window at miss
      simp [view,readName,never,miss,core.option.FromResidual.from_residual]
    unfold window at read
    have possible : used.val + size.val ≤ s.val.length := by omega
    simp only [read,bind_ok]
    obtain ⟨k,plus,eq⟩ := returned (UScalar.add_spec (x := base) (y := j) (by rw [UScalar.max_USize_eq]; omega))
    simp only [addSize plus]
    simp [view,readName,possible,eq,endAt,part]

theorem sizeAndPosition {T : Type} (s : List T) (base used size : Nat) :
    (readName s base used size).map (fun (v,k) => (v.length,k)) =
      if used + size ≤ s.length then some (size,base + used + size) else none := by
  unfold readName
  split <;> simp [List.slice_length]; omega

#print axioms exactName
#print axioms sizeAndPosition
end Wasm.Room
