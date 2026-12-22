import LinkSlotArrays
import LocalValue.Funs

/-! Each step of the native serial local loop writes exactly the
next value and flag. The callback can also carry private record state. -/
open Aeneas Aeneas.Std Result ControlFlow core.iter.range
open Locals LinkReference.Batch
namespace LinkReference.Slots
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

private theorem next_index (i n : Std.Usize) (lt : i.val < n.val) :
    ∃ j : Std.Usize, j.val = i.val + 1 ∧
      IteratorRange.next StepUsize ⟨i,n⟩ = ok (some i,⟨j,n⟩) := by
  have h : i.val < UScalar.max .Usize := by scalar_tac
  simp [IteratorRange.next,UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    UScalarStep.forward_checked,lt,h]

private theorem write {α : Type} (s : Symbols) (f : Nat → α) (empty : α)
    (i : Std.Usize) (inside : i.val < s.rows.length) :
    ((staged s i.val f empty).set i (f i.val)) = staged s (i.val + 1) f empty := by
  apply Slice.ext
  apply List.ext_getElem?
  intro j
  by_cases eq : i.val = j
  · subst j
    simp [staged,inside]
  by_cases seen : j < s.rows.length
  · simp [staged,eq,seen,show j ≤ i.val ↔ j < i.val by omega]
  · have past : (List.range s.rows.length)[j]? = none :=
      List.getElem?_eq_none (by simp; omega)
    simp [staged,eq,past]

variable {α : Type} {s : Symbols} {bits : Nat → Std.U8} {fn : eager.Visitor α}
  {holds : α → Nat → Prop}

def Visits (fn : eager.Visitor α) (holds : α → Nat → Prop) (bits : Nat → Std.U8) (s : Symbols) :=
  ∀ (state : α) (i : Std.Usize), holds state i.val → i.val < s.firstGlobal.val →
    ∃ next, holds next (i.val + 1) ∧
      fn.visit state i 0#u64 0#u8 = ok (next,(targetAt s i.val).address,
        bits i.val)

private theorem loop (valid : Shape s) (visit : Visits fn holds bits s) (i : Std.Usize)
    (count : Nat) (total : i.val + count = s.firstGlobal.val) (state : α) (inv : holds state i.val) :
    eager.assign_loop fn ⟨i,s.firstGlobal⟩ (valuesAt s i.val) (staged s i.val bits 0#u8) state =
      ok (addresses s,staged s s.firstGlobal.val bits 0#u8) := by
  induction count generalizing i state with
  | zero =>
    have endPos : i = s.firstGlobal := UScalar.eq_of_val_eq (by omega)
    subst i
    unfold eager.assign_loop
    rw [Aeneas.Std.loop.eq_1]
    simp [eager.assign_loop.body,IteratorRange.next,UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
      addresses]
  | succ n ih =>
    have lt : i.val < s.firstGlobal.val := by omega
    have inside := lt.trans_le valid.boundary
    obtain ⟨j,inc,read⟩ := next_index _ _ lt
    obtain ⟨next,good,call⟩ := visit state i inv lt
    have step : eager.assign_loop.body fn ⟨i,s.firstGlobal⟩ (valuesAt s i.val)
        (staged s i.val bits 0#u8) state =
        ok (cont (⟨j,s.firstGlobal⟩,valuesAt s j.val,staged s j.val bits 0#u8,next)) := by
      have v : (valuesAt s i.val).val[i.val]? = some 0#u64 := by simp [valuesAt,staged,inside]
      have f : (staged s i.val bits 0#u8).val[i.val]? = some 0#u8 := by simp [staged,inside]
      simp [eager.assign_loop.body,read,Slice.index_mut_usize,Slice.index_usize,v,f,call,inc]
      unfold valuesAt
      rw [write _ _ _ _ inside,write _ _ _ _ inside]
      exact ⟨rfl,rfl⟩
    unfold eager.assign_loop
    rw [Aeneas.Std.loop.eq_1]
    simp only [step,bind_ok]
    exact ih j (by omega) next (by rwa [inc])

theorem fill_prefix (valid : Shape s) (visit : Visits fn holds bits s) (state : α)
    (start : holds state 0) :
    eager.assign fn s.firstGlobal (valuesAt s 0) (staged s 0 bits 0#u8) state =
      ok (addresses s,staged s s.firstGlobal.val bits 0#u8) := by
  exact loop valid visit 0#usize s.firstGlobal.val (by simp) state start

end LinkReference.Slots
