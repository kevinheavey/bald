import HistorySlices
import Sections

/-! Both prior-section searches compare the same five fields. The data
lookup additionally selects the first matching payload in file order. -/
open Aeneas Aeneas.Std Result sections
namespace Evidence

def same (current old : Section) : Bool :=
  decide (old.name.val = current.name.val ∧ old.addr = current.addr ∧
    old.offset = current.offset ∧ old.kind = current.kind ∧ old.flags = current.flags)

def Present (s : Section) (rows : Slice Section) : Prop :=
  ∃ t ∈ rows.val, same s t

private theorem words :
    (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)).Exact := by
  intro a b
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a = b ⦄
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have inj : Function.Injective (fun u : Std.U8 => u.val) :=
    fun _ _ eq => UScalar.eq_of_val_eq eq
  simp [((List.map_injective_iff.mpr inj).eq_iff),Slice.eq_iff]

private theorem short : core.cmp.PartialEqU32.Exact := by
  intro a b
  change ok (decide (a = b)) ⦃ r => r ↔ a = b ⦄
  simp

private theorem long : core.cmp.PartialEqU64.Exact := by
  intro a b
  change ok (decide (a = b)) ⦃ r => r ↔ a = b ⦄
  simp

private theorem lookup (s t : Section) :
    unwind.seen.closure.Insts.CoreOpsFunctionFnMutTupleShared4SectionBool.call_mut s t =
      ok (same s t,s) := by
  unfold unwind.seen.closure.Insts.CoreOpsFunctionFnMutTupleShared4SectionBool.call_mut
  have spec := core.tuple.PartialEqTuple5.eq_spec words long long short long
    (t.name,t.addr,t.offset,t.kind,t.flags) (s.name,s.addr,s.offset,s.kind,s.flags)
  generalize core.tuple.PartialEqTuple5.eq _ _ _ _ _ _ _ = r at spec ⊢
  cases r <;> simp at spec
  rename_i b
  have eq : b = same s t := by
    apply Bool.eq_iff_iff.mpr
    simpa [same,Slice.eq_iff] using spec
  simp [eq]

private theorem compareData (s t : Section) :
    data.Slot.find.closure.Insts.CoreOpsFunctionFnMutTupleShared5SectionBool.call_mut s t =
      ok (same s t,s) := by
  unfold data.Slot.find.closure.Insts.CoreOpsFunctionFnMutTupleShared5SectionBool.call_mut
    data.Slot.find.closure.Insts.CoreOpsFunctionFnTupleShared5SectionBool.call
  have spec := core.tuple.PartialEqTuple5.eq_spec words long long long short
    (t.name,t.addr,t.offset,t.flags,t.kind) (s.name,s.addr,s.offset,s.flags,s.kind)
  generalize core.tuple.PartialEqTuple5.eq _ _ _ _ _ _ _ = r at spec ⊢
  cases r <;> simp at spec
  rename_i b
  have eq : b = same s t := by
    apply Bool.eq_iff_iff.mpr
    simpa [same,Slice.eq_iff,and_comm,and_assoc,and_left_comm] using spec
  simp [eq]

theorem seen (s : Section) (rows : Slice Section) :
    unwind.seen s rows ⦃ b => b ↔ Present s rows ⦄ := by
  simp only [unwind.seen,core.slice.Slice.iter,bind_ok]
  rw [core.slice.iter.IteratorSliceIter.any_eq _ s (same s) (lookup s)]
  simp [Present,List.any_eq_true]

def priorSlot (s : Section) : Option (Slice Section) → data.Slot
  | none => .NoHistory
  | some rows =>
    match rows.val.find? (same s) with
    | none => .Moved
    | some old => .Same old.data

theorem first (s : Section) (old : Option (Slice Section)) :
    data.Slot.find s old ⦃ slot => slot = priorSlot s old ⦄ := by
  cases old with
  | none => simp [data.Slot.find,priorSlot]
  | some rows =>
    simp only [data.Slot.find,core.slice.Slice.iter,bind_ok]
    rw [core.slice.iter.IteratorSliceIter.position_eq _ s (same s) (compareData s)]
    simp only [priorSlot,List.find?_eq_getElem?_findIdx]
    by_cases fit : rows.val.findIdx (same s) < rows.val.length
    · simp only [dite_eq_left fit,List.getElem?_eq_getElem fit,bind_ok,uncurry]
      apply WP.spec_bind (Slice.index_usize_spec _ _ (by simpa using fit))
      rintro x rfl
      simp
    · simp [fit]

#print axioms seen
#print axioms first
end Evidence
