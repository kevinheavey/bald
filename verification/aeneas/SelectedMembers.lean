import ElfReplacePopulation
import Straight

/-! Archive extraction decides which inputs a relink loads. The loaded ones move together, and the provider of a symbol
must still name its own object among them. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_elf_replace_population.bald_elf_replace_reach.archive
open SelectedOwner
namespace SelectedMembers
set_option linter.unusedSimpArgs false

/-- How many inputs before `i` are loaded. -/
def before (mask : List Bool) (i : Nat) : Nat := (mask.take i).count true

/-- The place of an input among the loaded ones. -/
def At (mask : List Bool) (i : Nat) (o : Option SelectedOwner) : Prop :=
  match mask[i]? with
  | some true => ∃ owner n, o = some owner ∧ index owner = ok n ∧ n.val = before mask i
  | _ => o = none

abbrev Rank := core.num.nonzero.NonZero Std.Usize core.num.niche_types.NonZeroUsizeInner

private theorem ranked (live : Bool) (count : Std.Usize) (some_ : live = true → 0 < count.val) :
    ∃ x o : Option Rank, core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveUsize count = ok x ∧
      core.option.Option.filter
        positions.closure.Insts.CoreOpsFunctionFnOnceTupleShared2NonZeroUsizeNonZeroUsizeInnerBool x live = ok o ∧
      (live = false → o = none) ∧ (live = true → ∃ owner n, o = some owner ∧ index owner = ok n ∧ n.val + 1 = count.val) := by
  by_cases zero : count.val = 0
  · refine ⟨none,none,by simp [zero],by simp only [core.option.Option.filter],fun _ => rfl,fun h => ?_⟩
    have := some_ h; omega
  · obtain ⟨n,sub,sub',val⟩ := Straight.minusSize count 1#usize (by change 1 ≤ count.val; omega)
    change n.val = count.val - 1 at val
    refine ⟨some ⟨⟨count,zero⟩⟩,if live then some ⟨⟨count,zero⟩⟩ else none,by simp [zero],?_,?_,?_⟩
    · simp only [core.option.Option.filter,
        positions.closure.Insts.CoreOpsFunctionFnOnceTupleShared2NonZeroUsizeNonZeroUsizeInnerBool.call_once,bind_ok,bind_tc_ok]
    · intro h; simp [h]
    · intro h
      refine ⟨⟨⟨count,zero⟩⟩,n,by simp [h],?_,by omega⟩
      simp only [index,core.num.nonzero.NonZero.get,bind_ok,bind_tc_ok,sub,sub',lift]

private theorem unroll (iter : core.slice.iter.Iter Bool) (v : alloc.vec.Vec (Option SelectedOwner)) (count : Std.Usize) :
    positions_loop iter v count = (do
      let r ← positions_loop.body iter v count
      match r with
      | cont x => positions_loop x.1 x.2.1 x.2.2
      | done r => ok r) := by
  unfold positions_loop
  rw [loop.eq_def]
  refine congrArg (positions_loop.body iter v count >>= ·) (funext fun r => ?_)
  cases r <;> rfl

/-- Each loaded input gets the number of loaded ones before it, and any other gets nothing. -/
theorem positions_exact (mask : Slice Bool) :
    ∃ v, positions mask = ok v ∧ v.val.length = mask.val.length ∧ ∀ (i : Nat) (h : i < v.val.length), At mask.val i v.val[i] := by
  have mx := mask.property
  have most (i : Nat) : before mask.val i ≤ i := (List.count_le_length).trans (List.length_take_le _ _)
  have all (rest : List Bool) : ∀ (i : Nat) (v : alloc.vec.Vec (Option SelectedOwner)) (count : Std.Usize), mask.val.drop i = rest →
      v.val.length = i → i ≤ mask.val.length → count.val = before mask.val i → (∀ (j : Nat) (h : j < v.val.length), At mask.val j v.val[j]) →
      ∃ w, positions_loop ⟨mask,i⟩ v count = ok w ∧ w.val.length = mask.val.length ∧ ∀ (j : Nat) (h : j < w.val.length), At mask.val j w.val[j] := by
    induction rest with
    | nil =>
      intro i v count here len le _ done
      have past := List.drop_eq_nil_iff.mp here
      have go : core.slice.iter.IteratorSliceIter.next ⟨mask,i⟩ = ok (none,⟨mask,i⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr past]
      rw [unroll]
      simp only [positions_loop.body,go,uncurry,bind_ok,bind_tc_ok]
      exact ⟨v,rfl,by omega,done⟩
    | cons live rest ih =>
      intro i v count here len _ sum done
      have lt : i < mask.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
      rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at here
      have at_ : mask.val[i]? = some live := by rw [List.getElem?_eq_getElem lt,here.1]
      have go : core.slice.iter.IteratorSliceIter.next ⟨mask,i⟩ = ok (some live,⟨mask,i + 1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,lt]
        exact here.1
      have one : (core.convert.num.FromUsizeBool.from live).val = if live then 1 else 0 := by cases live <;> rfl
      have small := most i
      obtain ⟨c,add,add',cv⟩ := Straight.plusSize count (core.convert.num.FromUsizeBool.from live) (by rw [one,sum]; split <;> omega)
      rw [one] at cv
      have more : c.val = before mask.val (i + 1) := by
        rw [cv,sum,before,before,List.take_add_one,at_,List.count_append]
        cases live <;> simp
      obtain ⟨x,o,make,keep,gone,kept⟩ := ranked live c (by intro h; rw [cv,h]; simp)
      obtain ⟨w,push,added⟩ := Straight.result (alloc.vec.Vec.push_spec v o (by omega))
      have right : At mask.val i o := by
        rw [At,at_]
        cases live with
        | false => exact gone rfl
        | true =>
          obtain ⟨owner,n,a,b,e⟩ := kept rfl
          exact ⟨owner,n,a,b,by simp at cv; omega⟩
      obtain ⟨z,run,post⟩ := ih (i + 1) w c here.2 (by rw [added]; simp [len]) (by omega) more (by
        intro j h
        simp only [added] at h ⊢
        rw [List.length_append,List.length_singleton] at h
        by_cases last : j < v.val.length
        · rw [List.getElem_append_left last]; exact done j last
        · have : j = i := by omega
          subst this
          rw [List.getElem_append_right (by omega)]
          simpa using right)
      rw [unroll]
      simp only [positions_loop.body,go,add,add',make,keep,lift,uncurry,bind_ok,bind_tc_ok]
      cases o with
      | none => simp only [push,bind_ok,bind_tc_ok]; exact ⟨z,run,post⟩
      | some _ => simp only [push,bind_ok,bind_tc_ok]; exact ⟨z,run,post⟩
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter mask = ok ⟨mask,0⟩ := rfl
  have empty : (alloc.vec.Vec.with_capacity (Option SelectedOwner) mask.len).val = [] := rfl
  obtain ⟨w,run,post⟩ := all _ 0 (alloc.vec.Vec.with_capacity _ mask.len) 0#usize rfl (by simp [empty]) (by omega) rfl
    (by intro j h; rw [empty] at h; simp at h)
  exact ⟨w,(Straight.pass start _).trans run,post⟩

/-- That number leads back to the input once the others are gone. -/
theorem compacted {α : Type} (xs : List α) : ∀ (mask : List Bool) (i : Nat), mask.length = xs.length → mask[i]? = some true →
    (((xs.zip mask).filter (·.2)).map (·.1))[before mask i]? = xs[i]? := by
  induction xs with
  | nil => intro mask i len live; simp at len; subst len; simp at live
  | cons x xs ih =>
    intro mask i len live
    cases mask with
    | nil => simp at len
    | cons b mask =>
      have len : mask.length = xs.length := by simpa using len
      cases i with
      | zero =>
        have : b = true := by simpa using live
        subst this
        simp [before]
      | succ i =>
        have live : mask[i]? = some true := by simpa using live
        have := ih mask i len live
        cases b with
        | true => simpa [before] using this
        | false => simpa [before] using this

#print axioms positions_exact
#print axioms compacted
end SelectedMembers
