import DriverPcFinalBinActors
import Straight

/-! Discharge the iterator and filter tests for the actor certificates
using Aeneas' Rust library definitions. Abstract over element types and
all predicates because none of these callbacks is reached. -/
namespace DriverPcFinalBin
open Aeneas Aeneas.Std Result
open core.iter.traits.iterator core.iter.adapters

private def first (T : Type) : core.slice.iter.Iter T :=
  ⟨(alloc.vec.Vec.new T).slice,0⟩

theorem policy {T F : Type} (pred : core.ops.function.FnOnce F T Bool) (p : F) :
    ∃ script, core.option.Option.filter pred none p = ok script ∧
      planPath (core.option.Option.is_some script) = true :=
  ⟨none,rfl,planOK⟩

theorem replayTest (T : Type) :
    ∃ i x, core.slice.Slice.iter (alloc.vec.Vec.new T).slice = ok i ∧
      core.slice.iter.IteratorSliceIter.next i = ok (x,i) ∧ replayPath x.isSome = true :=
  ⟨first T,none,rfl,rfl,replayOK⟩

theorem emptyAny {T F : Type} (pred : core.ops.function.FnMut F T Bool) (p : F) :
    core.slice.iter.IteratorSliceIter.any pred (first T) p = ok (false,first T) := by
  unfold core.slice.iter.IteratorSliceIter.any Iterator.any.default Iterator.find.default
  rw [loop.eq_def]
  have n : core.slice.iter.IteratorSliceIter.next (first T) = ok (none,first T) := rfl
  simp only [n,bind_ok,uncurry]
  rfl

theorem ownHosts {T B F : Type} (pred : core.ops.function.FnMut F T (Option B)) (p : F) :
    filter_map.FilterMap.next (IteratorSliceIter T) pred ⟨first T,p⟩ =
      ok (none,⟨first T,p⟩) := by
  unfold filter_map.FilterMap.next
  rw [loop.eq_def]
  have n : core.slice.iter.IteratorSliceIter.next (first T) = ok (none,first T) := rfl
  simp only [n,bind_ok,uncurry]

theorem restoreTest (T : Type) :
    ∃ i x, alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new T) = ok i ∧
      alloc.vec.into_iter.IteratorIntoIter.next i = ok (x,i) ∧ restorePath x.isSome = true :=
  ⟨_,none,rfl,rfl,restoreOK⟩

theorem finishTest (T : Type) {B F : Type} (pred : core.ops.function.FnMut F B Bool) (p : F) :
    ∃ i x anyGroup, alloc.vec.IntoIteratorVec.into_iter (alloc.vec.Vec.new T) = ok i ∧
      enumerate.IteratorEnumerate.next (IteratorVecIntoIter T) ⟨i,0#usize⟩ =
        ok (x,⟨i,0#usize⟩) ∧
      core.slice.iter.IteratorSliceIter.any pred (first B) p = ok (anyGroup,first B) ∧
      finishPath x.isSome anyGroup = true :=
  ⟨_,none,false,rfl,by
    have n : alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new T) =
        ok (none,alloc.vec.Vec.new T) := rfl
    unfold enumerate.IteratorEnumerate.next
    exact (Straight.pass (r := alloc.vec.into_iter.IteratorIntoIter.next (alloc.vec.Vec.new T))
      n _).trans rfl,emptyAny pred p,finishOK⟩

open core.iter.traits.collect

/-- own_hosts, own_contents, then the first test of restore_own.
Use the very vector collected by the composed adapters. -/
theorem ownContents {T B C F G : Type}
    (select : core.ops.function.FnMut F T (Option B)) (p : F)
    (size : core.ops.function.FnMut G B C) (q : G) :
    ∃ v i x,
      Iterator.collect.default (IteratorMap (IteratorFilterMap (IteratorSliceIter T) select) size)
        (FromIteratorVec C) ⟨⟨first T,p⟩,q⟩ = ok v ∧ v.val = [] ∧
      alloc.vec.IntoIteratorVec.into_iter v = ok i ∧
      alloc.vec.into_iter.IteratorIntoIter.next i = ok (x,i) ∧ restorePath x.isSome = true := by
  obtain ⟨i,x,h,n,a⟩ := restoreTest C
  refine ⟨alloc.vec.Vec.new C,i,x,?_,rfl,h,n,a⟩
  simp only [Iterator.collect.default,alloc.vec.FromIteratorVec.from_iter,
    IntoIterator.Blanket.into_iter,bind_ok]
  rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
  simp only [map.Map.next,ownHosts,bind_ok,uncurry]
  rfl

#print axioms ownContents
#print axioms policy
#print axioms replayTest
#print axioms emptyAny
#print axioms ownHosts
#print axioms restoreTest
#print axioms finishTest
end DriverPcFinalBin
