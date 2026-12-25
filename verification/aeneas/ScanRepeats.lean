import RelocScanLoop
import KeepFirst
import LoopRounds
import Straight
/-! What `ScanResult::deduped` returns for the lists of a file: the same members in the same order of first use. Later stages only depend on these. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
namespace ScanRepeats
open FirstUses KeepFirst
open bald_got_key (GotEntry GotTarget)

/-- The set of the predicate holds what was kept. -/
def Set {T : Type} (s : std.collections.hash.set.HashSet T) (seen : List T) : Prop := s.keys = seen

theorem remembers {T : Type} [DecidableEq T] (copy : core.marker.Copy T) (eq : core.cmp.Eq T) (hash : core.hash.Hash T)
    (compare : ∀ x y, eq.partialEqInst.eq x y = ok (decide (x = y))) :
    Remembers (dedup.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool copy eq hash) (fun _ => True) Set where
  call s seen x _ now := by
    subst now
    have run := std.collections.hash.set.HashSet.insert.spec eq s x fun y => compare y x
    by_cases h : x ∈ s.keys
    · refine ⟨s,?_,by simp only [h,ite_true]; rfl⟩
      simp only [h,ite_true,not_true_eq_false,decide_false] at run ⊢
      simp only [core.ops.function.FnMut.dropBack,dedup.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,run,bind_ok,uncurry]
      exact bind_ok _ _
    · refine ⟨⟨x::s.keys⟩,?_,by simp only [h,ite_false]; rfl⟩
      simp only [h,ite_false,not_false_eq_true,decide_true] at run ⊢
      simp only [core.ops.function.FnMut.dropBack,dedup.closure.Insts.CoreOpsFunctionFnMutTupleShared2TBool.call_mut,run,bind_ok,uncurry]
      exact bind_ok _ _

/-- A list that is not short loses its repeats. -/
theorem dedup_same {T : Type} [DecidableEq T] (copy : core.marker.Copy T) (eq : core.cmp.Eq T) (hash : core.hash.Hash T)
    (compare : ∀ x y, eq.partialEqInst.eq x y = ok (decide (x = y))) (v : alloc.vec.Vec T) :
    ∃ w, dedup copy eq hash v = ok w ∧ Same w.val v.val ∧ (8 < v.val.length → w.val.Nodup) := by
  unfold dedup
  by_cases long : v.val.length > 8
  · obtain ⟨w,run,is⟩ := vector (remembers copy eq hash compare) v ⟨[]⟩ (fun _ _ => trivial) rfl
    refine ⟨w,?_,is ▸ same_firsts _,fun _ => is ▸ nodup_firsts _⟩
    have : alloc.vec.Vec.len v > 8#usize := by change _ < (alloc.vec.Vec.len v).val; simpa using long
    simp only [this,ite_true,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,bind_ok]
    exact run
  · refine ⟨v,?_,Same.refl _,fun h => absurd h long⟩
    have : ¬alloc.vec.Vec.len v > 8#usize := by change ¬_ < (alloc.vec.Vec.len v).val; simpa using long
    simp only [this,ite_false]

#print axioms dedup_same
end ScanRepeats
