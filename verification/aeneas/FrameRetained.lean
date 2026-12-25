import EhFrameRuns
import FrameCies
import FrameGather
import FrameRetain

/-! What `retain_live_cies` leaves of the records of a link. -/
open Aeneas Aeneas.Std Result bald_eh_frame_collect
namespace FrameRetained
open FrameGather (isFde)

private abbrev Inst := Owners.Insts.Bald_eh_frame_runsCiesOwned

/-- `bald-eh-frame-runs` is translated on its own and for its caller. -/
private theorem same (records : Slice Rec) (numbers : Slice Std.U32) :
    bald_eh_frame_collect.bald_eh_frame_runs.cies.renumber Inst records numbers =
      _root_.bald_eh_frame_runs.cies.renumber ⟨Inst.count,Inst.cie⟩ records numbers := rfl

/-- The CIE that each FDE names. -/
def owners (rs : List Rec) : List (Option Std.U32) := rs.map fun r => if isFde r then some r.payload else none

/-- An FDE, or a CIE that some FDE names. -/
def Used (rs : List Rec) (r : Rec) : Prop := ∃ f ∈ rs, isFde f = true ∧ f.payload = r.payload

private theorem lists (rs : Slice Rec) : FrameCies.Lists (R := Slice Rec) ⟨Inst.count,Inst.cie⟩ rs (owners rs.val) where
  count := ⟨Slice.len rs,rfl,by simp [owners]⟩
  cie i o h := by
    obtain ⟨r,there,rfl⟩ : ∃ r, rs.val[i.val]? = some r ∧ (if isFde r then some r.payload else none) = o := by
      simpa [owners] using h
    have lt := (List.getElem?_eq_some_iff.mp there).1
    have at_ : Slice.index_usize rs i = ok r := by
      simp [Slice.index_usize,there]
    obtain ⟨a,b,c,d,k⟩ := r
    change Owners.Insts.Bald_eh_frame_runsCiesOwned.cie rs i = _
    simp only [Owners.Insts.Bald_eh_frame_runsCiesOwned.cie,at_,bind_ok]
    simp only [FrameGather.is_cie_exact,bind_ok]
    cases k <;> rfl

private theorem agree {α : Type} (live : Nat → Bool) (new : List Std.U32) : ∀ (xs : List α) (a : Nat),
    (∀ n, n < xs.length → (new[a+n]? = some bald_eh_frame_collect.bald_eh_frame_runs.cies.DEAD ↔ live (a+n) = false)) →
    FrameRetain.survivors new a xs = FrameCies.survivors live a xs
  | [], _, _ => rfl
  | x :: xs, a, h => by
    have here := h 0 (by simp)
    have rest := agree live new xs (a+1) fun n lt => by
      have := h (n+1) (by simpa using lt)
      rwa [show a+(n+1) = a+1+n by omega] at this
    simp only [Nat.add_zero] at here
    unfold FrameRetain.survivors FrameCies.survivors
    rw [rest]
    cases l : live a
    · rw [ite_eq_left (here.mpr l)]; rfl
    · rw [ite_eq_right fun d => by rw [here.mp d] at l; cases l]; rfl

/-- **GNU's pruning drops exactly the CIEs that no FDE names**, keeps the order, and each record that stays still has the CIE
that it had. -/
theorem retained {K : Type} (records : alloc.vec.Vec Rec) (keys : alloc.vec.Vec K) (small : keys.val.length < 2^32)
    (inside : ∀ r ∈ records.val, r.payload.val < keys.val.length) :
    ∃ records' keys' new, retain_live_cies records keys = ok (records',keys') ∧
      records'.val = (records.val.filter fun r => FrameRetain.stays new r).map (FrameRetain.moved new) ∧
      (∀ r ∈ records.val, FrameRetain.stays new r = true ↔ Used records.val r) ∧
      (∀ r ∈ records.val, Used records.val r → keys'.val[(FrameRetain.moved new r).payload.val]? = keys.val[r.payload.val]?) ∧
      (∀ r ∈ records.val, Used records.val r → (FrameRetain.moved new r).payload.val = FrameCies.before (FrameCies.named (owners records.val)) 0 r.payload.val) ∧
      keys'.val = FrameCies.survivors (FrameCies.named (owners records.val)) 0 keys.val ∧
      ∀ r ∈ records.val, FrameCies.named (owners records.val) r.payload.val = true ↔ Used records.val r := by
  let blank : Slice Std.U32 := Slice.from (List.replicate keys.val.length bald_eh_frame_collect.bald_eh_frame_runs.cies.DEAD) (by simp)
  have named (r : Rec) : FrameCies.named (owners records.val) r.payload.val = true ↔ Used records.val r := by
    simp only [FrameCies.named,owners,List.any_map,List.any_eq_true,Function.comp,Used]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    cases isFde f <;> simp [UScalar.eq_equiv]
  have dead : (bald_eh_frame_collect.bald_eh_frame_runs.cies.DEAD : Std.U32).val = 2^32-1 := by simp [bald_eh_frame_collect.bald_eh_frame_runs.cies.DEAD,U32.rMax]
  have whole : (alloc.vec.Vec.deref records).val = records.val := by simp [alloc.vec.Vec.deref]
  have list := lists (alloc.vec.Vec.deref records)
  rw [whole] at list
  obtain ⟨out,run,size,all⟩ := FrameCies.renumber_exact list blank
    (by simpa [blank] using small) (fun x m => (congrArg _ (List.eq_of_mem_replicate (n := keys.val.length) (by simpa [blank] using m))).trans dead)
    (by
      intro o m
      obtain ⟨r,there,is⟩ := List.mem_map.mp m
      split at is
      · cases is; simpa [blank] using inside r there
      · cases is)
  have long : blank.val.length = keys.val.length := by simp [blank]
  rw [long] at size all
  have at_ (c : Nat) (lt : c < keys.val.length) : ∃ x, out.val[c]? = some x ∧
      (x = bald_eh_frame_collect.bald_eh_frame_runs.cies.DEAD ↔ FrameCies.named (owners records.val) c = false) ∧
      (FrameCies.named (owners records.val) c = true → x.val = FrameCies.before (FrameCies.named (owners records.val)) 0 c) := by
    obtain ⟨x,there,is⟩ := all c lt
    have le := FrameCies.before_le (FrameCies.named (owners records.val)) c 0
    change x.val = if FrameCies.named (owners records.val) c = true then _ else _ at is
    refine ⟨x,there,?_,fun yes => by rwa [ite_eq_left yes] at is⟩
    rw [UScalar.eq_equiv,dead]
    cases yes : FrameCies.named (owners records.val) c
    · rw [ite_eq_right (by simp [yes])] at is; simp [is]
    · rw [ite_eq_left yes] at is
      exact ⟨fun h => by omega,fun h => by cases h⟩
  obtain ⟨records',keys',done_,left,left'⟩ := FrameRetain.retain_exact records keys blank out (by simp [blank])
    ((same _ _).trans run) size inside
  have all_keys : keys'.val = FrameCies.survivors (FrameCies.named (owners records.val)) 0 keys.val := by
    rw [left',agree (FrameCies.named (owners records.val)) out.val keys.val 0 fun n lt => by
      obtain ⟨y,there',is',_⟩ := at_ n lt
      rw [Nat.zero_add,there',Option.some.injEq]; exact is']
  refine ⟨records',keys',out.val,done_,left,fun r m => ?_,fun r m used => ?_,fun r m used => ?_,all_keys,fun r _ => named r⟩
  · obtain ⟨x,there,is,_⟩ := at_ _ (inside r m)
    rw [← named r,FrameRetain.stays,there]
    simp only [ne_eq,Option.some.injEq,is,decide_eq_true_eq,Bool.not_eq_false]
  · obtain ⟨x,there,_,is⟩ := at_ _ (inside r m)
    have key := List.getElem?_eq_getElem (inside r m)
    have := FrameCies.survives (FrameCies.named (owners records.val)) _ 0 _ _ key (by rw [Nat.zero_add]; exact (named r).mpr used)
    rw [all_keys,key,← this]
    simp only [FrameRetain.moved,there,Option.getD_some,is ((named r).mpr used)]
  · obtain ⟨x,there,_,is⟩ := at_ _ (inside r m)
    simp only [FrameRetain.moved,there,Option.getD_some,is ((named r).mpr used)]
#print axioms retained
end FrameRetained
