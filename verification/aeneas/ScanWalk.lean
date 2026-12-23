import Straight
import LoopRounds
import RelocScanWalk

/-! The sections of a file that the relocation scan visits. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_walk
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Walk
open bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the scan does with one section and its state: nothing for a dropped (0) or
merged (2) one. The parser of `.eh_frame` (1) gets no flags. -/
def Visit {T : Type} (hooks : Sections T) (outputs : Slice Std.U64) (headers : Slice bald_elf_abi.Shdr) (i : Std.Usize)
    (place : PlacementTarget) (t t' : T) : Prop :=
  if place = 0#u32 ∨ place = 2#u32 then t' = t
  else if place = 1#u32 then hooks.frames t i = ok (.Ok (),t')
  else ∃ index flags head, PlacementTarget.output_index place = ok index ∧ outputs.val[index.val]? = some flags ∧
    headers.val[i.val]? = some head ∧ hooks.section t i (decide (flags &&& head.sh_flags &&& 2#u64 ≠ 0#u64)) = ok (.Ok (),t')

theorem visit_exact {T : Type} (hooks : Sections T) (places : ScanTargets) (outputs : Slice Std.U64)
    (headers : Slice bald_elf_abi.Shdr) (i : Std.Usize) (place : PlacementTarget) (t t' : T)
    (at_ : ScanTargets.get places i = ok (some place)) (h : Visit hooks outputs headers i place t t') :
    visit hooks t places i outputs headers = ok (.Ok (),t') := by
  have same (n : Std.U32) : PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq place n = ok (decide (place = n)) := by
    simp only [PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq]
  have flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    simp only [bald_elf_types.SHF_ALLOC]; rw [Straight.shl _ _ (by decide)]; rfl
  unfold visit
  simp only [at_,core.option.Option.unwrap,Result.ofOption,bind_ok,bind_tc_ok,DROPPED,MERGE_SEC,EH_FRAME_SEC,PlacementTarget.DROPPED,
    PlacementTarget.MERGE,PlacementTarget.EH_FRAME,same]
  unfold Visit at h
  by_cases dropped : place = 0#u32
  · simp only [dropped,true_or,ite_true] at h
    simp only [dropped,decide_true,ite_true,h]
  by_cases merged : place = 2#u32
  · simp only [merged,or_true,ite_true] at h
    simp only [dropped,merged,h]
    rfl
  by_cases frames : place = 1#u32
  · simp only [dropped,merged,or_self,ite_false,frames,ite_true] at h
    simp only [dropped,merged,frames]
    exact h
  · simp only [dropped,merged,or_self,ite_false,frames] at h
    obtain ⟨index,flags,head,ri,is,this,run⟩ := h
    have out : Slice.index_usize outputs index = ok flags := by
      have lt := (List.getElem?_eq_some_iff.mp is).1
      obtain ⟨x,rx,vx⟩ := Straight.result (Slice.index_usize_spec outputs index lt)
      rw [rx,vx,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans is)]
    have own : Slice.index_usize headers i = ok head := by
      have lt := (List.getElem?_eq_some_iff.mp this).1
      obtain ⟨x,rx,vx⟩ := Straight.result (Slice.index_usize_spec headers i lt)
      rw [rx,vx,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans this)]
    simp only [dropped,merged,frames,decide_false,Bool.false_eq_true,ite_false,ri,out,own,flag,lift,bind_ok,bind_tc_ok]
    convert run using 2
    by_cases z : flags &&& head.sh_flags &&& 2#u64 = 0#u64 <;> simp [z]

/-- The scan visits the sections in order and stops at no other point. -/
theorem walk_keeps {T : Type} (hooks : Sections T) (places : ScanTargets) (outputs : Slice Std.U64)
    (headers : Slice bald_elf_abi.Shdr) (first last : Std.Usize) (count : core.ops.range.Range Std.Usize)
    (all : ScanTargets.indices places = ok count) (inside : first.val ≤ last.val ∧ last.val ≤ count.end.val)
    (keep : Nat → T → Prop) (step : ∀ t (i : Std.Usize), first.val ≤ i.val → i.val < last.val → keep i.val t →
      ∃ place t', ScanTargets.get places i = ok (some place) ∧ Visit hooks outputs headers i place t t' ∧ keep (i.val + 1) t')
    (t : T) (start : keep first.val t) :
    ∃ t', walk hooks t places ⟨first,last⟩ outputs headers = ok (.Ok (),t') ∧ keep last.val t' := by
  have a : massert (first ≤ last) = ok () := Straight.holds _ inside.1
  have b : massert (last ≤ count.end) = ok () := Straight.holds _ inside.2
  unfold walk
  simp only [a,all,b,bind_ok,bind_tc_ok]
  suffices go : ∀ k, ∀ (i : Std.Usize) t, first.val ≤ i.val → i.val + k = last.val → keep i.val t →
      ∃ t', walk_loop hooks t places outputs headers i last = ok (.Ok (),t') ∧ keep last.val t' from
    go (last.val - first.val) first t (Nat.le_refl _) (by omega) start
  intro k
  induction k with
  | zero =>
    intro i t _ at_ now
    have over : ¬i < last := by change ¬i.val < last.val; omega
    refine ⟨t,?_,by rwa [show last.val = i.val by omega]⟩
    unfold walk_loop
    refine LoopRounds.last ?_
    simp only [walk_loop.body,over,ite_false]
  | succ k ih =>
    intro i t low at_ now
    obtain ⟨place,t1,rp,does,next⟩ := step t i low (by omega) now
    obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; have := last.hBounds; scalar_tac)
    replace vj : j.val = i.val + 1 := vj
    obtain ⟨t2,rest,done_⟩ := ih j t1 (by omega) (by omega) (by rw [vj]; exact next)
    refine ⟨t2,?_,done_⟩
    unfold walk_loop at rest ⊢
    refine (LoopRounds.more ?_).trans rest
    have more : i < last := by change i.val < last.val; omega
    simp only [walk_loop.body,more,ite_true,visit_exact hooks places outputs headers i place t t1 rp does,uncurry,bind_ok,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry.branch,add,add',lift]

#print axioms walk_keeps
end Scan.Walk
