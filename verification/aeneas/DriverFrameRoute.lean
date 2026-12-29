import DriverFrameRouteWalk
import DriverProductionFrames

/-! The two extractions have distinct Placement types. Read both from
one edited table of machine words, without assuming a route or a bound
on the length of each collector slice. -/
open Aeneas Aeneas.Std Result SystemLink LinkReference.Equivalence DriverGnuDomain
open DriverProductionFrames DriverProductionFramesCollect DriverFrameStorage

namespace DriverFrameRoute

abbrev StageRow := bald_output_apply_types.bald_layout_placement.Placement

def stage (q : Placement) : StageRow := ⟨⟨q.outSec⟩,⟨q.offset⟩⟩

def words (rows : Rows) : Table :=
  rows.val.map fun ps => ps.val.map fun p => ⟨p.out_sec.bv,p.offset.bv⟩

def Shared (s : BaldStage.Sections) (rows : Rows) : Prop :=
  ∀ f i, s.placements f i = (read (words rows) (f,i)).map stage

private theorem id32 (n : Nat) (h : n < 2^32) : ∃ id : Std.U32, id.val = n :=
  ⟨UScalar.ofNatCore n h,UScalar.ofNatCore_val_eq h⟩

theorem route {r : Resolved} {f i : Nat} {q : Placement}
    (safe : DriverFrameChoice.Decodes (view q)) : Route r f i (stage q) := by
  rcases DriverFrameChoice.alternatives safe
      (fun m : bald_output_apply_types.bald_layout_merge_types.MergeMapId => m.val)
      (fun o : bald_output_apply_types.bald_layout_merge_types.OutputSectionId => o.val)
      id32 id32 (target := (stage q).out_sec.val) (offset := (stage q).offset.val)
      rfl (fun _ => rfl) ok ok _ _
      (bald_output_apply_types.merge_exact (stage q))
      (bald_output_apply_types.output_exact (stage q).out_sec) with h | ⟨_,h⟩ | ⟨_,h⟩
  · exact .dropped h
  · exact .merged h
  · exact .output h

variable {disk args selection} {s : BaldStage.Sections} {rows : Rows}
  {t : Table} {ops : List (Index × Edit)}

theorem binned (ask : AsksSystemFor inv disk args selection)
    (files : DirectFiles disk selection.link.source)
    (made : Produced selection.link.source t)
    (run : ops.foldlM edit t = some (words rows)) (shared : Shared s rows)
    (few : selection.link.source.files.size ≤ 2^32) :
    Binned selection.link.source s rows := by
  obtain ⟨safe,size,short⟩ := final_table ask files made run
  constructor
  · intro f i p hit
    rw [shared] at hit
    obtain ⟨q,slot,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact route (safe _ q slot)
  · intro f ps i p file slot
    refine ⟨stage ⟨p.out_sec.bv,p.offset.bv⟩,?_,rfl,rfl⟩
    rw [shared]
    simp [DriverFrameStorage.read,words,file,slot]
  · simpa only [words,List.length_map] using size.le.trans few
  · intro ps mem
    obtain ⟨f,hit⟩ := List.mem_iff_getElem?.mp mem
    have bound := (short f (ps.val.map fun p => ⟨p.out_sec.bv,p.offset.bv⟩)
      (by simp [words,hit])).2
    rw [List.length_map] at bound
    omega

open bald_eh_frame in
/-- The collector only reads the placement slices. For this call we can
construct the stage lookup directly. The other fields of Sections are
unobserved, so no external stage or reborrow premise is required. -/
theorem collect {σ : Type} [Foreign σ] [Calls σ]
    (ask : AsksSystemFor inv disk args selection) (direct : DirectFiles disk selection.link.source)
    (made : Produced selection.link.source t)
    (run : ops.foldlM edit t = some (words rows))
    (few : selection.link.source.files.size ≤ 2^32)
    (links : Links σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics)
    (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (policy : bald_eh_frame_policy.Policy) :
    input_sections (σ := σ) par rows = ok (.new _) ∧
    ∃ eh, collect_with_policy (σ := σ) par d files resolution rows policy = ok (.Ok eh) ∧
      EmptyCollection eh := by
  let s : BaldStage.Sections :=
    ⟨[],fun f i => (read (words rows) (f,i)).map stage,[],fun _ => [],[],[],none,[]⟩
  have bin := binned ask direct made run (s := s) (fun _ _ => rfl) few
  exact DriverProductionFrames.collect ask direct bin links par d files resolution policy

#print axioms route
#print axioms binned
#print axioms collect
end DriverFrameRoute
