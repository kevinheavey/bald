import FrameWholeLink
import FrameTrack

/-! The reached collector, independent of the binner. In particular the
absence of input sections excludes even the four-byte end marker. -/
open Aeneas Aeneas.Std Result bald_eh_frame
open bald_input_types (InputSectionId)

namespace DriverProductionFramesCollect
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Rows := Slice (Slice bald_layout_placement.Placement)

/-- Only the links used for a small collection. No file access, relocation
reader, parallel collector or hypothesis on the parser's answer. -/
structure Links (σ : Type) [Foreign σ] [Calls σ] : Prop where
  output : FrameOutput.Linked σ
  initial : bald_eh_frame.bald_eh_frame_collect.Found.Insts.CoreDefaultDefault.default
    (σ := σ) = ok ⟨false,false,false,false,false⟩
  serial : FrameWholeLink.Serial σ
  boxes : FrameTrack.Boxes σ

def EmptyCollection (eh : bald_layout_script_types.EhFrames) : Prop :=
  eh.frags.val = [] ∧ eh.size.val = 0 ∧ (eh.table ≠ .Omit → eh.fde_count.val = 0)

/-- No argument to the shipped serial collector needs a nonempty allocation. -/
theorem serial (links : Links σ) (sections : alloc.vec.Vec InputSectionId)
    (empty : sections.val = []) :
    ∃ eh, bald_eh_frame.bald_eh_frame_collect.collect_serial (σ := σ)
        CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash sections.deref (.new _) = ok (.Ok eh) ∧
      eh.frags.val = [] ∧ eh.size.val = 0 ∧ eh.fde_count.val = 0 := by
  obtain ⟨by_,run,out,good,_,_,origin⟩ := FrameSerial.serial (σ := FrameParsed.Shipped)
    CieKey.Insts.CoreCmpEq CieKey.Insts.CoreHashHash FrameWholeLink.key_same
    (.new _) (.new _) (by simp) [] (by simp) (by simp [FrameGather.count])
    (by simp [FrameGather.total])
  have nil : out = [] := List.eq_nil_iff_forall_not_mem.mpr fun e m => by
    obtain ⟨_,h,_⟩ := origin e m
    cases h
  subst out
  obtain ⟨eh,made,a,b,c⟩ := links.serial sections.deref (.new _) (.new _) (.new _) by_
    (by simp [alloc.vec.Vec.deref,empty]) (by simp) run
  have none := List.length_eq_zero_iff.mp good.frags.length_eq
  exact ⟨eh,made,by rw [a,none]; rfl,by rw [b]; simpa using good.size,
    by rw [c]; exact good.fdes⟩

/-- Both header settings. The tracked case starts the default builder
and never needs to finish a per-input tracker. -/
theorem collected (links : Links σ) (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics)
    (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (rows : Rows) (p : bald_eh_frame_policy.Policy) {sections : alloc.vec.Vec InputSectionId}
    (inputs : input_sections (σ := σ) par rows = ok sections) (empty : sections.val = []) :
    ∃ eh, collect_with_policy (σ := σ) par d files resolution rows p = ok (.Ok eh) ∧ EmptyCollection eh := by
  obtain ⟨eh,run,noFrags,zero,count⟩ := serial links sections empty
  obtain ⟨header,begins⟩ : ∃ header, core.bool.Bool.then
      (P.Insts.CoreOpsFunctionFnOnceTupleBox (σ := σ) bald_eh_frame_policy.HeaderPlanBuilder.Insts.CoreDefaultDefault)
      (p.header && !p.lld)
      (Box.Insts.CoreDefaultDefault.default bald_eh_frame_policy.HeaderPlanBuilder.Insts.CoreDefaultDefault) = ok header := by
    cases (p.header && !p.lld)
    · exact ⟨none,rfl⟩
    · have made := links.boxes.called bald_eh_frame_policy.HeaderPlanBuilder.Insts.CoreDefaultDefault
      simp only [FrameTrack.plan_default] at made
      simp only [core.bool.Bool.then,made,ite_true,bind_tc_ok]
      exact ⟨_,rfl⟩
  obtain ⟨result,call,frags,size,fdes⟩ := FrameOutput.collected links.output links.initial
    par d files resolution rows p inputs (by simp [empty]) (xs := []) (by rw [empty]; exact .nil)
    begins .nil (by simp) (.new _) (by simp) (eh := eh) run
  refine ⟨result,call,by rw [frags,noFrags],?_,fun table => by rw [fdes table,count]⟩
  rcases size with same | ⟨_,_,s,mem,_⟩
  · rw [same,zero]
  · simp [empty] at mem

/-- A failure before parsing passes through unchanged. -/
theorem failed (par : bald_par.Par) (d : bald_args_diagnostics.Diagnostics)
    (files : Slice bald_input_types.ObjectFile) (resolution : bald_resolve_types.Resolution)
    (rows : Rows) (p : bald_eh_frame_policy.Policy) {e}
    (inputs : input_sections (σ := σ) par rows = fail e) :
    collect_with_policy (σ := σ) par d files resolution rows p = fail e := by
  unfold collect_with_policy
  rw [inputs]
  simp

/-- A genuine Rust parse error at the next pair stops the gathering
loop, even if every subsequent section would be empty. -/
theorem parse_error (ids : Slice InputSectionId) (i : Nat)
    (parsed : alloc.vec.into_iter.IntoIter (core.result.Result (FrameOutput.Parsed σ) anyhow.Error))
    {id rest e tail} (next : ids.val.drop i = id :: rest) (bad : parsed.val = .Err e :: tail)
    (header input unsorted count kept) :
    gather_loop (σ := σ) ⟨⟨ids,i⟩,parsed⟩ header input unsorted count kept = ok (.Err e) := by
  obtain ⟨step,_,_⟩ := LoopRounds.item ids i id rest next
  obtain ⟨_,take,_⟩ := FrameGather.next_some parsed _ _ bad
  apply LoopRounds.last
  simp only [gather_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    step,take,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

#print axioms parse_error
#print axioms serial
#print axioms collected
#print axioms failed
end DriverProductionFramesCollect
