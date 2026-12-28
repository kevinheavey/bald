import DriverClassifiedFeedsRun
import DriverPcDispatched
import DriverPcCombinedHandoff
import DriverPcMetadataJoinPair

/-! GNU serial projection up to bin_finish bb607. The classifier and both
dispatch borrows belong to the actual returned fields. Use the pair's raw
merge and COMMON projections, serial None and unscripted plans. Transfer
of these projections to the Rust constructor, resolution, options and
reader fields remains upstream, as do the component MIR contracts. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch DriverPcDispatched DriverPcCombine
open DriverPcMetadataJoin (Handoff marked)
open DriverPcMetadata (absent)
namespace DriverPcSerial
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

abbrev Returned := Handoff × List Std.U32 × DriverPcMetadata.Metadata

/-- No prescan. The metadata projection takes the actual stage returned
by the ordering, merge and COMMON projection. -/
noncomputable def to607 (start : DriverPcCombinedHandoff.Cut) (force common : Bool)
    (plans : List Unit) : Option Returned :=
  (DriverPcCombinedHandoff.through start none force common plans).bind marked

/-- Index both calls by the one returned value. No free intermediate
storage, independent metadata result or classification hypothesis. -/
structure Produced (seed : BaldStage.Addresses) (threads masks : Nat)
    (links : Nat → Nat → Bool) (force : Bool) (v : Returned) : Prop where
  dispatch : AtMerge DriverClassifiedFeeds.row links threads masks seed v.1.outsecs v.1.placements
  exit : to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force pcCommon [] = some v

variable {seed : BaldStage.Addresses} {threads masks : Nat} {links : Nat → Nat → Bool}
  {force : Bool} {v : Returned} {out : bald_layout_bin_serial.bald_layout_script_types.OutSecs}
  {rows : List Mir.Table}

theorem atMerge (a : AtMerge DriverClassifiedFeeds.row links threads masks seed out rows)
    (force : Bool) :
    DriverPcHosts.Run PC.program out rows ∧
    DriverPcCombinedHandoff.through ⟨out,rows,pcMerge⟩ none force pcCommon [] =
      some (emptyResult out rows 3) ∧
    DriverPcMetadataJoin.resume (emptyResult out rows 3) = some (.marked out rows [] absent) ∧
    to607 ⟨out,rows,pcMerge⟩ force pcCommon [] = some (emptyResult out rows 3,[],absent) := by
  have cut := a.carry pcMerge
  have r := (a.combine pcMerge cut).2.2.2.2.2.2.1
  rw [a.side.finish] at cut
  obtain ⟨_,_,_,_,_,z,_,joined,eq,_⟩ := DriverPcCombinedHandoff.resume r force cut
  rw [eq] at joined
  obtain ⟨mid,metadata,last⟩ := DriverPcMetadataJoin.through r none force
  rw [mid] at metadata last
  exact ⟨r,joined,metadata,by rw [to607,joined]; exact last⟩

/-- Arbitrary successful calls, with no emptiness assumptions on the
candidate lists or the COMMON flag. This does not establish existence. -/
theorem onReturn (seed : BaldStage.Addresses)
    (d : Mir.bin_impl gnu (original.map source) masks threads DriverClassifiedFeeds.emit links out rows)
    {inputs common plans} (ok : to607 ⟨out,rows,inputs⟩ force common plans = some v) :
    inputs = pcMerge ∧ common = pcCommon ∧ plans = [] ∧
    v = (emptyResult out rows 3,[],absent) ∧ Produced seed threads masks links force v := by
  have a := DriverPcDispatched.coverage DriverClassifiedFeeds.feeds seed d
  obtain ⟨r,_,_,last⟩ := atMerge a force
  have stage := ok
  unfold to607 at stage
  obtain ⟨mid,ret,_⟩ := Option.bind_eq_some_iff.mp stage
  obtain ⟨rfl,rfl,rfl,_⟩ := (DriverPcCombinedHandoff.serial_iff (force := force) r _ _ _).mp ret
  have eq := Option.some.inj (ok.symm.trans last)
  subst v
  exact ⟨rfl,rfl,rfl,rfl,a,last⟩

theorem produce (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool)
    (force : Bool) : ∃! v, Produced seed threads 2 links force v := by
  obtain ⟨o,ps,a,unique⟩ := dispatched DriverClassifiedFeeds.feeds seed threads links
  have last := (atMerge a force).2.2.2
  refine ⟨(emptyResult o ps 3,[],absent),⟨a,last⟩,?_⟩
  intro w h
  obtain ⟨e,f⟩ := unique _ _ h.dispatch.returned
  have ret := h.exit
  rw [e,f] at ret
  exact Option.some.inj (ret.symm.trans last)

/-- Consumer view at bb607. Both the full stage and the marked mutable
arguments refer to the dispatch arenas, including the dropped slots. -/
theorem Produced.tail (h : Produced seed threads masks links force v) :
    DriverPcHosts.Run PC.program v.1.outsecs v.1.placements ∧
    v.1 = emptyResult v.1.outsecs v.1.placements 3 ∧ v.2 = ([],absent) ∧
    DriverPcMetadataJoin.resume v.1 = some (.marked v.1.outsecs v.1.placements [] absent) ∧
    DriverPcMetadataJoin.Sources v.1.outsecs v.1.placements ∧
    v.1.placements.map (·.val) = DriverPcMetadataJoin.arenas := by
  obtain ⟨r,_,mark,last⟩ := atMerge h.dispatch force
  have e := Option.some.inj (h.exit.symm.trans last)
  have stage := congrArg Prod.fst e
  exact ⟨r,stage,congrArg Prod.snd e,(congrArg DriverPcMetadataJoin.resume stage).trans mark,
    DriverPcMetadataJoin.sources r,DriverPcMetadataJoin.both r⟩

/-- Both tables exist. Feeding the marked result with their order
reversed cannot describe another return on these inputs. -/
theorem Produced.reject (h : Produced seed threads masks links force v) :
    to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force pcCommon [] ≠
      some ({v.1 with placements := v.1.placements.reverse},v.2) ∧
    to607 ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force pcCommon [] ≠
      some ({v.1 with many_merge_frags := true},v.2) := by
  rw [h.exit]
  constructor
  · intro e
    have rev : v.1.placements = v.1.placements.reverse :=
      congrArg (fun t : Returned => t.1.placements) (Option.some.inj e)
    obtain ⟨a,b,t,l,r,_⟩ := h.dispatch.fields.2.1
    rw [t,List.reverse_cons,List.reverse_singleton,List.singleton_append] at rev
    have ab := (List.cons.inj rev).1
    rw [ab,r] at l
    contradiction
  · intro e
    have flag : v.1.many_merge_frags = true :=
      congrArg (fun t : Returned => t.1.many_merge_frags) (Option.some.inj e)
    rw [h.tail.2.1] at flag
    exact Bool.false_ne_true flag

#print axioms Produced.tail
#print axioms Produced.reject
#print axioms atMerge
#print axioms onReturn
#print axioms produce
end DriverPcSerial
