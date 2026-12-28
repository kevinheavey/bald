import DriverPcSerialPair
import DriverPcLast

/-! Bind the normal PC32 serial return to the exit of mark_metadata_storage.
The tail sees the hosted IDs and MetadataLayout from the same tuple as the
stage, and the ordering options read by the projected GNU caller. Only the
two mutable fields are typed in the returned Bin. The other fields have
the operand origins supplied by DriverPcFinalBin. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence DriverPositiveExample DriverRouteEvidence.Witness
open DriverPcSerial (Produced to607)
open DriverPcLast (Tail Ready)
open DriverPcLastProfile (profile mergeSections)
open DriverPcMetadata (site absent)
open DriverPcCombine (pcMerge pcCommon emptyResult)
namespace DriverPcBinReturn
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Stage := DriverPcSerial.Returned
abbrev Bin := DriverPcFinalBin.Returned

/-- Pass the marked fields directly. This does not rerun the metadata
interval or substitute a constant metadata record for its result. -/
noncomputable def invoke
    (k : DriverPcMetadata.Site → Bool → Bool → DriverPcMetadata.Exit → Option Bin)
    (v : Stage) : Option Bin := do
  let (script,empty,fragment,_,_) ← profile args PC.program.options.script.isSome
  k {site with scripted := script} empty fragment
    (.marked v.1.outsecs v.1.placements v.2.1 v.2.2)

noncomputable abbrev finish := invoke DriverPcLast.resume

theorem invoke_eq (k : DriverPcMetadata.Site → Bool → Bool → DriverPcMetadata.Exit → Option Bin)
    (v : Stage) :
    invoke k v = k site true false (.marked v.1.outsecs v.1.placements v.2.1 v.2.2) := by
  simp only [invoke,DriverPcLastProfile.pc,Bind.bind,Option.bind]
  rw [show {site with scripted := false} = site from rfl]

noncomputable def through (start : DriverPcCombinedHandoff.Cut) (force common : Bool)
    (plans : List Unit) : Option Bin :=
  (to607 start force common plans).bind finish

variable {seed : BaldStage.Addresses} {threads masks : Nat} {links : Nat → Nat → Bool}
  {force : Bool} {v : Stage} {b : Bin}

/-- Recover the script plan input of the metadata interval from the
serial arm and the actual stage. The property count comes from the
same complete name scan as the caller's propertyInputs. -/
theorem inputs (h : Produced seed threads masks links force v) :
    profile args PC.program.options.script.isSome = some (false,true,false,false,false) ∧
    mergeSections PC.program.options.lazy = some true ∧
    DriverPcFinalBin.orderedOrphans true = some false ∧
    DriverPcLast.plans PC.program.options.script.isSome = some v.1.script_plans ∧
    DriverPcLast.propertyInputs = some (DriverPcMetadata.matchesAny [".note.gnu.property"]) ∧
    DriverPcLast.Entry v.1.outsecs v.1.placements false ∧
    DriverPcMetadataJoin.resume v.1 = DriverPcMetadata.interval site v.1.outsecs v.1.placements ∧
    DriverPcMetadataJoin.resume v.1 =
      some (.marked v.1.outsecs v.1.placements v.2.1 v.2.2) := by
  obtain ⟨r,stage,md,mark,_⟩ := h.tail
  have ps : v.1.script_plans = [] := congrArg (·.script_plans) stage
  refine ⟨DriverPcLastProfile.pc,DriverPcLastProfile.merge.1,DriverPcLastProfile.merge.2,
    ?_,?_,DriverPcLast.entry r,?_,?_⟩
  · rw [DriverPcMetadataJoin.scriptless,ps]
    exact DriverPcLast.emptyPlans.1
  · rw [DriverPcMetadata.noInputs.1,DriverPcLast.properties]
  · rw [DriverPcMetadataJoin.resume,DriverPcMetadataJoin.scriptless,ps]
    rfl
  · rw [md]; exact mark

theorem finish_eq (h : Produced seed threads masks links force v) :
    finish v = (DriverPcMetadataJoin.resume v.1).bind (DriverPcLast.resume site true false) := by
  have mark := (inputs h).2.2.2.2.2.2.2
  rw [mark,Option.bind_some]
  exact invoke_eq DriverPcLast.resume v

/-- The exact consumer interface of onMarked, with its call, actual
stage and both mutable operands fixed by the serial producer. -/
theorem onMarked (h : Produced seed threads masks links force v) :
    ∃ b, finish v = some b ∧
      (DriverPcMetadataJoin.resume v.1).bind (DriverPcLast.resume site true false) = some b ∧
      DriverPcFinalBin.binFinish true v.1.outsecs v.1.placements = some b ∧
      b.outsecs = v.1.outsecs ∧ b.placements = v.1.placements ∧
      Tail v.1.outsecs v.1.placements [] absent true true false b ∧ Ready b := by
  obtain ⟨r,_,_,mark,_⟩ := h.tail
  obtain ⟨bin,ret,final,same,placed,t,ready⟩ := DriverPcLast.onMarked r mark
  exact ⟨bin,(finish_eq h).trans ret,ret,final,same,placed,t,ready⟩

/-- The tail result fixes the entire Bin, including the other twenty
operand origins. No independent placement witness is chosen. -/
theorem identify (h : Produced seed threads masks links force v) (ret : finish v = some b) :
    b = ⟨v.1.outsecs,v.1.placements,DriverPcFinalBin.sources.drop 2⟩ ∧
    Tail v.1.outsecs v.1.placements v.2.1 v.2.2 true true false b ∧ Ready b ∧
    DriverPcMetadataJoin.Sources b.outsecs b.placements ∧
    b.placements.map (·.val) = DriverPcMetadataJoin.arenas := by
  obtain ⟨bin,got,_,final,same,placed,t,ready⟩ := onMarked h
  obtain rfl := Option.some.inj (got.symm.trans ret)
  obtain ⟨_,_,md,_,src,arena⟩ := h.tail
  refine ⟨Option.some.inj (final.symm.trans (DriverPcFinalBin.transport true _ _)),?_,ready,?_,?_⟩
  · rw [md]; exact t
  · rw [same,placed]; exact src
  · rw [placed]; exact arena

open DriverPcDispatch in
theorem onReturn (seed : BaldStage.Addresses) {out rows inputs common plans}
    (d : Mir.bin_impl gnu (original.map source) masks threads DriverClassifiedFeeds.emit links out rows)
    (ret : through ⟨out,rows,inputs⟩ force common plans = some b) :
    inputs = pcMerge ∧ common = pcCommon ∧ plans = [] ∧
    Produced seed threads masks links force (emptyResult out rows 3,[],absent) ∧
    b = ⟨out,rows,DriverPcFinalBin.sources.drop 2⟩ ∧
    Tail out rows [] absent true true false b ∧ Ready b := by
  obtain ⟨stage,ok,last⟩ := Option.bind_eq_some_iff.mp ret
  obtain ⟨i,c,p,rfl,h⟩ := DriverPcSerial.onReturn seed d ok
  obtain ⟨eq,t,ready,_⟩ := identify h last
  exact ⟨i,c,p,h,eq,t,ready⟩

/-- Existence and uniqueness for the two-file dispatch, separate from
identification of arbitrary successful calls. -/
theorem pc (seed : BaldStage.Addresses) (threads : Nat) (links : Nat → Nat → Bool)
    (force : Bool) :
    ∃! p : Stage × Bin, Produced seed threads 2 links force p.1 ∧
      through ⟨p.1.1.outsecs,p.1.1.placements,pcMerge⟩ force pcCommon [] = some p.2 ∧
      Tail p.1.1.outsecs p.1.1.placements [] absent true true false p.2 ∧ Ready p.2 := by
  obtain ⟨stage,h,unique⟩ := DriverPcSerial.produce seed threads links force
  obtain ⟨bin,ret,_,_,_,_,t,ready⟩ := onMarked h
  have call : through ⟨stage.1.outsecs,stage.1.placements,pcMerge⟩ force pcCommon [] = some bin := by
    rw [through,h.exit,Option.bind_some,ret]
  refine ⟨(stage,bin),⟨h,call,t,ready⟩,?_⟩
  rintro ⟨w,z⟩ ⟨hw,ok,_⟩
  obtain rfl := unique w hw
  exact Prod.ext rfl (Option.some.inj (ok.symm.trans call))

/-- Interface to DriverPcToPlaced.returned on the actual Bin. The
interval here is the very call that produced the marked fields. -/
theorem forPlaced (h : Produced seed threads masks links force v)
    (ret : through ⟨v.1.outsecs,v.1.placements,pcMerge⟩ force pcCommon [] = some b) :
    (DriverPcMetadata.interval site v.1.outsecs v.1.placements).bind
      (DriverPcLast.resume site true false) = some b ∧
    b.outsecs = v.1.outsecs ∧ b.placements = v.1.placements ∧
    DriverPcHosts.Run PC.program b.outsecs b.placements ∧ Ready b := by
  rw [through,h.exit,Option.bind_some] at ret
  obtain ⟨eq,_,ready,_⟩ := identify h ret
  have same : b.outsecs = v.1.outsecs := congrArg DriverPcFinalBin.Returned.outsecs eq
  have ps : b.placements = v.1.placements := congrArg DriverPcFinalBin.Returned.placements eq
  refine ⟨?_,same,ps,?_,ready⟩
  · rw [← (inputs h).2.2.2.2.2.2.1,← finish_eq h,ret]
  · rw [same,ps]; exact h.tail.1

#print axioms forPlaced
#print axioms invoke_eq
#print axioms inputs
#print axioms finish_eq
#print axioms onMarked
#print axioms identify
#print axioms onReturn
#print axioms pc
end DriverPcBinReturn
