import DriverPcToPlacedDelivery
import DriverPcToPlacedStrip
import BaldStageNames

/-! Both parsed commands feed the same section and address projections.
The command still controls the symbol table policy. The setting still
(-z rodynamic) and the header writer's protection bit are separate. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

open LinkReference LinkReference.Equivalence CoreLink LinkEvaluate
open DriverStripParity DriverStripParity.Controls
open DriverPcFinalBin (Returned route readCut)

/-- Project only settings that the stage interface names. -/
def options (strip : Bool) : BaldStage.Settings :=
  let j := stripCommand strip
  {entry := j.options.start.bytes, forced := j.options.forced.map (·.bytes),
   defined := j.options.definitions.map fun a => (a.name.bytes,a.value)
   gc := j.gc, index := j.frameHeader, finish := j.finish, words := stripArgs strip}

theorem siteFields (ids : alloc.vec.Vec OrderCalls.Given.Id) (strip : Bool) :
    let i := site ids.slice
    let j := stripCommand strip
    SiteFields i PC.program ∧ i.order = ids.slice ∧ i.script.isSome = j.options.script.isSome ∧
    i.control.ld_lld = PC.program.options.lazy ∧ i.now = PC.program.options.now ∧
    i.relro_enabled = PC.program.options.relro ∧ i.page.val = PC.program.options.pageSize ∧
    i.base.val = 4194304 ∧ i.headers_size.val = 288 ∧ i.arch = .X86_64 ∧
    i.script_plans.val = [] ∧ (options strip).index = false ∧ (options strip).gc = false := by
  have cmd := DriverPcRelro.enabled
  refine ⟨site_ok _,rfl,?_,?_,cmd.later.symm,cmd.on_.symm,cmd.page.symm,rfl,rfl,rfl,rfl,?_,?_⟩
  · rw [(stripFlags strip).2.2.1]; rfl
  · exact DriverPcRetention.flags.2.2.2.1.symm
  · cases strip <;> rfl
  · cases strip <;> rfl

/-- Read the actual two typed fields with the route selected by this argv.
The strip cases do not get independent storage witnesses. -/
def Selected (strip : Bool) (b : Returned) : Prop :=
  let cfg := options strip
  (job strip paths >>= System.program).run PC.files = .ok PC.program ∧
  BaldStage.SameOptions cfg (stripCommand strip) ∧
  cfg.finish.strip = (if strip then .all else .nothing) ∧ cfg.finish.buildId = none ∧
  DriverPcLastProfile.profile cfg.words PC.program.options.script.isSome =
    some (false,true,false,false,false) ∧
  DriverPcLastProfile.mergeSections PC.program.options.lazy = some true ∧
  (route true cfg.words).bind (readCut b.outsecs b.placements) = some b

theorem selected {b : Returned} {out rows}
    (tail : DriverPcLast.Tail out rows [] DriverPcMetadata.absent true true false b)
    (strip : Bool) : Selected strip b := by
  obtain ⟨_,_,_,_,_,result,same,placed,_⟩ := tail
  refine ⟨stripRun _,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,(stripJob strip).2.2.2.1,
    (stripFlags strip).2.2.2.1,stripProfile _,DriverPcLastProfile.merge.1,?_⟩
  change (route true (stripArgs strip)).bind _ = _
  rw [(stripTail strip true).2,same,placed]
  rw [DriverPcFinalBin.binFinish,DriverPcFinalBin.frameOK.1,DriverPcFinalBin.frameOK.2,
    DriverPcFinalBin.routed] at result
  exact result

variable {σ : Type} [bald_output_header_layout.Foreign σ]

/-- Supply call := call.bind DriverPcMetadataJoin.resume and the
second conjunct of DriverPcMetadataJoin.through, or the same equation
from an earlier serial producer. The post-mark route is shared. -/
theorem both {out rows} (run : Run PC.program out rows) {call : Option DriverPcMetadata.Exit}
    (exit : call = some (.marked out rows [] DriverPcMetadata.absent))
    (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses) (feed : DriverPcRetention.Feed) :
    ∃ b data, call.bind (DriverPcLast.resume DriverPcMetadata.site true false) = some b ∧
      b.outsecs = out ∧ b.placements = rows ∧
      Placed b x seed feed data ∧ ∀ strip, Selected strip b := by
  obtain ⟨b,data,e,h,k,t,p⟩ := onMarked run exit x seed feed
  exact ⟨b,data,e,h,k,p,selected t⟩

#print axioms siteFields
#print axioms selected
#print axioms both
end DriverPcToPlaced
