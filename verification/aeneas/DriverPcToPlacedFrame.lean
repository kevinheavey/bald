import DriverPcMetadataJoinRows
import DriverPcToPlacedBoth
import DriverPcToPlacedRows
import DriverPlacedWordLayout

/-! Supply the downstream copy boundary at the projected stage types.
The caller's unrelated metadata, symbol results and opaque fields do
not supply any placement, address vector, size, order or file bound. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

open DriverPcFinalBin (Returned)
open DriverPlacedWord (sections Frame)
open DriverAppliedWord (CopySite)
open DriverPcRetention (Feed)
open HeaderHandover (Layout)

variable {σ β : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]
    {x : Layout (σ := σ)} {seed data : BaldStage.Addresses}
    {b : Returned} {feed : Feed}

/-- Decoding commutes with transporting the original tables into
BaldStage.Sections, including absent files and absent rows. -/
theorem agreement (initial : BaldStage.Sections) (b : Returned) (file sec : Nat) :
    ((sections initial b.outsecs b.placements).placements file sec).map
      (fun p => (bald_output_apply_types.bald_layout_placement.PlacementTarget.output_section p.out_sec,
        p.offset.val)) = read b file sec := by
  unfold DriverPlacedWord.sections
  change (DriverPlacedWord.placements b.placements file sec).map _ = _
  unfold DriverPlacedWord.placements read
  cases b.placements[file]? with
  | none => rfl
  | some t => rw [Option.bind_some,Option.bind_some,Option.map_map]; rfl

theorem frame (placed : Placed b x seed feed data) (initial : BaldStage.Sections)
    (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    let sections' := sections initial b.outsecs b.placements
    LayoutStage.Sited sections'.outputs data ∧ LayoutStage.Alone data ∧
    data.values = seed.values ∧ data.entry = seed.entry ∧
    ∃ text, ∃ job : CopySite β, ∀ still protect,
      Frame x seed initial still protect sections' data text job := by
  obtain ⟨run,ready,_,ids,xs,ys,v,n,o,a,_,_,after,s,last,r,arr,rank,_,_,_,_,_,_,pass,
    rfl,headers,_,sited,alone,done⟩ := placed
  have tabs := ready.1.1
  have raw := ready.1.2.1
  have first : (vector b.outsecs).val[0]? = some Actual.code := by rw [raw,concrete]; rfl
  obtain ⟨_,t,h,head⟩ := DriverPlacedWord.assigned pass (done false true) rank first rfl rfl rfl
  obtain ⟨job,loc⟩ := h.locate blank
  refine ⟨sited,alone,rfl,rfl,t,job,fun still protect => ?_⟩
  have delivery := done still protect
  obtain ⟨extent,_⟩ := DriverPlacedWord.assigned pass delivery rank first rfl rfl rfl
  exact ⟨⟨b.outsecs,b.placements,ids,xs,ys,after.slice,v,n,o,a,s,last,r,run,tabs,raw,
    rfl,arr,rank,pass,delivery,rfl,extent⟩,DriverPlacedWord.pair tabs initial,loc,headers,head⟩

/-- Feed just the serial Run and the exit equation of
DriverPcMetadataJoin.through. Both commands have one returned record,
one address vector and one copy job. The policy bits are quantified
after choosing that job and independently of the strip request. -/
theorem bb607 {out rows} (run : Run PC.program out rows) {call : Option DriverPcMetadata.Exit}
    (exit : call = some (.marked out rows [] DriverPcMetadata.absent))
    (x : Layout (σ := σ)) (seed : BaldStage.Addresses) (feed : Feed)
    (initial : BaldStage.Sections) (blank : DriverProductionApplyTables.Copy.Output (σ := β)) :
    ∃ b data text, ∃ job : CopySite β,
      call.bind (DriverPcLast.resume DriverPcMetadata.site true false) = some b ∧
      b.outsecs = out ∧ b.placements = rows ∧
      b.placements.map (·.val) = DriverPcMetadataJoin.arenas ∧ Placed b x seed feed data ∧
      (∀ strip, Selected strip b) ∧
      ∀ still protect, Frame x seed initial still protect (sections initial out rows) data text job := by
  obtain ⟨b,d,e,o,p,w,sel⟩ := both run exit x seed feed
  obtain ⟨_,_,_,_,t,j,f⟩ := frame w initial blank
  rw [o,p] at f
  exact ⟨b,d,t,j,e,o,p,DriverPcMetadataJoin.both w.1,w,sel,f⟩

#print axioms agreement
#print axioms frame
#print axioms bb607
end DriverPcToPlaced
