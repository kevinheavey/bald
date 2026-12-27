import DriverPcLastAnswers

/-! The same PC32 storage on both sides of the metadata call.
The proof starts with the existing serial projection after commons.
It does not establish the earlier transfer of BinCore or the Rust
parser and classifier. Unobserved Rust calls use their normal-return
contracts. Only the section and placement slots are typed as in the
serial translation. The other slots retain their ULLBC origins. -/
open Aeneas Aeneas.Std
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
namespace DriverPcLast
open DriverPcHosts DriverPcMetadata DriverPcFinalBin LoadStage
open Control_bald_layout_bin
open scoped DriverAddressPass.Route

/-- Read the result directly from the combined path using the actual
marked values. The prefix stops before marking on the build-ID arm.
None denotes a boundary of the projection, not a production error. -/
def resume (s : DriverPcMetadata.Site) (emptyLines fragment : Bool) : DriverPcMetadata.Exit → Option Returned
  | .buildId .. => none
  | .marked out rows _ md =>
    (answers s md emptyLines fragment).bind fun tests =>
      if accepts fn_bin_finish data_fn_bin_finish (markRows.dropLast ++ tailRows) 1022 tests &&
          frame 64 && frame 63 then
        (fields data_fn_bin_finish).bind (readCut out rows)
      else none

theorem joined {out rows after ps hs md} (r : Run PC.program out rows)
    (exit : interval site out rows = some (.marked after ps hs md)) (on : Bool) :
    (interval site out rows).bind (resume site true false) =
      DriverPcFinalBin.binFinish on after ps := by
  obtain ⟨_,tests,actual,_,path,slots,_⟩ := flow r exit on
  rw [exit,Option.bind_some,resume,actual,Option.bind_some,path,frameOK.1,frameOK.2,slots,
      DriverPcFinalBin.binFinish,frameOK.1,frameOK.2,routed]
  rfl

theorem stopped {out rows} (r : Run PC.program out rows) (emptyLines fragment : Bool) :
    (interval {site with buildId := true} out rows).bind
      (resume {site with buildId := true} emptyLines fragment) = none := by
  rw [requested r]
  rfl

/-- Index the original two tables, including both zero-sized inputs.
The second text starts at eight, and the second data byte at one. -/
def Ready (b : Returned) : Prop :=
  Handoff b ∧ DataRows b.placements ∧
  At b 0 1 0 0 ∧ At b 0 3 1 0 ∧ At b 0 4 2 0 ∧
  At b 1 1 0 8 ∧ At b 1 2 1 1 ∧ At b 1 3 2 0 ∧
  ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
    bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks
      (over OrderCalls.given (vector b.outsecs)) (LayoutExample.link false) 62#u16 false () =
        Result.ok (ids,over OrderCalls.given xs) ∧
    DriverPcWritable.Pass PC.program (DriverPcWritable.site ids.slice) xs ys Actual.ordered
      ids.slice v n o a scan last

/-- Keep the actual marked exit as an input. Its values select the
tests, supply the final two typed fields and determine the same
address-pass input. In remaining, the plan, metadata and hosted slots
are at indices 7, 14 and 18 respectively. -/
def Tail (after : OutSecs) (ps : Rows) (hs : List Std.U32) (md : DriverPcMetadata.Metadata)
    (on orderingEmpty fragment : Bool) (b : Returned) : Prop :=
  Run PC.program after ps ∧
  geometry after = [(0,9,6),(0,2,3),(0,0,3)] ∧ hs = [] ∧ md = absent ∧
  (∃ tests, answers site md orderingEmpty fragment = some tests ∧
    observe on args = some tests ∧
    accepts fn_bin_finish data_fn_bin_finish (markRows.dropLast ++ tailRows) 1022 tests = true) ∧
  DriverPcFinalBin.binFinish on after ps = some b ∧
  b.outsecs = after ∧ b.placements = ps ∧ b.remaining = sources.drop 2 ∧
  b.remaining[7]? = some (.localVal "_18") ∧
  b.remaining[14]? = some (.localVal "_1377") ∧
  b.remaining[18]? = some (.localVal "_947") ∧ Ready b

theorem transfer {out rows after ps hs md} (run : Run PC.program out rows)
    (exit : interval site out rows = some (.marked after ps hs md)) (on : Bool) :
    after = out ∧ ps = rows ∧ ∃ b, Tail after ps hs md on true false b := by
  obtain ⟨same,kept,empty,none_,shape,data⟩ := unchanged run exit
  obtain ⟨_,tests,actual,agree,path,_,plansAt,metadataAt,hostedAt⟩ := flow run exit on
  have carried : Run PC.program after ps := by rw [same,kept]; exact run
  obtain ⟨b,result,sections,placements_,rest,handoff⟩ := DriverPcFinalBin.finish on carried
  obtain ⟨a,c,d,e,f,g⟩ := DriverPcFinalBin.placements handoff
  exact ⟨same,kept,b,carried,shape,empty,none_,⟨tests,actual,agree,path⟩,result,sections,placements_,rest,
    by rw [rest]; exact plansAt,by rw [rest]; exact metadataAt,by rw [rest]; exact hostedAt,
    handoff,by rw [placements_]; exact data,a,c,d,e,f,g,DriverPcFinalBin.layout on carried result⟩

theorem buildIdStops {out rows} (run : Run PC.program out rows) :
    interval {site with buildId := true} out rows = some (.buildId out rows) ∧
    ¬ ∃ after ps hs md, interval {site with buildId := true} out rows =
      some (.marked after ps hs md) := by
  refine ⟨requested run,?_⟩
  rintro ⟨_,_,_,_,e⟩
  rw [requested run] at e
  cases e

theorem needsBoth {b : Returned} (ready : Ready b) : b.placements[1]? ≠ none := by
  obtain ⟨table,_,present,_⟩ := ready.2.2.2.2.2.1
  rw [present]
  simp

#print axioms joined
#print axioms stopped
#print axioms transfer
#print axioms buildIdStops
#print axioms needsBoth
end DriverPcLast
