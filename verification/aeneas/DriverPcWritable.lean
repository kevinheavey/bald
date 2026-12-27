import DriverPcWritablePair
import DriverPcWritableHeaders

/-! The selected PC32 pair at the ordinary-address boundary. Use pc_pair
or pc_coverage for any permutation returned by merge. Here the canonical
host vector witnesses their applicability, and the ordinary caller runs
on the very same permutation, LOAD vector and assigned sections.
Pass.headers takes the remaining field-copy hypotheses at the writer. -/
open Aeneas Aeneas.Std Result
namespace DriverPcWritable
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open LoadStage DriverAddressPass.Route bald_layout_assign_addresses

theorem original_route (seed : BaldStage.Addresses)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit))) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    raw.val.Perm (hosts PC.program) ∧
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given raw)
        (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys ordered ids.slice v n o a scan last ∧
      n.val = 2 ∧ n.val ≤ ids.slice.val.length ∧ o.relro = true ∧ a.relro.size = 0#u64 ∧
      (∃ r rest w, ordinary.route (σ := Unit) (site ids.slice) false (over wrap (over DefaultCalls.given xs))
        (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)) writes =
        ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧
        OrdinaryRoute.Carried (site ids.slice) writes (answer a) r) ∧
      ∃ finish ≤ a.file.val, ∃ ts start, let data := placedAt seed o ys a finish
        LayoutStage.Sited (xs.val.map staged) data ∧ LayoutStage.Alone data ∧
        DefaultStage.Covers ids.slice ts data ∧ Laid (ordered.map staged) (ts.map staged) data start ∧
        ∀ g ∈ data.segments, DriverRoutePages.Safe g := by
  obtain ⟨ids,xs,ys,v,n,o,a,scan,last,run,pass,two,bound,on,empty,cover⟩ := pc_coverage seed exampleHosts
  exact ⟨request.1,request.2.1,request.2.2.1,exampleHosts,ids,xs,ys,v,n,o,a,scan,last,run,pass,
    two,bound,on,empty,pass.route (site_ok _) writes,cover⟩

#print axioms original_route
end DriverPcWritable
