import DriverRetryPackRoute
import DriverPcWritablePair

/-! Apply the pack argument to the PC32 pair with RELRO enabled. Keep
the merge order arbitrary. The route and the retry reader share one
assigned vector, including the empty BSS host. -/
open Aeneas Aeneas.Std Result
namespace DriverRetryPack
open DriverPcWritable DriverProductionRetry LoadStage
open DriverAddressPass DriverAddressPass.Route
open LinkReference.Equivalence.DriverPositiveExample
open LinkReference.Equivalence.DriverRouteEvidence (Layout)
open bald_layout_assign_addresses

variable {G E D B T A H : Type} {tag : D → Option T} {box : D → B}
  {got : G} {eh : E} {l : Layout} {results : List ScanResult}

/-- The handle type and the assignment call are arbitrary. In the driver
instantiate assign with c.assign at the first hint and the prepared shape.
No bound on addresses is needed to establish the copies themselves. -/
theorem pair {before : Slice Step.Section} (merge : before.val.Perm (hosts PC.program))
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := Unit)))
    (plan : E → Option A) (clear : G → Bool)
    (scans : Collected results l.relaxableGot) (plain : plan eh = none)
    (collected : clear got = collect (fun t : ScanResult => t.relaxable_got) results)
    (assign : Option H) (output : H → Output G E B) (seed : H → Fields) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks (over OrderCalls.given before)
        (LayoutExample.link false) 62#u16 false () = ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys ordered ids.slice v n o a scan last ∧
      o.relro = true ∧
      ∃ r rest w, ordinary.route (σ := Unit) (site ids.slice) false
        (over wrap (over DefaultCalls.given xs))
        (DefaultCalls.vec seg (DefaultCalls.vec DefaultCalls.back v)) writes =
          ok (some (.Ok r),over wrap (over DefaultCalls.given ys),rest,w) ∧
        OrdinaryRoute.Carried (site ids.slice) writes (answer a) r ∧
        ((∃ b, assign = some b ∧ DriverRetryCopy.Returns tag box ⟨ys.val,got,eh,none⟩ (output b) ∧
          (seed b).header = none) →
        ∃ b, assign = some b ∧ Copies l ys (inspect plan clear results (seed b) (output b)).1 ∧
          clear (output b).got = true) := by
  obtain ⟨ids,xs,ys,v,n,o,a,scan,last,order,pass⟩ := pc_pair merge
  obtain ⟨r,rest,w,run,carried⟩ := pass.route (site_ok _) writes
  obtain ⟨_,_,_,_,_,relro,_⟩ := DriverPcWritable.request
  refine ⟨ids,xs,ys,v,n,o,a,scan,last,order,pass,pass.asked.trans relro,r,rest,w,run,carried,?_⟩
  rintro ⟨b,assigned,ret,header⟩
  exact ⟨b,assigned,copies plan clear scans _ header ret plain collected⟩

#print axioms pair
end DriverRetryPack
