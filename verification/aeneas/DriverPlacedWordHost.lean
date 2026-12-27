import DriverPcPlacedHosts
import DriverPlacedWordImage

/-! Recover the first host by storage index, even though assignment
uses traversal order. Keep the two versions of script_name_primary
distinct. No address or offset from the reference output is used. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverPlacedWord
open LoadStage DefaultCalls DriverAddressPass DriverPcPlaced DriverPcWritable
open scoped DriverAddressPass.Route
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000


theorem preserved {p i xs ys ss after v n o a scan last} (pass : Pass p i xs ys ss after v n o a scan last)
    {k : Nat} {s} (found : xs.val[k]? = some s) :
    ∃ z, ys.val[k]? = some z ∧ z.size = s.size := by
  obtain ⟨j,atJ,same⟩ := LayoutStage.position pass.batch.row (pass.batch.whole k s found)
  obtain ⟨id,there,idx⟩ : ∃ id, i.order.val[j]? = some id ∧ LoadBody.number id = k := by
    rw [List.getElem?_map] at atJ
    exact Option.map_eq_some_iff.mp atJ
  have e := congrArg (·[j]?) (DriverPcHosts.sizes pass)
  simp only [List.getElem?_map,there,Option.map_some,idx,same,found,Option.some.injEq] at e
  exact Option.map_eq_some_iff.mp e

theorem above {p i xs ys ss after v n o a scan last} (pass : Pass p i xs ys ss after v n o a scan last)
    (seed : BaldStage.Addresses) (t : Host) (mem : t ∈ (placedAt seed o ys a a.file.val).outputs)
    (takes : LayoutStage.Takes t) : 0 < t.addr.val := by
  obtain ⟨T,_,tests⟩ := RelroTests.tests o.now
  obtain ⟨_,out,limit,_,_,eq,_,_,_,_,more⟩ :=
    DefaultStage.assigned (pass.batch.ready pass.image) T tests pass.group
      (DefaultStage.vec_val back v) pass.placed.run pass.placed.low
  have same := congrArg (over taken) eq
  rw [DefaultStage.taken_given,DefaultStage.taken_given] at same
  subst out
  let data := placedAt seed o ys a limit.val
  have page : UScalar.val (ty := .U64) o.pages.load = 4096 := congrArg UScalar.val pass.image.rules.load
  have paged : Paged data (UScalar.val (ty := .U64) o.pages.load) := by
    rw [page]
    exact ⟨Nat.dvd_refl _,Nat.dvd_refl _,by change valid 4096 = true; decide⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,base,_,near,held⟩ := more data rfl rfl rfl paged le_rfl
  rw [page] at near
  have low := pass.image.low
  have bound := (held.sections t mem takes).1
  omega

variable {σ : Type} [bald_output_header_layout.Foreign σ]

theorem assigned {xs ys ss after v n o a scan last} {x : HeaderHandover.Layout (σ := σ)} {seed : BaldStage.Addresses}
    {still protect before r} {ids : alloc.vec.Vec OrderCalls.Given.Id} {first : Step.Section}
    (pass : Pass PC.program (site ids.slice) xs ys ss after v n o a scan last)
    (delivery : Delivered x seed still protect before ids xs ys after v n o a scan last r)
    (rank : xs.val = before.val.map (ranked false))
    (here : before.val[0]? = some first)
    (flags : first.flags = 6#u64) (kind : first.sh_type = 1#u32) (size : first.size.val = 9) :
    let data := placedAt seed o ys a a.file.val
    (finish x ys after r scan last protect).image.file_data_end.val = data.finish ∧
    ∃ t, Text data t ∧ data.headers ≤ t.offset.val := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,extent,_,sited,_⟩ := delivery
  refine ⟨extent,?_⟩
  obtain ⟨z,found,same⟩ := preserved pass (k := 0) (s := ranked false first)
    (by rw [rank,List.getElem?_map,here]; rfl)
  let data := placedAt seed o ys a a.file.val
  let t := staged z
  have atT : data.outputs[0]? = some t := by
    change (ys.val.map staged)[0]? = _
    rw [List.getElem?_map,found]; rfl
  have mem := List.mem_of_getElem? atT
  obtain ⟨f,k,_⟩ := sited.same.2 0 (staged first) t (by rw [List.getElem?_map,here]; rfl) atT
  have f' : t.flags = 6#u64 := f.trans flags
  have k' : t.sh_type = 1#u32 := k.trans kind
  have nine : t.size.val = 9 := (congrArg UScalar.val same).trans size
  have takes : LayoutStage.Takes t := by unfold LayoutStage.Takes; rw [f',k']; decide
  have loads := sited.carried t mem takes (by omega)
  have low := (sited.aligned t mem takes).2
  have range (j : Nat) (start : t.offset.val ≤ j) (stop : j < t.offset.val + t.size.val) :=
    sited.files 0 j ⟨t,atT,by rw [k']; decide,by rw [f']; decide,start,stop⟩
  have end_ := (range (t.offset.val+8) (by omega) (by omega)).2.1
  exact ⟨t,⟨atT,nine,above pass seed t mem takes,low,by omega,pass.placed.file,loads,k'⟩,
    (range _ le_rfl (by omega)).1⟩

#print axioms preserved
#print axioms above
#print axioms assigned
end DriverPlacedWord
