import DriverPcPlaced
import DriverPcHosts

/-! Join the real serial hosts, including script_name_primary, to the
ordinary pass. Only the traversal order may lose empty BSS. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample
open DriverRouteEvidence.Witness (args stateOf j1)
namespace DriverPcPlaced
open LoadStage DriverPcWritable DriverPcHosts
open scoped DriverAddressPass.Route
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

theorem actualNames : ∀ t ∈ Actual.ordered, DriverPcRelro.Ordinary t := by
  intro t m
  simp only [Actual.ordered,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl <;> exact ⟨rfl,by decide,by decide⟩

variable {σ : Type} [bald_output_header_layout.Foreign σ]

/-- The serial closure supplies the entire storage vector. The caller's
retention callback may answer either way for the last ID. In particular
the unkept call below does not require any callback hypothesis. -/
theorem serialPlaced (x : HeaderHandover.Layout (σ := σ)) (seed : BaldStage.Addresses)
    (still protect : Bool) :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    ∃ out rows ids xs ys v n o a,
      Run PC.program out rows ∧ Tables out rows ∧ DataRows rows ∧
      (vector out).val = (hosts PC.program).map primary ∧
      Arranged (vector out) ids xs ∧ xs.val = (vector out).val.map (ranked false) ∧
      ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) = [some 9#u64,some 2#u64,some 0#u64] ∧
      (∀ {F : Type} (inst : core.ops.function.Fn F LoadBody.Id Bool) (kept : F) (b : Bool),
        (∀ id, ids.val[2]? = some id → inst.call kept id = ok b) →
        ∃ after s last r, bald_layout_segment_numbers.drop_empty inst (over numberedSection ys) ids kept = ok after ∧
          after.val = (if b then ids.val else ids.val.take 2) ∧
          Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a s last ∧
          Delivered x seed still protect (vector out) ids xs ys after.slice v n o a s last r) ∧
      ∃ after s last r, bald_layout_segment_numbers.drop_empty unkept (over numberedSection ys) ids () = ok after ∧
        after.val = ids.val.take 2 ∧ after.val.length = 2 ∧
        Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a s last ∧
        Delivered x seed still protect (vector out) ids xs ys after.slice v n o a s last r := by
  obtain ⟨cmd,job,program,_,_,_,out,rows,run,tables,bytes,_,actual,ids,xs,ys,v,n,o,a,
    sorted,sizes,retain,drop,_⟩ := pc_hosts seed
  have perm : (vector out).val.Perm [Actual.code,Actual.datum,Actual.tail] := by
    rw [actual,concrete]; exact List.Perm.refl _
  have plain : ∀ t ∈ (vector out).val, t.flags &&& 1024#u64 = 0#u64 := by
    intro t m
    rcases (members run t).mp m with rfl|rfl|rfl <;> decide
  have eq := rankedStorage (ids := ids) (xs := xs) (Actual.ready perm) plain sorted
  have len : (vector out).val.length = 3 := perm.length_eq
  refine ⟨cmd,job,program,out,rows,ids,xs,ys,v,n,o,a,run,tables,bytes,actual,sorted,eq,sizes,?_,?_⟩
  · intro F inst kept b h
    obtain ⟨after,s,last,e,k,p⟩ := retain inst kept b h
    obtain ⟨r,d⟩ := deliver x seed still protect len actualNames eq p
    exact ⟨after,s,last,r,e,k,p,d⟩
  · obtain ⟨after,s,last,e,k,two,p⟩ := drop
    obtain ⟨r,d⟩ := deliver x seed still protect len actualNames eq p
    exact ⟨after,s,last,r,e,k,two,p,d⟩

#print axioms actualNames
#print axioms serialPlaced
end DriverPcPlaced
