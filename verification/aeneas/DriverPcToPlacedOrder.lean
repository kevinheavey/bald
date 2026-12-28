import DriverPcPlacedHosts
import DriverPcRetentionPolicy

/-! Recover the actual traversal indices from the ranked storage and
the ordered reads. Keep the assignment intact when filtering traversal. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

private theorem index {i j : Nat} {s : Step.Section}
    (hi : Actual.ordered[i]? = some s) (hj : Actual.ordered[j]? = some s) : i = j := by
  have unique : (Actual.ordered.map (fun t => t.size.val)).Nodup := by
    change [9,2,0].Nodup
    decide
  apply unique.eq_of_getElem?_eq
  · rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp hi).1
  · rw [List.getElem?_map,List.getElem?_map,hi,hj]

theorem indices {xs : Slice Step.Section} {ids : alloc.vec.Vec OrderCalls.Given.Id}
    (rank : xs.val = Actual.ordered)
    (order : LoadBody.Ordered xs ids.slice Actual.ordered) :
    ids.val = [0#u32,1#u32,2#u32] := by
  have lookup := order.row
  change ids.val.map (fun i => xs.val[LoadBody.number i]?) = _ at lookup
  rw [rank] at lookup
  have len : ids.val.length = 3 := order.length
  apply List.ext_getElem (by rw [len]; rfl)
  intro k hk ht
  have row := congrArg (·[k]?) lookup
  rw [List.getElem?_map,List.getElem?_eq_getElem hk,Option.map_some,List.getElem?_map,
    List.getElem?_eq_getElem (show k < Actual.ordered.length from hk.trans_eq len),Option.map_some] at row
  have eq := index (Option.some.inj row) (List.getElem?_eq_getElem (show k < Actual.ordered.length from hk.trans_eq len))
  apply UScalar.eq_of_val_eq
  change LoadBody.number ids.val[k] = _
  rw [eq]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl <;> rfl

theorem rankedInput {out rows} {ids : alloc.vec.Vec OrderCalls.Given.Id} {xs : Slice Step.Section}
    (run : Run PC.program out rows) (arr : Arranged (vector out) ids xs) :
    (vector out).val.length = 3 ∧ xs.val = (vector out).val.map (ranked false) ∧
    xs.val = Actual.ordered := by
  have raw : (vector out).val = [Actual.code,Actual.datum,Actual.tail] := by
    rw [(projected run).1,concrete]; rfl
  have free : ∀ t ∈ (vector out).val, t.flags &&& 1024#u64 = 0#u64 := by
    intro t h
    rcases (members run t).mp h with rfl|rfl|rfl <;> decide
  have eq := rankedStorage (Actual.ready (List.Perm.of_eq raw)) free arr
  exact ⟨by rw [raw]; rfl,eq,by rw [eq,raw]; rfl⟩

open DriverPcRetention

/-- Use the Pass supplied by Ready, including its ys, segment vector,
options and addresses. Only the post-drop scans and renumbering change.
No premise on the deferred feed query, even for the two BSS inputs. -/
theorem filtered {out rows} {ids : alloc.vec.Vec OrderCalls.Given.Id}
    {xs ys v n o a scan last}
    (run : Run PC.program out rows) (arr : Arranged (vector out) ids xs)
    (pass : Pass PC.program (site ids.slice) xs ys Actual.ordered ids.slice v n o a scan last)
    (feed : Feed) :
    ids.val = [0#u32,1#u32,2#u32] ∧
    DriverPcRetentionFed.Fed rows ∧
    (∃ s, ys.val[2]? = some s ∧ s.size = 0#u64 ∧ OutputNames.bytes s.name = LinkReserved.ascii ".bss") ∧
    ∃ after scan' last',
      bald_layout_segment_numbers.drop_empty (closure ys (caller none none))
        (over numberedSection ys) ids feed = ok after ∧ after.val = [0#u32,1#u32] ∧
      Pass PC.program (site ids.slice) xs ys Actual.ordered after.slice v n o a scan' last' := by
  have order := indices (ids := ids) (rankedInput run arr).2.2 pass.batch.row
  have third : ids.val[2]? = some 2#u32 := by rw [order]; rfl
  obtain ⟨s,here,zero,title⟩ := DriverPcRetentionHost.bss pass 2#u32 third
  have tested := call (id := 2#u32) here title (caller none none) feed
    (decision run (plain _) _ _).2
  obtain ⟨after,dropEq,kept,sub⟩ := dropWith ys ids (sizes pass) (closure ys (caller none none))
    feed false (by
      intro i hit
      have eq := Option.some.inj (hit.symm.trans third)
      subst i
      exact tested)
  obtain ⟨s',last',p⟩ := DriverPcHosts.finish pass after.slice sub
  exact ⟨order,DriverPcRetentionFed.feeds run,⟨s,here,zero,title⟩,after,s',last',
    dropEq,by rw [kept,order]; rfl,p⟩

#print axioms indices
#print axioms rankedInput
#print axioms filtered
end DriverPcToPlaced
