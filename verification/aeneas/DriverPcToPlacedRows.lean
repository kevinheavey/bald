import DriverPcToPlacedDelivery

/-! Relate the six physical ELF input indices to the assigned storage.
Read the complemented target through the translated decoder. Keep the
Rust result intact so absence, decode failure and offset zero differ. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence.DriverPositiveExample
namespace DriverPcToPlaced
open LoadStage DriverPcWritable DriverPcHosts DriverPcPlaced
open DriverAddressPass DriverAddressPass.Route

open DriverPcFinalBin (Returned At)
open bald_output_apply_types
open bald_output_apply_types.bald_layout_placement.PlacementTarget (output_section)

def read (b : Returned) (file sec : Nat) :=
  (b.placements[file]?).bind fun rows =>
    (rows.val[sec]?).map fun p => (output_section p.out_sec,p.offset.val)

private theorem readAt {b : Returned} {file sec offset : Nat} (i : Std.U32)
    (a : At b file sec i.val offset) (j : Std.U32)
    (sum : j.val + i.val = 2^32-1) (decode : output_section j = ok (some i)) :
    read b file sec = some (ok (some i),offset) := by
  obtain ⟨rows,p,f,g,h,k⟩ := a
  have eq : p.out_sec = j := UScalar.eq_of_val_eq (Nat.add_right_cancel (h.trans sum.symm))
  rw [read,f,Option.bind_some,g,Option.map_some,eq,decode,k]

theorem six {b : Returned} (ready : DriverPcLast.Ready b) :
    read b 0 1 = some (ok (some 0#u32),0) ∧
    read b 0 3 = some (ok (some 1#u32),0) ∧
    read b 0 4 = some (ok (some 2#u32),0) ∧
    read b 1 1 = some (ok (some 0#u32),8) ∧
    read b 1 2 = some (ok (some 1#u32),1) ∧
    read b 1 3 = some (ok (some 2#u32),0) := by
  obtain ⟨_,_,a,b',c,d,e,f,_⟩ := ready
  have x : output_section 4294967295#u32 = ok (some 0#u32) := by
    unfold output_section bald_layout_placement.PlacementTarget.MERGE
    have large : 4294967295#u32 > 2#u32 := by decide
    simp [large,lift,bald_layout_merge_types.OutputSectionId.from_u32]
    decide
  have y : output_section 4294967294#u32 = ok (some 1#u32) := by
    unfold output_section bald_layout_placement.PlacementTarget.MERGE
    have large : 4294967294#u32 > 2#u32 := by decide
    simp [large,lift,bald_layout_merge_types.OutputSectionId.from_u32]
    decide
  have z : output_section 4294967293#u32 = ok (some 2#u32) := by
    unfold output_section bald_layout_placement.PlacementTarget.MERGE
    have large : 4294967293#u32 > 2#u32 := by decide
    simp [large,lift,bald_layout_merge_types.OutputSectionId.from_u32]
    decide
  exact ⟨readAt _ a _ rfl x,readAt _ b' _ rfl y,readAt _ c _ rfl z,
    readAt _ d _ rfl x,readAt _ e _ rfl y,readAt _ f _ rfl z⟩

theorem reject {b : Returned} (ready : DriverPcLast.Ready b) :
    read b 1 1 ≠ some (ok (some 0#u32),7) ∧
    read b 1 2 ≠ some (ok (some 2#u32),1) ∧
    read b 0 1 ≠ read b 1 1 ∧ read b 0 4 ≠ none := by
  obtain ⟨a,_,c,d,e,_⟩ := six ready
  rw [a,c,d,e]
  simp only [ne_eq,Option.some.injEq,Prod.mk.injEq,ok.injEq]
  decide

variable {σ : Type} [bald_output_header_layout.Foreign σ]
  {b : Returned} {x : HeaderHandover.Layout (σ := σ)}
  {seed data : BaldStage.Addresses} {feed : DriverPcRetention.Feed}

/-- Reverse just the table association in the actual returned record.
The headers, host vector, traversal and every individual row survive
this mutation, but the source at (0,1) would now start at eight. -/
theorem rejectSwap (placed : Placed b x seed feed data) :
    ¬ DriverPcLast.Ready {b with placements := b.placements.reverse} := by
  intro wrong
  obtain ⟨_,_,_,u,v,_,_,_,_,_,tables⟩ := placed.1
  have swap : read {b with placements := b.placements.reverse} 0 1 = read b 1 1 := by
    simp only [read,tables]
    rfl
  exact (reject placed.2.1).2.2.1 ((six placed.2.1).1.trans ((six wrong).1.symm.trans swap))

/-- Original storage indices still name the same three sections. The
shorter traversal does not shorten this vector. -/
theorem storageSizes (placed : Placed b x seed feed data) :
    data.outputs.length = 3 ∧
    (data.outputs[0]?).map (·.size) = some 9#u64 ∧
    (data.outputs[1]?).map (·.size) = some 2#u64 ∧
    (data.outputs[2]?).map (·.size) = some 0#u64 ∧
    data.page = 4096 ∧ data.headers = 288 ∧ data.finish ≤ 593920 := by
  obtain ⟨run,_,_,ids,xs,ys,v,n,o,a,_,_,_,_,_,_,arr,_,_,eq,p,_,_,_,_,rfl,h,_,sited,_⟩ := placed
  have sz : ids.val.map (fun i => (ys.val[LoadBody.number i]?).map (·.size)) =
      [some 9#u64,some 2#u64,some 0#u64] := DriverPcHosts.sizes p
  rw [eq] at sz
  simp only [List.map_cons,List.map_nil,List.cons.injEq] at sz
  refine ⟨sited.same.1.trans (by rw [List.length_map,(rankedInput run arr).1]),?_,?_,?_,rfl,h,p.placed.file⟩
  · change ((ys.val.map staged)[0]?).map _ = _
    rw [List.getElem?_map,Option.map_map]
    exact sz.1
  · change ((ys.val.map staged)[1]?).map _ = _
    rw [List.getElem?_map,Option.map_map]
    exact sz.2.1
  · change ((ys.val.map staged)[2]?).map _ = _
    rw [List.getElem?_map,Option.map_map]
    exact sz.2.2.1

#print axioms six
#print axioms reject
#print axioms rejectSwap
#print axioms storageSizes
end DriverPcToPlaced
