import DriverPcPlaced

/-! Witnesses at the merge and writer boundaries. -/
open Aeneas Aeneas.Std Result
namespace DriverPcPlaced.Controls
open DriverPcWritable LoadStage DriverAddressPass DriverAddressPass.Route
open LinkReference.Equivalence.DriverPositiveExample
open LayoutFinished
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

local instance : bald_output_header_layout.Foreign Unit := by
  constructor <;> intros <;> exact Unit

/-- Supply the fields not used by the writer projection. -/
noncomputable def blank : HeaderHandover.Layout (σ := Unit) := by
  repeat' first
    | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8
    | exact 0#usize | exact none | exact []
    | exact alloc.vec.Vec.new _
    | constructor!

def reversed : Slice Step.Section := .from [datum,code,tail] (by scalar_tac)

theorem valid : reversed.val.Perm (hosts PC.program) := by
  rw [reversed,Slice.from_val,concrete]
  exact List.Perm.swap _ _ _

theorem example_pass :
    ∃ ids xs ys after v n o a s last r,
      Arranged reversed ids xs ∧ xs.val = [ranked false datum,ranked false code,ranked false tail] ∧
      Pass PC.program (site ids.slice) xs ys ordered after v n o a s last ∧
      Delivered blank (DefaultStage.alone [] 4096 0) false true reversed ids xs ys after v n o a s last r := by
  obtain ⟨_,_,_,ids,xs,ys,after,v,n,o,a,s,last,r,run,eq,_,p,d⟩ :=
    placed blank (DefaultStage.alone [] 4096 0) false true valid (fun _ => true)
  rw [reversed,Slice.from_val] at eq
  exact ⟨ids,xs,ys,after,v,n,o,a,s,last,r,run,eq,p,d⟩

theorem lost_write :
    ¬ [DriverPcWritable.code,{datum with flags := 2#u64},tail].Perm (hosts PC.program) := by
  intro perm
  rw [concrete] at perm
  have m : {datum with flags := 2#u64} ∈ [DriverPcWritable.code,datum,tail] := perm.subset (by simp)
  have f := List.mem_map_of_mem (f := fun s => s.flags.val) m
  change 2 ∈ [6,3,3] at f
  exact absurd f (by decide)

theorem swapped_hosts {ids xs} (run : Arranged reversed ids xs) :
    xs.val ≠ [ranked false code,ranked false datum,ranked false tail] := by
  rw [storage valid run,reversed,Slice.from_val]
  intro eq
  have f := congrArg (List.map fun (t : Step.Section) => t.flags.val) eq
  change [3,6,3] = [6,3,3] at f
  contradiction

/-- The same permission order survives the renumbering, finish and
handover, even when the section vector stores data before code. -/
theorem identity {ids xs ys ss after v n o a s last}
    (p : Pass PC.program (site ids) xs ys ss after v n o a s last)
    {σ : Type} [bald_output_header_layout.Foreign σ] (x : HeaderHandover.Layout (σ := σ))
    (r : bald_layout_assign_addresses.AssignedAddresses (σ := Unit)) (protect : Bool) :
    let flags := (finish x ys after r s last protect).image.segments.val.map (·.flags.val)
    flags = [4,5,6] ∧ flags ≠ [5,4,6] ∧ flags ≠ [4,5,4] := by
  have shape := congrArg (List.map (fun t => t.2.2)) p.shape
  have loads := congrArg (List.map (fun (g : Out.Segment) => g.flags.val)) (p.calls.loads p.input)
  simp only [List.map_map,List.map_cons,List.map_nil] at shape loads
  have eq : last.val.map (·.flags.val) = [4,5,6] := loads.trans shape
  change (over exportSegment last).val.map (·.flags.val) = _ ∧
    (over exportSegment last).val.map (·.flags.val) ≠ _ ∧ (over exportSegment last).val.map (·.flags.val) ≠ _
  simp only [over,Slice.from_val,List.map_map]
  exact ⟨eq,eq ▸ (by decide : [4,5,6] ≠ [5,4,6]),eq ▸ (by decide : [4,5,6] ≠ [4,5,4])⟩

#print axioms example_pass
#print axioms lost_write
#print axioms swapped_hosts
#print axioms identity
end DriverPcPlaced.Controls
