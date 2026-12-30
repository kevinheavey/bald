import LaidOut
import OffsetAssign
import LayoutContents

/-! What a sort leaves of an output section, in the words of the claim about the layout. `lay_out` and `lay_out_reordered` pack the inputs in their new order (`LaidOut`).
So the pieces stand one after the other (`Stands`), as `BinRooms.stepped` asks of every section. -/
open Aeneas Aeneas.Std Result
namespace LaidRows
open bald_layout_bin_order
open bald_par (each)
open StoredOffsets (Id)
open StoredRows (Table offset)
open LayoutContents (Row Stands)
open RunPacking (Fits pack)
variable {σ : Type} [Foreign σ]

/-- Both crates have the same `offsets::assign`. -/
theorem assign_same : bald_layout_bin_order.bald_arithmetic.offsets.assign = bald_layout_bin_serial.bald_arithmetic.offsets.assign := rfl

theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, run => by simp only [each,ok.injEq] at run; subst run; exact .nil
  | x :: xs, ys, run => by
    simp only [each] at run
    obtain ⟨y,one,run⟩ := LaidOut.first run
    obtain ⟨zs,more,run⟩ := LaidOut.first run
    cases (by simpa using run : _ = ys)
    exact .cons one (each_at more)

/-- **A section that a step sorts keeps its inputs packed**, in their new order `mine`, behind the `d` bytes that the linker puts first. `num` is the number of an input in
Bald's table, and `reads` says that the step reads the size and the alignment that the binners read. -/
theorem stands {read : Id → Result (Std.U64 × Std.U64)} {rows new : Table} {old out : bald_layout_merge_types.OutputSection} {mine : List Row} {num : Row → Id} {d : Nat}
    (placed : LaidOut.Placed read rows new old out (mine.map num)) (reads : ∀ m ∈ mine, read (num m) = ok (m.1.1.room,m.1.1.align))
    (final : ∀ m ∈ mine, ∀ o, offset new (num m) = some o → m.2.offset = d + o.val) : Stands d out.size.val mine := by
  obtain ⟨geometry,offsets,size,all,run,rfl,put,-⟩ := placed.packs
  rw [assign_same] at run
  have rows_ : geometry.val = mine.map fun m => (m.1.1.room,m.1.1.align) := by
    have pure := ParLaws.each_pure (read ∘ num) (fun m : Row => (m.1.1.room,m.1.1.align)) mine reads
    rw [LaidOut.each_mapped] at pure
    simpa using all.symm.trans pure
  have items : geometry.val.map OffsetAssign.item = mine.map (·.1.1.item) := by rw [rows_,List.map_map]; rfl
  obtain ⟨r,n,run',done_⟩ := OffsetAssign.assign_exact geometry
  have eq := run.symm.trans run'
  simp only [ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  by_cases good : (∀ x ∈ geometry.val, AlignUp.Power x.2) ∧ Fits 0 (geometry.val.map OffsetAssign.item)
  · obtain ⟨z,is,packs,-⟩ := done_.fits good.1 good.2
    obtain rfl := core.result.Result.Ok.inj is
    rw [items] at packs
    refine ⟨_,packs,?_⟩
    have long : offsets.val.length = mine.length := by
      have := congrArg (·.1.length) packs
      simpa [RunPacking.pack_length] using this
    refine List.ext_getElem? fun n => ?_
    rw [List.map_map,List.getElem?_map,List.getElem?_map]
    cases m : mine[n]? with
    | none => rw [List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp m; omega)]; rfl
    | some m' =>
      have low := (List.getElem?_eq_some_iff.mp m).1
      have at_ := List.getElem?_eq_getElem (l := offsets.val) (i := n) (by omega)
      rw [at_]
      exact congrArg some (final m' (List.mem_of_getElem? m) _ (put (by simpa using long) n _ _ (by simp [m]) at_))
  · obtain ⟨s,is⟩ := done_.fails good
    cases is

#print axioms stands
end LaidRows
