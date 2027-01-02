import LayoutBinSframe
import LoopRounds
import Straight

/-! Once the SFrame inputs are merged into one table, exactly their own placements are dropped. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_sframe
open bald_input_types (InputSectionId)
open bald_layout_placement (Placement)
namespace SframeRetired
/-- The placement of section `n` of file `f`. -/
def at_ (rows : List (Slice Placement)) (f n : Nat) : Option Placement := rows[f]?.bind fun r => r.val[n]?

def names (inputs : List InputSectionId) (f n : Nat) : Prop := ∃ i ∈ inputs, i.file.val = f ∧ i.section.val = n

open Classical in
/-- Every input is dropped and keeps its offset. Every other placement of every file stays as it was. -/
theorem retire_exact
    (rows : Slice (Slice Placement)) (inputs : Slice InputSectionId)
    (inside : ∀ i ∈ inputs.val, (at_ rows.val i.file.val i.section.val).isSome) :
    ∃ rows', retire rows inputs = ok rows' ∧ ∀ f n, at_ rows'.val f n =
      (at_ rows.val f n).map fun p => if names inputs.val f n then { p with out_sec := bald_layout_placement.DROPPED } else p := by
  unfold retire retire_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  suffices walk : ∀ (rest : List InputSectionId) (i : Nat) (rows : Slice (Slice Placement)), inputs.val.drop i = rest →
      (∀ i ∈ rest, (at_ rows.val i.file.val i.section.val).isSome) →
      ∃ rows', loop (fun (iter,rows) => retire_loop.body iter rows) (⟨inputs,i⟩,rows) = ok rows' ∧ ∀ f n, at_ rows'.val f n =
        (at_ rows.val f n).map fun p => if names rest f n then { p with out_sec := bald_layout_placement.DROPPED } else p from
    walk inputs.val 0 rows rfl inside
  intro rest
  induction rest with
  | nil =>
    intro i rows from_ _
    exact ⟨rows,LoopRounds.last (by simp [retire_loop.body,LoopRounds.noItem inputs i from_]),by simp [names]⟩
  | cons input rest ih =>
    intro i rows from_ inside
    obtain ⟨next,from_,_⟩ := LoopRounds.item inputs i _ _ from_
    have here := inside input (by simp)
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp here
    have file_in : input.file.val < rows.val.length := by
      by_contra h; simp [at_,List.getElem?_eq_none (by omega : rows.val.length ≤ input.file.val)] at hp
    let s := rows.val[input.file.val]
    simp only [at_,List.getElem?_eq_getElem file_in,Option.bind_some] at hp
    change s.val[input.section.val]? = some p at hp
    obtain ⟨sec_in,hp⟩ := List.getElem?_eq_some_iff.mp hp
    have v1 : (UScalar.cast .Usize input.file : Std.Usize).val = input.file.val := U32.cast_Usize_val_eq _
    have v2 : (UScalar.cast .Usize input.section : Std.Usize).val = input.section.val := U32.cast_Usize_val_eq _
    obtain ⟨⟨r,put⟩,one,is_r,is_put⟩ := Straight.result (Slice.index_mut_usize_spec rows (UScalar.cast .Usize input.file)
      (by rw [v1]; exact file_in))
    let sec := UScalar.cast .Usize input.section
    have sec_in' : sec.val < s.val.length := by simpa [sec] using sec_in
    obtain ⟨_,two,rfl⟩ := Straight.result (Slice.index_usize_spec s sec sec_in')
    have write (x : Placement) : Slice.update s sec x = ok (s.set sec x) := by
      simp [Slice.update,List.getElem?_eq_getElem sec_in']
      apply Slice.ext
      simp
    simp only [v1] at is_r
    subst is_r is_put
    let q : Placement := { s.val[input.section.val] with out_sec := bald_layout_placement.DROPPED }
    let rows1 := Slice.set rows (UScalar.cast .Usize input.file) (Slice.set s sec q)
    have step : retire_loop.body ⟨inputs,i⟩ rows = ok (.cont (⟨inputs,i+1⟩,rows1)) := by
      dsimp [s,sec] at two write
      simp only [retire_loop.body,next,bald_input_types.InputSectionId.impl.file,bald_input_types.InputSectionId.impl.section,
        bald_input_types.FileId.index,bald_input_types.SectionId.index,bald_layout_placement.Placements,bind_ok,uncurry,one,
        bald_layout_placement.Placements.at,bald_layout_placement.Placements.set]
      simp only [two,write,bind_ok]
      simp [rows1,q,s,sec]
    have after : ∀ f n, at_ rows1.val f n =
        (at_ rows.val f n).map fun p => if input.file.val = f ∧ input.section.val = n then
          { p with out_sec := bald_layout_placement.DROPPED } else p := by
      intro f n
      have is1 : rows1.val = rows.val.set input.file.val (Slice.set s sec q) := by
        simp [rows1,v1]
      by_cases ef : input.file.val = f
      · subst ef
        rw [at_,at_,is1,List.getElem?_set_self file_in,List.getElem?_eq_getElem file_in]
        simp only [Option.bind_some,true_and]
        simp only [Slice.set_val_eq,show sec.val = input.section.val from v2]
        change (s.val.set input.section.val q)[n]? = s.val[n]?.map _
        by_cases en : input.section.val = n
        · subst en
          rw [List.getElem?_set_self sec_in,List.getElem?_eq_getElem sec_in]
          simp [q]
        · rw [List.getElem?_set_ne en]
          simp [en]
      · rw [at_,at_,is1,List.getElem?_set_ne ef]
        simp [ef]
    obtain ⟨rows',run,all⟩ := ih (i+1) rows1 from_ fun j hj => by
      rw [after,Option.isSome_map]; exact inside j (List.mem_cons_of_mem _ hj)
    refine ⟨rows',(LoopRounds.more step).trans run,fun f n => ?_⟩
    rw [all,after,Option.map_map]
    refine congrArg (Option.map · _) (funext fun p => ?_)
    have split : names (input :: rest) f n ↔ (input.file.val = f ∧ input.section.val = n) ∨ names rest f n := by simp [names]
    simp only [Function.comp_apply,split]
    by_cases a : names rest f n <;> by_cases b : input.file.val = f ∧ input.section.val = n <;> simp [a,b]

#print axioms retire_exact
end SframeRetired
