import DynMirOutput
import LinkReferenceDynamicSelection
import IndexedList

/-! The translated Rust loop consumes an indexed use bit and a SONAME
identity for each occurrence. Derive the use bit at the actual input
position, before eliminating duplicate identities. -/
namespace LinkReference.Dynamic.Publication.Retention
open Relr.Dynamic
open Selection (Library Cause)

def row (pre : List Library) (i : Nat) (d : Library) : Select.Library :=
  ⟨i,d.soname,decide (Cause pre d),[],[],false,false⟩

def annotate (pre : List Library) (i : Nat) : List Library → List Select.Library
  | [] => []
  | d::ds => row pre i d :: annotate (Selection.keep pre d) (i+1) ds

def marked (ds : List Library) := annotate [] 0 ds

theorem numbers (ds pre : List Library) (i : Nat) :
    (annotate pre i ds).map Select.Library.id = List.range' i ds.length := by
  induction ds generalizing pre i with
  | nil => rfl
  | cons d ds ih =>
    simp only [annotate,List.map_cons,List.length_cons]
    rw [ih]
    simp [row,List.range'_succ]

theorem numbered (ds : List Library) : MirExec.Indexed (marked ds) := by
  have eq := numbers ds [] 0
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_range'] at len
  rw [MirExec.Indexed,marked,len,eq,List.range_eq_range']

theorem step {pre : List Library} {kept : List Select.Library}
    (h : kept.map Select.Library.soname = pre.map Library.soname) (d : Library) (i : Nat) :
    (Select.keep kept (row pre i d)).map Select.Library.soname =
      (Selection.keep pre d).map Library.soname := by
  have seen : kept.any (fun x => x.soname == d.soname) ↔ d.soname ∈ pre.map Library.soname := by
    rw [← h]
    simp
  by_cases needed : Cause pre d
  · by_cases mem : d.soname ∈ pre.map Library.soname
    · simp [Selection.keep,Select.keep,Select.Mir.retain,row,needed,mem,seen.mpr mem,h]
    · have no := Bool.eq_false_iff.mpr (mt seen.mp mem)
      simp [Selection.keep,Select.keep,Select.Mir.retain,row,needed,mem,no,h]
  · simp [Selection.keep,Select.keep,Select.Mir.retain,row,needed,h]

theorem fold (ds : List Library) {pre : List Library} {kept : List Select.Library}
    (h : kept.map Select.Library.soname = pre.map Library.soname) (i : Nat) :
    ((annotate pre i ds).foldl Select.keep kept).map Select.Library.soname =
      (ds.foldl Selection.keep pre).map Library.soname := by
  induction ds generalizing pre kept i with
  | nil => exact h
  | cons d ds ih => exact ih (step h d i) (i+1)

theorem prediction (ds : List Library) :
    (Select.retained (marked ds)).map Select.Library.soname =
      (Selection.selected ds).map Library.soname :=
  fold ds (pre := []) (kept := []) rfl 0

theorem executed (ds : List Library) (fits : ds.length ≤ 2^32)
    {text : String} (valid : MirExec.validate text) :
    let seq := marked ds
    ∃ ids, MirExec.execute text ds.length (MirExec.usage seq) (MirExec.keys seq) = some ids ∧
      MirExec.namesAt seq ids = some ((Selection.selected ds).map Library.soname) := by
  intro seq
  have index : MirExec.Indexed seq := numbered ds
  have size : seq.length = ds.length := by
    simpa [seq,marked] using congrArg List.length (numbers ds [] 0)
  have trace := MirExec.retained_direct index (size ▸ fits) valid
  rw [size] at trace
  have sub : (Select.retained seq).Sublist seq := by
    simpa [Select.retained] using MirExec.subsequence seq []
  exact ⟨_,trace,(MirExec.mapped index _ sub).trans (congrArg some (prediction ds))⟩

end LinkReference.Dynamic.Publication.Retention
