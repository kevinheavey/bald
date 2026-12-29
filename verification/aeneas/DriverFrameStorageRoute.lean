import DriverFrameStorageCalls
import DriverProductionFrames

/-! Reborrow the mutable table as the two placement types read by the
stage and by frame collection. The only interface between them is the
identity of the stored words. -/
open Aeneas Aeneas.Std Result SystemLink LinkReference.Equivalence DriverGnuDomain
open DriverProductionFrames DriverProductionFramesCollect

namespace DriverFrameStorage

abbrev StageRow := bald_output_apply_types.bald_layout_placement.Placement

def stage (w : BitVec 32) (x : BitVec 64) : StageRow := ⟨⟨w⟩,⟨x⟩⟩

def placements (t : Table) (f i : Nat) : Option StageRow :=
  (read t (f,i)).map fun p => stage p.outSec p.offset

private theorem represent : ∀ n < 2^32, ∃ id : Std.U32, id.val = n :=
  fun n lt => ⟨UScalar.ofNatCore n lt,by simp⟩

theorem route {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : DirectFiles disk selection.link.source)
    {t u : Table} {ops : List (Index × Edit)}
    (built : Built selection.link.source t) (run : ops.foldlM edit t = some u)
    {f i p} (hit : placements u f i = some p) : Route selection.link.source f i p := by
  have cases' := routes ask files built run stage (fun q => q.out_sec.val) (fun q => q.offset.val)
    (fun _ _ => ⟨rfl,rfl⟩) (fun id : Std.U32 => id.val) (fun id : Std.U32 => id.val)
    represent represent ok ok (fun q => q.checked_merge_map) (fun q => q.out_sec.output_section)
    bald_output_apply_types.merge_exact (fun q => bald_output_apply_types.output_exact q.out_sec)
    (f := f) (i := i) hit
  rcases cases' with h | ⟨m,h⟩ | ⟨o,h⟩
  · exact .dropped h
  · exact .merged h
  · exact .output h

def words (rows : Rows) : Table :=
  rows.val.map fun xs => xs.val.map fun p => ⟨p.out_sec.bv,p.offset.bv⟩

/-- Input to the unextracted outer loop. Each file supplies its calls,
the classifier guards and the allocation inputs to those calls. -/
def Delivered (r : Resolved) (t : Table) : Prop :=
  t.length = r.files.size ∧ ∀ f ys, t[f]? = some ys →
    ∃ path g a initial order, Ready path r.files[f]!.sections.size initial order ∧
      (path = .packed → order.Nodup) ∧
      Calls path (DriverFrameChoice.choose r f g) a initial order ys

theorem built_of_calls {r t} (given : Delivered r t) : Built r t := by
  refine ⟨given.1,fun f ys file => ?_⟩
  obtain ⟨_,_,_,_,_,ready,once,calls⟩ := given.2 f ys file
  exact fileRun ready once calls

theorem binned {disk args selection} (ask : AsksSystemFor inv disk args selection)
    (files : DirectFiles disk selection.link.source)
    {t : Table} {ops : List (Index × Edit)} {s : BaldStage.Sections} {rows : Rows}
    (given : Delivered selection.link.source t) (run : ops.foldlM edit t = some (words rows))
    (stageRows : s.placements = placements (words rows))
    (few : selection.link.source.files.size ≤ 2^32)
    (short : ∀ f < selection.link.source.files.size,
      selection.link.source.files[f]!.sections.size ≤ 2^32) :
    Binned selection.link.source s rows := by
  have built := built_of_calls given
  have shape := (edits (returned_table (DriverFrameChoice.directory ask files) built) run).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro f i p hit
    rw [stageRows] at hit
    exact route ask files built run hit
  · intro f xs i p file slot
    refine ⟨⟨p.out_sec,p.offset⟩,?_,rfl,rfl⟩
    rw [stageRows]
    simp [placements,read,words,file,slot,stage]
  · have len := congrArg List.length shape
    simp only [List.length_map,words] at len
    exact le_trans (len.trans built.1).le few
  intro xs mem
  obtain ⟨f,file⟩ := List.mem_iff_getElem?.mp mem
  have atLen := congrArg (fun ls => ls[f]?) shape
  simp only [words,List.getElem?_map,file,Option.map_some,List.length_map] at atLen
  obtain ⟨ps,atPs,len⟩ := Option.map_eq_some_iff.mp atLen.symm
  obtain ⟨trace⟩ := built.2 f ps atPs
  have lt := (List.getElem?_eq_some_iff.mp atPs).choose
  rw [built.1] at lt
  rw [← len,(effect trace.run).1,trace.ready.1]
  exact short f lt

#print axioms route
#print axioms binned
end DriverFrameStorage
