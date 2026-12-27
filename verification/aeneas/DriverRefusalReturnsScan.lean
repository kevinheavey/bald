import Batteries.Tactic.OpenPrivate
import DriverRefusalReturnsBudget
import DriverRefusalReturnsWork
import DriverRefusalReturnsLocations

/-! Reach the first-use map and a single, untruncated GNU location
from the concrete PC32 use, for the mask actually computed by Rust. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalReturns
open bald_undefined_diagnose bald_undefined_collect DriverDiagLive DriverDiagnosticRoom
open DriverProductionRefusal DriverRefusalRows DriverRefusalWeak
open private ok_split candidate_is from CollectedUses
open private marks_run from UndefinedRefused
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
variable {σ α : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  {j : Job σ} {a : Access σ} {p : BaldStage.Program α}

def position : Site := (0#usize,1#usize,3#u64)

theorem singleSite (t : Tables j a)
    (h : Boundary j 0 2) {site : PC32 h.ref (rows a.toIteratorLaws)}
    (same : DriverRefusalJoined.SameSite p a h.ref site)
    (two : j.args.files.val.length = 2)
    (marks : Slice Bool) (b : Bool) (size : marks.val.length = j.res.globals.val.length)
    (set : marks.val[(show Std.U32 from h.id).val]? = some true) :
    ∃ first dead all l, collect .alone (scan j marks b) = ok (first,dead,all) ∧
      look first h.id = some position.1 ∧ look all h.id = some l ∧ l.sites.val = [position] ∧
      l.count.val = 1 := by
  have room' := DriverDiagnosticRoom.room (inputs := j.args) (rows := rows a.toIteratorLaws) h.strict.gnu (fun o _ => decoded a.toIteratorLaws o)
    ((budget t h same two).trans (by scalar_tac)) j.res.globals.deref j.res.file_globals.deref
  have head := site.atMask
  rw [h.file] at head
  obtain ⟨⟨first,dead,all⟩,run,files,read,joinedRun⟩ := collectReturn
    (inputs := scan j marks b) .alone t.mask h.strict.script two ⟨_,head⟩
    (readPair t h same marks b size) (fun files => room' marks b true none files)
  let u := used h.strict site (decoded _ _) (beyond a.toIteratorLaws _)
  let z := scan j marks b
  obtain ⟨out,here,ran⟩ := read.2 _ _ u.is_file
  have zero : u.file = 0 := h.file
  have num : (numbered u.file).val = u.file := by rw [zero]; rfl
  have search : names_candidate (scan j marks b).file_globals (scan j marks b).candidate (numbered u.file) = ok true := by
    have copy := ran
    unfold file_references at copy
    obtain ⟨_,found,_⟩ := ok_split copy
    rw [found,searched found (by rw [num]; exact u.names.is_globals)
      (List.mem_of_getElem? u.names.is_global) set]
  have drop : droppable z = ok none := by
    simp [droppable,z,seen,h.strict.script,core.option.Option.filter]
  have hit := uses_found (inputs := z) h.strict.gnu u.readable ran search u.inside
    (u.placed marks b none drop) u.reads u.mem
    (candidate_is (inputs := z) h.strict.gnu (by rw [num]; exact u.names) set)
  have member := in_joined (n := 0) here hit
  have pos : (numbered (0+u.file),u.sec,u.relocation.r_offset) = position := by
    change (numbered (0+u.file),site.sec,site.relocation.r_offset) = _
    rw [zero,same.2.2.1,same.2.2.2.1]
    rfl
  rw [pos] at member
  obtain ⟨live,l,atL,one,count⟩ := oneLocation (inputs := z) h.strict.gnu
    (fun o _ => decoded a.toIteratorLaws o) (budget t h same two) read joinedRun member
  exact ⟨_,_,_,_,run,live,atL,one,count⟩

theorem marked {cs : alloc.vec.Vec MaskItem} {initial it marks} {c}
    (mem : c ∈ cs.val) (init : alloc.vec.IntoIteratorSharedVec.into_iter cs = ok it)
    (ran : diagnose_undefined_loop0 it initial = ok marks) :
    marks.val[(show Std.U32 from c.1).val]? = some true := by
  have eq : it = ⟨cs.deref,0⟩ := by simpa [alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter] using init.symm
  subst it
  exact (marks_run _ 0 rfl ran).2 c (by simpa [alloc.vec.Vec.deref] using mem)

#print axioms singleSite
#print axioms marked
end LinkReference.Equivalence.DriverRefusalReturns
