import ArchiveMembers
import ArchiveSpaces
import ArchiveWalkCases
import Evaluate

/-! `members_ok` for an archive with one member, whose name is in its header. -/
open Aeneas Aeneas.Std Result bald_archive_walk LinkBytes
namespace ArchiveMembersExample
set_option maxRecDepth 100000

def content : List Std.U8 := (ArchiveWalkCases.text "!<arch>\n" ++ ArchiveWalkCases.file "a.o/" [1,2]).map fun v => ⟨BitVec.ofNat _ v⟩
theorem sized : content.length = 70 := by decide +kernel
def file : Slice Std.U8 := .from content (by rw [sized]; scalar_tac)
private theorem is : file.val = content := Slice.from_val _ _

/-- The header after the member would be at an even place. The size of a `usize` decides what `!1` is. -/
private theorem even : bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once () 71#usize = ok 70#usize := by
  unfold bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once
  simp only [lift,bind_ok]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  show ((71#usize).bv &&& ~~~(1#usize).bv).toNat = 70
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

run_def walked : walk file false true using even
run_def member_ : member file walked.members.val[0]! walked.long_names

private theorem ok_with {α : Type} {x : CoreLink.Result α} (f : α → Bool) (h : (match x with | .ok a => f a | .error _ => false) = true) : ∃ a, x = .ok a ∧ f a = true := by
  cases x with
  | ok a => exact ⟨a,rfl,h⟩
  | error _ => cases h

private theorem ok_of {α : Type} {x : CoreLink.Result α} (h : (match x with | .ok _ => true | .error _ => false) = true) : ∃ a, x = .ok a := by
  cases x with
  | ok a => exact ⟨a,rfl⟩
  | error _ => cases h

/-- The Lean linker reads the same archive. -/
theorem read : ∃ found, CoreLink.Archive.read (bytes file.val) = .ok found := by
  rw [is]
  obtain ⟨raw,r1,n1⟩ := ok_with (x := CoreLink.slice (bytes content) 8 16) (fun d => CoreLink.spell d == "a.o/            ") (by decide +kernel)
  obtain ⟨mark,r2,n2⟩ := ok_with (x := CoreLink.field (bytes content) (8+58) 2) (· == 0x0a60) (by decide +kernel)
  obtain ⟨size,r3,n3⟩ := ok_with (x := CoreLink.slice (bytes content) (8+48) 10) (fun d => CoreLink.spell d == "2         ") (by decide +kernel)
  obtain ⟨data,r4⟩ := ok_of (x := CoreLink.slice (bytes content) (8+60) 2) (by decide +kernel)
  obtain ⟨name_,r5⟩ := ok_of (x := CoreLink.Archive.shortName none "a.o/") (by decide +kernel)
  have t1 := ArchiveSpaces.trim_to "a.o/            " "a.o/" (by decide +kernel) (by decide +kernel)
  have number := ArchiveSpaces.decimal_to "2         " 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have plain : CoreLink.Archive.special "a.o/" = false := by decide +kernel
  have short : "a.o/".dropPrefix? "#1/" = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  have one : ∃ e, CoreLink.Archive.step false (bytes content) none 8 = .ok ⟨e,none,70⟩ := by
    unfold CoreLink.Archive.step
    simp only [r1,r2,r3,beq_iff_eq.mp n1,beq_iff_eq.mp n3,n2,t1,number,plain,short,r4,r5,CoreLink.require,Bind.bind,Except.bind,Pure.pure,Except.pure,Bool.false_eq_true,ite_false,ite_true]
    exact ⟨_,rfl⟩
  obtain ⟨e,one⟩ := one
  have size_ : (bytes content).size = 70 := by decide +kernel
  have known : CoreLink.Archive.recognizes (bytes content) = true := by decide +kernel
  have thin : CoreLink.Archive.isThin (bytes content) = false := by decide +kernel
  refine ⟨e.toList,?_⟩
  unfold CoreLink.Archive.read
  rw [thin,CoreLink.Archive.steps,size_,one]
  simp only [CoreLink.require,known]
  rw [CoreLink.Archive.steps,size_]
  cases e <;> rfl

/-- **Bald's member is the Lean linker's:** the header is at the same place, and the contents are the two bytes after it. -/
theorem same : ∃ e, CoreLink.Archive.read (bytes file.val) = .ok [e] ∧ e.offset = 8 ∧ e.data = some (bytes [1#u8,2#u8]) := by
  obtain ⟨found,lean⟩ := read
  have members : walked.members.val.length = 1 := by decide +kernel
  obtain ⟨m,sole⟩ := List.length_eq_one_iff.mp members
  have m_ : walked.members.val[0]! = m := by rw [sole]; rfl
  have run : member file m walked.long_names = ok (.Ok member_) := by rw [← m_]; exact member__run
  have all := ArchiveMembers.members_ok walked_run lean (by rw [is]; decide +kernel) (fun odd => absurd odd (by rw [is]; unfold CoreLink.Archive.Short8; decide +kernel)) (by
    intro x h
    rw [sole,List.mem_singleton] at h
    rw [h]; exact ⟨_,run⟩)
  rw [sole] at all
  cases all with
  | cons one rest =>
    cases rest
    rename_i e
    obtain ⟨r,run',at_,_,data,_⟩ := one
    have : r = member_ := by simpa using run'.symm.trans run
    subst this
    refine ⟨e,lean,at_.trans (by rw [← m_]; decide +kernel),data.trans (congrArg (fun l => some (bytes l)) ?_)⟩
    rw [is]
    decide +kernel

#print axioms read
#print axioms same
end ArchiveMembersExample
