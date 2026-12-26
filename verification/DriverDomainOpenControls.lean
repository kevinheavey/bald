import DriverDomainByteControls
import DriverDomainOpen
import DriverGnuDomainExamples
import DriverPositiveExampleCommand

namespace LinkReference.Equivalence.DriverDomainOpen.Controls
open CoreLink DriverGnuDomain DriverPositiveExample.PC
open DriverRouteEvidence.Witness (j1 o1 src)
open SystemExample (b)
open LinkShared (second)
open SystemLink.Stages.Chosen (numbered)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def reader : System.Reader := ⟨j1.finish,o1⟩

theorem full : Full reader := by constructor <;> kernel_rfl

private theorem edits : edit files reader "a.o" = .ok a ∧ edit files reader "b.o" = .ok b :=
  ⟨edit_a,edit_b⟩

/-- Use the actual source arguments of the parsed two-file job. -/
theorem pairOpened : (System.gathered j1 src o1 : Snapshot _).run files = .ok inputs := by
  let xs : List Entry := [("a.o",flag 0),("b.o",flag 1)]
  have direct : ∀ p ∈ xs.map Prod.fst, Direct files p :=
    directOfDomain (strip := true) pc
  rw [gathered (xs := xs) j1 src o1 (by kernel_rfl) (by kernel_rfl) named direct]
  change (List.mapM (edit files reader) ["a.o","b.o"]).map _ = _
  simp only [List.mapM_cons,edits.1,edits.2]
  rfl

noncomputable def repeated : List Entry := [("a.o",flag 0),("b.o",flag 1),("a.o",flag 1)]

theorem member : Domain files (argv true (repeated.map Prod.fst)) := by
  refine ⟨true,repeated.map Prod.fst,rfl,by simp [repeated],by simp [repeated],?_⟩
  have d := directOfDomain (strip := true) (paths := ["a.o","b.o"]) pc
  simpa [repeated,and_comm,and_left_comm,and_assoc] using d

theorem opened : (System.openInputs reader (arguments repeated) : Snapshot _).run files =
    .ok [.object a,.object b,.object a] := by
  rw [openInputs reader (directOfDomain member)]
  change (List.mapM (edit files reader) ["a.o","b.o","a.o"]).map _ = _
  simp only [List.mapM_cons,edits.1,edits.2]
  rfl

/-- Keeping the bytes but substituting the first occurrence's ordinal fails. -/
theorem last :
    ∃ fs : List SystemLink.ObjectFile,
      [SystemLink.Input.object a,.object b,.object a] = fs.map SystemLink.Input.object ∧
      files.read "a.o" = some a.bytes ∧
      (numbered (fs.map (·.path)))[2]? = some ("a.o",1) ∧
      (numbered (fs.map (·.path)))[2]? ≠ some ("a.o",0) := by
  obtain ⟨fs,eq,_,_,atIndex⟩ := positions full (directOfDomain member) opened
  obtain ⟨f,hf,_,read,_,id⟩ := atIndex 2 (by simp [repeated])
  have same : a = f := by exact SystemLink.Input.object.inj (Option.some.inj hf)
  subst f
  have ordinal : (numbered (fs.map (·.path)))[2]? = some ("a.o",1) := id
  exact ⟨fs,eq,read,ordinal,by rw [ordinal]; simp⟩

theorem reordered : (System.openInputs reader (arguments repeated) : Snapshot _).run files ≠
    .ok [.object a,.object a,.object b] := by
  rw [opened]
  intro eq
  have wrong : b = a := SystemLink.Input.object.inj (List.cons.inj
    (List.cons.inj (Except.ok.inj eq)).2).1
  have path := congrArg SystemLink.ObjectFile.path wrong
  exact (by decide : "b.o" ≠ "a.o") path

-- Only change sh_addralign of .text (section 1). Three is small but not a power of two.
def malformed := first.set! (248 + 64 + 48) 3

def damaged : Files where
  read p := if p = "a.o" then some malformed else if p = "b.o" then some second else none

-- Reuse the checked PC32 bytes outside the single changed alignment byte.
section
attribute [local cbv_opaque] ByteArray.set!
attribute [local cbv_eval] ByteArray.size_set! DriverDomainByteControls.setByte

theorem stillRegular : regular malformed = true := by
  rw [malformed,← one_is]
  decide_cbv

end

theorem refused :
    (System.openInputs reader (arguments [("b.o",{}),("a.o",{}),("b.o",{})]) : Snapshot _).run
      damaged = .error "a.o: invalid alignment of .text" := by
  have direct : ∀ p ∈ ["b.o","a.o","b.o"], Direct damaged p := by
    have d : ∀ p ∈ ["a.o","b.o"], Direct damaged p :=
      directOfDomain (strip := true) (pair stillRegular)
    simpa [and_comm,and_left_comm,and_assoc] using d
  have good : edit damaged reader "b.o" = .ok b := edit_b
  have bad : edit damaged reader "a.o" = .error "a.o: invalid alignment of .text" := by kernel_rfl
  rw [openInputs (xs := [("b.o",{}),("a.o",{}),("b.o",{})]) reader direct]
  change (List.mapM (edit damaged reader) ["b.o","a.o","b.o"]).map _ = _
  simp only [List.mapM_cons,good,bad]
  rfl

#print axioms pairOpened
#print axioms opened
#print axioms last
#print axioms reordered
#print axioms refused
end LinkReference.Equivalence.DriverDomainOpen.Controls
