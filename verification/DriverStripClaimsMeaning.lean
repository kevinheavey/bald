import DriverDiskStableOpened

/-! Check the symbol-bearing PC32 result itself at the original places.
The loader view agrees, but the section and header checks also consult
the byte array, whose length and section directory have changed. -/
namespace LinkReference.Equivalence.DriverStripClaims
open DriverPositiveExample DriverStripPair SystemLink.Meaning

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000

attribute [local cbv_opaque] rebuilt
attribute [local cbv_eval] rebuilt_size rebuilt_bytes rebuilt_extract

private noncomputable def loaded : File :=
  ⟨visible,PC.view,(SystemLink.View.read_sound DriverDiskStable.viewVisible).1,
    PC.view.spans visible,rfl⟩

private theorem read : File.open visible PC.places.startup = .ok loaded := by
  rw [PC.startup_same]
  unfold File.open
  split
  · rename_i v h
    cases Except.ok.inj (h.symm.trans DriverDiskStable.viewVisible)
    rfl
  · rename_i e h
    cases h.symm.trans DriverDiskStable.viewVisible

private noncomputable def unstripped : Case := {PC.case with file := loaded}

open LinkEvaluate
evaluated extent : Nat := visible.size
evaluated changes : Option (List Case.Change) :=
  unstripped.changes PC.present.head!.2 unstripped.program.atoms[0]!.file (unstripped.data 0)

/-- Only the two payloads are consulted by the copy loop. -/
private theorem digits : Relr.Elf.bytes unstripped.bytes = fun i =>
    if i ∈ (List.range' 4096 9 ++ List.range' 8192 2) then PC.whole >>> (8*i) % 256
    else Relr.Elf.bytes visible i := by
  have all : ((List.range' 4096 9 ++ List.range' 8192 2).all fun i =>
      Relr.Elf.bytes visible i == Relr.Elf.bytes PC.file i) = true := by decide_cbv
  funext i
  split
  · rename_i here
    exact (eq_of_beq (List.all_eq_true.mp all i here)).trans (PC.file_bytes i)
  · rfl

private theorem near (a n : Nat) :
    unstripped.near a n = Relr.Mapping.mapRange PC.view.segments extent a n := by
  unfold Case.near SystemLink.View.offset
  rw [show unstripped.bytes.size = extent from extent_is]; rfl

private theorem sections : unstripped.sections = true := by
  have listed : unstripped.present = PC.present := PC.present_is
  have first : PC.present = (0,PC.present.head!.2) :: PC.present.tail := rfl
  rw [Case.sections,listed,first,List.all_cons]
  simp only [Case.holds,near,Case.copies,digits,changes_is]
  kernel_rfl

private theorem headers : unstripped.headers = true := by
  have offset : Relr.Elf.number unstripped.bytes 32 8 = 64 := by decide_cbv
  have count : Relr.Elf.number unstripped.bytes 56 2 = 4 := by decide_cbv
  simp only [Case.headers,offset,count,near]
  kernel_rfl

/-- Compare every named check on the two opened files, including the
relocation-aware section test and the location of the program headers. -/
theorem sameChecks :
    ∃ f, File.open visible PC.places.startup = .ok f ∧
      (Case.mk (PC.program.grown []) PC.places f).conditions = PC.case.conditions := by
  refine ⟨loaded,read,?_⟩
  have grown := congrArg Case.program PC.case_is
  change PC.program.grown [] = PC.case.program at grown
  rw [grown]
  change unstripped.conditions = _
  unfold Case.conditions
  have entry : unstripped.enters = true := by decide_cbv
  have listed : unstripped.present = PC.present := PC.present_is
  have slots : unstripped.slots = true := by
    rw [Case.slots,listed]
    decide_cbv
  have unwinds : unstripped.unwinds = true := by
    rw [Case.unwinds,listed]
    kernel_rfl
  have guard : unstripped.guarded = true := by
    rw [Case.guarded,listed]
    kernel_rfl
  have edges : unstripped.startsAndStops = true := by
    have empty (k : String) : unstripped.places.edge[k]? = none :=
      Std.HashMap.getElem?_emptyWithCapacity
    simp only [Case.startsAndStops,empty]
    kernel_rfl
  simp only [sections,headers,entry,slots,unwinds,guard,edges,PC.ok_sections,PC.ok_headers,
    PC.ok_enters,PC.ok_slots,PC.ok_unwinds,PC.ok_guarded,PC.ok_startsAndStops]
  kernel_rfl

/-- The empty failure list is for the final bytes, with no extra
sections and a single placement shared across all four histories. -/
theorem checked (r : DriverStripPair.Request) :
    failures PC.program PC.places (output r) = .ok [] := by
  have full : failures PC.program PC.places visible = .ok [] := by
    obtain ⟨f,opened,same⟩ := sameChecks
    exact SystemExample.no_failures opened (by rw [same]; exact PC.all_right)
  have stripped : failures PC.program PC.places PC.own = .ok [] :=
    SystemExample.no_failures PC.opens_own (by rw [PC.case_is]; exact PC.all_right)
  cases r
  · exact full
  · exact stripped
  · exact full
  · exact stripped

#print axioms sameChecks
#print axioms checked
end LinkReference.Equivalence.DriverStripClaims
