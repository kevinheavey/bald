import DriverPcHandoffOps

/-! Normal-path MIR projection from bin::<false> success to the first
prescanned test in bin_finish. A failed guard means this trace does not
apply, not a Rust error. The Rust-to-MIR compiler, path decoder, standard
collections, variant equality, valid section IDs, SymbolList length and
profile bit accessors are trusted. Independent of the undispatched arms,
allocation failures, cleanup and the contents of the merge vector. -/
namespace DriverPcHandoff

abbrev beforeMerge {O R M : Type} := @Mir.run O R M

variable {O R M : Type} (c : Core O R M)

/-- The serial result is moved intact. The prefix passed to graph ordering
is empty even with GNU Hfsort enabled. -/
theorem quiet : Mir.run gnu pcNames c = some (c,0) := by rfl

theorem quietAnyPriority (n : Nat) :
    Mir.run { gnu with priority := n } pcNames c = some (c,0) := by rfl

theorem noPriorityTarget : Mir.priority gnu pcNames = true := by decide
theorem needsPriority :
    Mir.run gnu ([46,105,110,105,116,95,97,114,114,97,121] :: pcNames) c = none := by rfl

theorem otherPaths :
    Mir.run { gnu with zeroToBss := true } pcNames c = none ∧
    Mir.run { gnu with groups := 1 } pcNames c = none ∧
    Mir.run { gnu with links := 1 } pcNames c = none ∧
    Mir.run { gnu with order := 1 } pcNames c = none ∧
    Mir.run { gnu with profiles := [false,true] } pcNames c = none ∧
    Mir.run { gnu with machines := [62,40] } pcNames c = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Both predicates describe the false return of the corresponding Rust method.
Data compression enables balancing without ordering code. -/
theorem balancedPaths (i : Inputs) :
    (Mir.balanced i = true ↔ i.startup = false ∧ i.compression = 0 ∧ i.sections = 0) ∧
    (Mir.code i = true ↔ i.startup = false ∧ i.sections = 0 ∧ i.compression ≠ 1 ∧ i.compression ≠ 3) := by
  unfold Mir.balanced Mir.code
  generalize i.startup = startup, i.sections = sections, i.compression = compression
  cases startup <;> cases sections <;> rcases compression with _ | _ | _ | _ | n <;> exact of_decide_eq_true rfl

theorem balancedControls :
    Mir.run { gnu with sections := 1 } pcNames c = none ∧
    Mir.run { gnu with startup := true } pcNames c = none ∧
    Mir.run { gnu with compression := 2 } pcNames c = none ∧
    Mir.code { gnu with compression := 2 } = true ∧
    Mir.code { gnu with compression := 1 } = false ∧
    Mir.code { gnu with compression := 3 } = false := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem graphPrefix : Mir.graph gnu 0 = true ∧ Mir.graph gnu 1 = false := by decide

/-- Local control at the sorted contribution vector. The first and second
data bytes are at offsets 0 and 1. This projects the reverse operation,
not the subsequent re-layout or a final image. -/
theorem reverseData :
    let members := [(0, (0,3)), (1, (1,2))]
    let name := [46,100,97,116,97]
    Mir.reverse gnu name members.length = false ∧
    Mir.reverseGroup { gnu with order := 1 } name members = some members.reverse ∧
    members.reverse = [(1,(1,2)), (0,(0,3))] ∧ members.reverse ≠ members := by decide

#print axioms quiet
#print axioms quietAnyPriority
#print axioms noPriorityTarget
#print axioms needsPriority
#print axioms otherPaths
#print axioms balancedPaths
#print axioms balancedControls
#print axioms graphPrefix
#print axioms reverseData
end DriverPcHandoff
