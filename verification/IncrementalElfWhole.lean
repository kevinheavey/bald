import IncrementalElf
import LinkReferenceSystemEquivalence

/-! The agreement clause of the whole-link claim for successful static ELF histories.
We take ordinary raw arguments, with the invocation supplied separately, a complete
snapshot and identity path canonicalization. The caller must classify the words as
inputs or arguments without inserting cache-only metadata in the argument list. -/
namespace IncrementalElf
open LinkReference LinkReference.Equivalence SystemLink.Meaning

variable {F N S : Type} {m : Model F N S} {a b : Revision F N S} {inv : Invocation}

def Revision.files (b : Revision F N S) : CoreLink.Files where
  read path := (b.link.file path).map (·.bytes)

def Revision.args (b : Revision F N S) : List String :=
  b.link.command.map fun | .input path => path | .other text => text

/-- A fixed-address, static x86-64 executable on the system route.
Both the selected program and reference file come from this very revision. -/
structure Static (inv : Invocation) (b : Revision F N S) (p : Selection) (ref : ByteArray) : Prop where
  asks : AsksSystemFor inv b.files b.args p
  machine : p.options.machine = .x86
  fixed : p.options.fixed = true
  kind : p.options.kind = .exec
  interpreter : p.options.interp = none
  reference : referenceFor inv b.files b.args = some ref

/-- Two ways to discharge the residual full-link obligation at the chosen layout.
The first is stream 10, restricted to the domain it proves. The second checks the
layout's own file, without trusting a search for places. Neither asks the patch
to use the layout chosen by the reference. -/
inductive Fresh (inv : Invocation) (b : Revision F N S) (p : Selection) : Prop
  | whole {on : CoreLink.Files → List String → Prop} {full : Linker}
      (claim : SystemEquivalentIfFor inv on full) (domain : on b.files b.args)
      (linked : full b.files b.args = some b.fresh)
  | checked {w : Places} (ok : failures p w b.fresh = .ok [])

theorem agrees {p ref} (ready : Ready m b) (job : Static inv b p ref) (fresh : Fresh inv b p) :
    Shows p ref ∧ Shows p b.link.output.bytes := by
  rw [ready.exactFile]
  cases fresh with
  | whole claim domain linked =>
    exact claim.agrees _ _ _ _ _ domain job.asks job.reference linked
  | checked ok =>
    exact ⟨reference_shows job.asks job.reference, b.fresh, .inl rfl, means_of_failures ok⟩

/-- Every successful publication agrees with its own fresh reference and supplies
the invariant for another edit. The full linker in Fresh.whole may vary by revision
to accommodate layout choices. No assumption about acceptance or refusal of other
commands, completeness of the patch dispatcher, or recovery after I/O errors follows. -/
theorem History.static_agrees {rest modes} (run : History m a rest modes)
    (start : modes.head? = some .patch → Ready m a)
    (jobs : ∀ b ∈ rest, ∃ p ref, Static inv b p ref ∧ Fresh inv b p) :
    ∀ b ∈ rest, Ready m b ∧ ∃ p ref, Static inv b p ref ∧ Shows p ref ∧ Shows p b.link.output.bytes := by
  intro b mem
  obtain ⟨p,ref,job,fresh⟩ := jobs b mem
  have ready := run.ready start b mem
  exact ⟨ready,p,ref,job,agrees ready job fresh⟩

#print axioms agrees
#print axioms History.static_agrees

end IncrementalElf
