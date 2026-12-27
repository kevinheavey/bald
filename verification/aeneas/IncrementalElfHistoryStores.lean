import IncrementalElfHistoryWhole

/-! Stream 11 histories with a stream 92 image for each successful publication.
Index each image by its exact source revision. Even repeated revisions can
have different encodings, so we keep the images in publication order. -/
namespace IncrementalElf.Persisted.Stores
open LinkReference LinkReference.Equivalence SystemLink.Meaning

variable {F N S : Type} {f : Format} {project : View → Option (Retained F N)}
  {m : Model F N S} {a : Revision F N S} {inv : Invocation}

structure Entry (f : Format) (project : View → Option (Retained F N)) (S : Type) where
  source : Revision F N S
  store : Store f project source

def Entry.stored (e : Entry f project S) := e.store.revision

variable {entries : List (Entry f project S)} {modes : List Mode} {wire : ByteArray}

/-- Transport the actual steps, preserving their modes. Only a patch consults
the previous image. After either kind of step the next patch must reopen
the bytes just published, even if an earlier cache was also valid. -/
theorem history (run : History m a (entries.map Entry.source) modes)
    (start : modes.head? = some .patch → Saved m a ∧ ∃ s : Store f project a, wire = pack s.data) :
    History (m.reopen (reopen f project)) (a.persist wire) (entries.map Entry.stored) modes := by
  induction entries generalizing a modes wire with
  | nil =>
    cases run
    exact .nil _
  | cons e rest ih =>
    cases run with
    | cons spec saved step tail =>
      refine .cons ⟨spec.written,spec.names⟩ (saved.persist e.store.publication) ?_
        (ih tail (fun _ => ⟨saved,e.store,rfl⟩))
      cases step with
      | fallback linked placed sound => exact .fallback linked placed sound
      | patch opened trust allowed coverage plan =>
        obtain ⟨old,s,rfl⟩ := start rfl
        exact (Step.patch opened trust allowed coverage plan).persist old s.publication _

/-- The static and fresh obligations are on the source revisions alone.
No job is needed for the initial file, and an initial fallback can start
from arbitrary bytes. -/
theorem static_agrees (run : History m a (entries.map Entry.source) modes)
    (start : modes.head? = some .patch → Ready m a ∧ ∃ s : Store f project a, wire = pack s.data)
    (jobs : ∀ b ∈ entries.map Entry.source, ∃ p ref, Static inv b p ref ∧ Fresh inv b p) :
    ∀ b ∈ entries.map Entry.stored, Ready (m.reopen (reopen f project)) b ∧
      ∃ p ref, Static inv b p ref ∧ Shows p ref ∧ Shows p b.link.output.bytes := by
  have persisted := history run (wire := wire) fun h => ⟨(start h).1.toSaved,(start h).2⟩
  apply persisted.static_agrees
  · intro h
    obtain ⟨old,s,rfl⟩ := start h
    exact old.persist s.publication
  intro b mem
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  obtain ⟨p,ref,st,fr⟩ := jobs e.source (List.mem_map.mpr ⟨e,he,rfl⟩)
  refine ⟨p,ref,⟨st.asks,st.machine,st.fixed,st.kind,st.interpreter,st.reference⟩,?_⟩
  cases fr with
  | whole claim domain linked => exact .whole claim domain linked
  | checked ok => exact .checked ok

#print axioms history
#print axioms static_agrees
end IncrementalElf.Persisted.Stores
