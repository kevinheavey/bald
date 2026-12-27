import DriverEagerPopulationMir

/-! Run with driver_eager_population.py. The ordinary selection call has
returned. We assume only the reached helper results and input state here,
including the explicit report obligations. The projection checks the
materializer call site, not the implementation of materialize_pre_indexed. -/
namespace DriverEagerPopulation
variable {α : Type} {c : Calls α} {population : List α}

def allLive (xs : List α) := List.replicate xs.length true

structure Ordinary (c : Calls α) (xs : List α) : Prop where
  fits : xs.length < 2^64
  missing : c.retained = false
  serial : c.gcPipeline = false
  gc : c.gcBackrefs = false
  plan : c.closure = false
  diagnostics : c.backrefs = false
  history : c.provenance = none
  mapOff : c.mapEnabled = false
  range : c.traceInputs = none
  gnu : c.lld = false
  native : c.lto = false
  newRun : c.replayed = false
  disabled : c.cacheEnabled = false
  patterns : c.globs = false
  frontiers : c.crossRef = false
  reports : ∃ why counts, c.select xs = some { live := allLive xs, whyRecords := why } ∧
    c.writeExtractionReports (allLive xs) why = some counts
  command : c.commandLineOK = true
  trace : c.traceReturns xs (allLive xs) = true

structure Fresh (c : Calls α) (xs : List α) : Prop extends Ordinary c xs where
  materialize : c.materializePreIndexed xs (allLive xs) c.pre =
    some ⟨xs, [], List.range xs.length, []⟩

theorem noWrite (file : α) {i n : Nat} (h : i < n) :
    reorder (List.replicate n 0) none file i = some file := by
  rw [reorder, List.getElem?_replicate_of_lt h]
  rfl

private theorem slots (pairs : List (α × Nat)) (n : Nat)
    (valid : ∀ x ∈ pairs, x.2 < n) :
    (pairs.mapM fun (file, i) => reorder (List.replicate n 0) none file i) =
      some (pairs.map Prod.fst) := by
  induction pairs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨file,i⟩ := x
    simp only [List.forall_mem_cons] at valid
    simp only [List.mapM_cons, noWrite file valid.1, ih valid.2]
    rfl

theorem unchanged (xs : List α) (ids : List Nat) (n : Nat)
    (lengths : xs.length = ids.length) (valid : ∀ i ∈ ids, i < n) :
    ((xs.zip ids).mapM fun (file, i) =>
      reorder (List.replicate n 0) none file i) = some xs := by
  rw [slots, List.map_fst_zip (Nat.le_of_eq lengths)]
  intro x hx
  exact valid x.2 (List.of_mem_zip hx).2

/-- Even a different materializer result is passed through in its own
order. The caller requires no monotonicity or uniqueness of its indices. -/
theorem transfer (h : Ordinary c population) (m : Materialized α)
    (mat : c.materializePreIndexed population (allLive population) c.pre = some m)
    (lengths : m.files.length = m.fileIndices.length)
    (valid : ∀ i ∈ m.fileIndices, i < population.length) :
    ∃ counts, prepareLoaded c population = some
      ⟨m.files, m.fileIndices, m.dsos, m.dsoIndices, none, [], none,
        c.undefined, none, counts, none⟩ := by
  obtain ⟨why,counts,sel,reports⟩ := h.reports
  refine ⟨counts,?_⟩
  have size : (allLive population).length = population.length := List.length_replicate
  have cut : (allLive population).take population.length = allLive population :=
    List.take_of_length_le (Nat.le_of_eq size)
  have bounded := h.fits
  have wrap := Nat.mod_eq_of_lt bounded
  have keep := unchanged _ _ _ lengths valid
  simp [*, prepareLoaded, guard, h.missing, h.serial, h.gc, h.plan, h.diagnostics, h.history, h.mapOff,
    h.range, h.command, h.trace, h.gnu, h.native,
    h.newRun, h.disabled, recordMembers, h.patterns, h.frontiers]

theorem prepared (h : Fresh c population) :
    ∃ counts, prepareLoaded c population = some
      ⟨population, List.range population.length, [], [], none, [], none,
        c.undefined, none, counts, none⟩ := by
  apply transfer h.toOrdinary _ h.materialize
  · simp
  · simp

theorem loaded (h : Fresh c population) :
    ∃ p, prepareLoaded c population = some p ∧ p.files = population ∧
      p.fileIndices = List.range population.length := by
  obtain ⟨_,eq⟩ := prepared h
  exact ⟨_,eq,rfl,rfl⟩

#print axioms recordMembers_disabled
#print axioms recordMembers_enabled
#print axioms noWrite
#print axioms unchanged
#print axioms transfer
#print axioms prepared
#print axioms loaded
end DriverEagerPopulation
