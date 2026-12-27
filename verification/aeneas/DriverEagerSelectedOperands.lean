import DriverEagerSelected

/-! Connect the typed roots at select_live_inputs to the opaque operands
of the onepass MIR. No encoding or decidable equality on objects is needed.
Only the non-object operands are tokenized. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_types
open DriverOnepassRoute (Inputs Options LoadedFile)
namespace LinkReference.Equivalence.DriverEagerSelected

variable {σ : Type} [Foreign σ]

structure Labels (σ : Type) [Foreign σ] where
  symbol : bald_script_name.Name → Obj
  definition : alloc.vec.Vec Std.U8 → Obj
  plan : expressions.Plan → Obj
  lto : LtoObjects → Obj

def rootsView (k : Labels σ) (r : Roots) : DriverOnepassRoute.Roots Obj :=
  ⟨r.excluded_libraries.val, r.expressions.map k.plan, r.undefined.val.map k.symbol,
    r.definitions.val.map (fun (n, i, b) => (k.definition n, i.val, b)),
    r.forced.val.map k.symbol, r.wrap.val, k.lto r.lto, r.ld_lld, r.record_load_order,
    r.keep_commons, r.skip_backward, r.skip_backward_from_dsos⟩

/-- GNU without patterns or a reporting request. The incoming undefined
names become forced. Extraction-only names enter only the longer slice. -/
def options (k : Labels σ) (r : Roots) (extra : List bald_script_name.Name) : Options Obj :=
  let v := rootsView k r
  { excludedLibraries := v.excludedLibraries, expressions := v.expressions,
    undefined := v.forced, definitions := v.definitions, extractOnly := extra.map k.symbol,
    wrap := v.wrap, lto := v.lto, ldLld := v.ldLld, recordLoadOrder := v.recordLoadOrder,
    keepCommons := v.keepCommons, skipBackward := v.skipBackward,
    skipBackwardFromDsos := v.skipBackwardFromDsos }

def args (k : Labels σ) (r : Roots) (par storage : Obj) (xs : List Obj) : Inputs Obj :=
  ⟨par, storage, xs.map LoadedFile.eager, rootsView k r, none, none, none, none, none⟩

/-- Equality of both input projections at every coordinate, including
out-of-bounds reads. No uniqueness assumption on object identities. -/
theorem coordinates (k : Labels σ) (r : Roots) (par storage : Obj) (xs : List Obj)
    (bound : xs.length ≤ Std.U32.max) :
    (args k r par storage xs).files.length = xs.length ∧
    (slice xs bound).val.length = xs.length ∧
    ∀ i : Nat, (args k r par storage xs).files[i]? = xs[i]?.map LoadedFile.eager ∧
      (slice xs bound).val[i]? = xs[i]?.map bald_input_types.LoadedFile.Eager := by
  simp [args, slice, List.getElem?_map]

/-- Read the actual selected fields. For script options the caller needs
only presence here. Preserve lengths and the provided indices as well.
why_records is the freshly allocated empty vector with no slot passed. -/
def project (s : Selection) : DriverEagerPopulation.Selection :=
  { live := s.live.val
    order := s.order.val.map (·.val)
    loadOrder := s.load_order.map fun v => v.val.map (·.val)
    loadAt := s.load_at.val.map fun (i,j) => (i.val,j.val)
    scriptUndefined := s.script_undefined.map fun v => List.range v.val.length
    scriptProvided := s.script_provided.map fun v => v.val.map (·.2.val)
    whyRecords := [] }

theorem engine_exact [Calls σ] (k : Labels σ) (r : Roots) (par storage : Obj)
    (xs : List Obj) (gnu : r.ld_lld = false) (plain : r.expressions = none)
    (bound : xs.length ≤ Std.U32.max) :
    ∃ s, engine r (args k r par storage xs) = .ok s ∧
      paths r s.live ∧ s.script_definitions.val = [] ∧
      project s = { live := List.replicate xs.length true } ∧
      s.live.val.length = xs.length ∧
      ∀ i : Nat, s.live.val[i]? = xs[i]?.map (fun _ => true) := by
  obtain ⟨live, _, bits, cert, run⟩ := reached_exact xs r plain bound
  have fits : (xs.map bald_input_types.LoadedFile.Eager).length ≤ Std.U32.max := by
    simpa using bound
  refine ⟨⟨none, none, .new _, live, .new _, none, .new _⟩, ?_, cert, rfl, ?_, ?_, ?_⟩
  · simp only [engine, args, rootsView, plain, gnu, Option.map_none, Option.isSome_none,
      Bool.false_or, Bool.false_eq_true, ite_false, decoded, _root_.dite_true, fits]
    exact run
  · simp [project, bits]
  · simp [bits]
  · intro i
    simp only [bits, ← List.map_const', List.getElem?_map]

#print axioms coordinates
#print axioms engine_exact
end LinkReference.Equivalence.DriverEagerSelected
