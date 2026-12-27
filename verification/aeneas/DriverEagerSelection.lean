import ResolveExtractTypes

/-! Extraction of the input mask and the complete eager selection record.
Only the constructor of an eager file matters, so all object payloads are allowed. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_types core.iter.traits.iterator
namespace LinkReference.Equivalence.DriverEagerSelection

variable {σ : Type} [Foreign σ]

def Direct (files : Slice bald_input_types.LoadedFile) : Prop :=
  ∀ file ∈ files.val, ∃ x, file = .Eager x

theorem direct_pair (a b : bald_input_types.ObjectFile) :
    Direct (.from [.Eager a, .Eager b] (by scalar_tac)) := by
  intro file mem
  change file ∈ [bald_input_types.LoadedFile.Eager a, .Eager b] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h
  · exact ⟨a, h⟩
  · exact ⟨b, h⟩

theorem dso_excluded (files : Slice bald_input_types.LoadedFile)
    (h : Direct files) (dso : bald_dynamic.SharedObject) : .Dso dso ∉ files.val := by
  intro mem
  obtain ⟨x, eq⟩ := h _ mem
  cases eq

abbrev loaded [Calls σ] :=
  bald_input_types.LoadedFile.Insts.Bald_resolve_extract_typesExtractionInput

/-- The member in a mixed sequence stays in place with its bit cleared. -/
theorem mask_exact [Calls σ] (files : Slice bald_input_types.LoadedFile) :
    ∃ live, eager_inputs loaded files = ok live ∧
      live.val = files.val.map (fun file => match file with
        | .Lazy _ => false
        | _ => true) := by
  have reads := Iterator.Yields.ofSlice files 0
  rw [List.drop_zero] at reads
  have mapped := Iterator.Yields.map
    (eager_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1TBool loaded)
    () (fun file => match file with | .Lazy _ => false | _ => true) reads (by
      intro file _
      cases file <;> simp [
        eager_inputs.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1TBool.call_mut,
        eager_inputs.closure.Insts.CoreOpsFunctionFnTupleExtractionViewBool.call,
        bald_input_types.LoadedFile.Insts.Bald_resolve_extract_typesExtractionInput.extraction_view,
        ExtractionView.member, bald_input_facts.member.MemberSymbols.lazy,
        bald_input_facts.member.MemberSymbols.impl.metadata])
  simp only [eager_inputs, core.slice.Slice.iter, Iterator.map.default, bind_ok]
  exact mapped.collect (by simp)

theorem eager_exact [Calls σ] (files : Slice bald_input_types.LoadedFile) (h : Direct files) :
    ∃ live, eager_inputs loaded files = ok live ∧
      live.val = List.replicate files.val.length true := by
  obtain ⟨live, run, bits⟩ := mask_exact files
  refine ⟨live, run, ?_⟩
  rw [bits, ← List.map_const']
  apply List.map_congr_left
  intro file mem
  obtain ⟨x,rfl⟩ := h file mem
  rfl

theorem selection_exact (live : alloc.vec.Vec Bool) :
    Selection.eager (σ := σ) live = ok ⟨none, none, .new _, live, .new _, none, .new _⟩ := by
  rfl

#print axioms direct_pair
#print axioms dso_excluded
#print axioms mask_exact
#print axioms eager_exact
#print axioms selection_exact

end LinkReference.Equivalence.DriverEagerSelection
