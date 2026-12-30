import WasmLoaderAlign
import WasmPrefixSteps

/-! What a loader learns from the start of a module, in the words of the claim. The module comes with the sections that `emit_laid` finds. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix WasmPrefix WasmPrefixImports WasmPrefixSteps
open WasmLink.Meaning (isMovable isMemory isGlobal memoryAlign memorySize dylink? importsOf)
open bald_wasm_object.numbering (FinalInputs)
namespace WasmPrefixTold
variable {σ : Type} [Foreign σ] [Calls σ]

theorem told {m : WasmLink.Module} {d : WasmLink.Dylink} {rest} (first : m.customs.toList = ⟨"dylink.0",WasmLink.Tables.dylink.put d⟩ :: rest)
    (fits : WasmLink.Tables.dylink.ok d = true) : dylink? m = some d := by
  have read := WasmLink.Tables.dylink.exact d fits
  simp [dylink?,CoreLink.Block.among,first,read,CoreLink.label,Except.mapError,Functor.map,Except.map,Except.toOption]

omit [Calls σ] in
/-- **A module counts as movable** if it imports the base of its memory. -/
theorem movable_ok {m : WasmLink.Module} {y : Imports} {n : Nat} (imports : m.imports = (rows y n).toArray) :
    isMovable m = y.globals.val.any fun g => decide (WasmBytes.named g.module = "env" ∧ WasmBytes.named g.name = "__memory_base") := by
  have none_ (l : List WasmLink.Import) (h : ∀ i ∈ l, isGlobal i.item = false) :
      (l.any fun i => isGlobal i.item && decide (i.module = "env" ∧ i.name = "__memory_base")) = false := by
    simp only [List.any_eq_false]
    intro i hi; simp [h i hi]
  have some_ (l : List bald_wasm_object.object.Import) : ((l.map globalRow).any fun i => isGlobal i.item && decide (i.module = "env" ∧ i.name = "__memory_base")) =
      l.any fun g => decide (WasmBytes.named g.module = "env" ∧ WasmBytes.named g.name = "__memory_base") := by
    rw [List.any_map]; rfl
  have others : ∀ i ∈ ordered y, isGlobal i.item = false := by
    have f (r) : isGlobal (functionRow r).item = false := rfl
    have t (r) : isGlobal (tagRow r).item = false := rfl
    unfold ordered
    split
    · intro i hi
      rcases List.mem_append.mp hi with h | h <;> obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
      · exact f r
      · exact t r
    · intro i hi
      obtain ⟨o,_,h⟩ := List.mem_filterMap.mp hi
      unfold picked at h
      split at h <;> obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp h
      · exact f r
      · exact t r
  unfold isMovable importsOf
  rw [imports]
  simp only [List.filter_toArray,List.any_toArray,List.any_filter]
  unfold rows
  simp only [List.any_append]
  rw [none_ (memoryRows y) (by simp only [memoryRows,List.mem_map]; rintro _ ⟨_,_,rfl⟩; rfl),
    none_ (y.tables.val.map tableRow) (by simp only [List.mem_map]; rintro _ ⟨_,_,rfl⟩; rfl),none_ _ others,some_,some_]
  simp only [Bool.false_or]
  rw [← List.any_append,List.take_append_drop]

omit [Calls σ] in
/-- **A memory that is to be imported is**, under its name. -/
theorem memory_imported {m : WasmLink.Module} {y : Imports} {n : Nat} (imports : m.imports = (rows y n).toArray) {a b : Str} (from_ : y.memory = some (a,b)) :
    ∃ i ∈ m.imports, isMemory i.item = true ∧ (i.module,i.name) = (WasmBytes.named a,WasmBytes.named b) :=
  ⟨entry a b (.Memory y.memory_type),by rw [imports]; simp [rows,memoryRows,from_],rfl,rfl⟩

/-- **What a loader hears.** The libraries and the paths are those of the link. If the module is movable, the loader reserves memory up to the end of the data, with
enough alignment for each live segment, for each common symbol of an object in the link, and for the word that marks shared memory as filled. -/
theorem loader_told {x : Prefix} {m : WasmLink.Module} {size align entries tls weak rest} (first : m.customs.toList = described x size align entries tls weak :: rest)
    (fits : WasmLink.Tables.dylink.ok (WasmPrefixLoader.meant x size align entries tls weak) = true) (aligned : dylink.alignment x = ok align) :
    (∃ d, dylink? m = some d ∧ d.needed = x.libraries.val.map (fun l => CoreLink.named l.name) ∧ d.runpaths = x.opts.runtime_paths.val.map CoreLink.named) ∧
    (isMovable m = true → size.val = x.data_end.val → memorySize m = x.data_end.val) ∧
    ∃ objects active, FinalInputs.objects x.inputs = ok objects ∧ FinalInputs.active x.inputs = ok active ∧
      (∀ r ∈ x.data.val, ∃ o c, objects.val[r.1.val]? = some o ∧ o.data.val[r.2.val]? = some c ∧ c.alignment_and_flags.val % 128 ≤ memoryAlign m) ∧
      (∀ (i : Std.Usize) o, objects.val[i.val]? = some o → active.val[i.val]? = some true → ∀ s ∈ o.symbols.val, s.flags.val % 4 = 3 →
        s.alignment.val ≤ memoryAlign m) ∧
      (bald_wasm_options.Options.pic x.opts = ok true → bald_wasm_options.Options.shared_memory x.opts = ok true → x.function_layout.initializer.isSome = true →
        2 ≤ memoryAlign m) := by
  have is := told first fits
  have align_ : memoryAlign m = align.val := by simp [memoryAlign,is,WasmPrefixLoader.meant]
  refine ⟨⟨_,is,rfl,rfl⟩,fun moves same => by simp [memorySize,moves,is,WasmPrefixLoader.meant,same],?_⟩
  rw [align_]
  exact WasmLoaderAlign.alignment_enough aligned

#print axioms movable_ok
#print axioms memory_imported
#print axioms loader_told
end WasmPrefixTold
