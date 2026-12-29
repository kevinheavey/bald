import WasmSectionSteps
import WasmLinkEntries
import WasmLinkConstants

/-! The function in each entry of the table is the one that Bald's list has there. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmFramed WasmElementSection
open WasmLink.Tables (functionType)
open WasmLink.Meaning (importsOf isGlobal isMovable importedGlobal? value? constant? entryAt Idle)
namespace WasmTableEntries
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The module imports these globals. The section with imports has the same rows. -/
def Imported (m : WasmLink.Module) (imports : List Import) : Prop :=
  importsOf m isGlobal = (imports.map fun i => (⟨WasmBytes.named i.module,WasmBytes.named i.name,.global (WasmValues.global i.ty)⟩ : WasmLink.Import)).toArray

theorem table_base {m : WasmLink.Module} {imports : List Import} (globals : Imported m imports) (there : ∃ i ∈ imports, isBase false i = true) :
    importedGlobal? m (imports.findIdx (isBase false)) = some ⟨.table,0⟩ := by
  have lt := List.findIdx_lt_length.mpr there
  have is := List.findIdx_getElem (w := lt)
  simp only [isBase,Bool.false_eq_true,ite_false,Bool.and_eq_true,decide_eq_true_eq] at is
  unfold importedGlobal?
  rw [show importsOf m isGlobal = _ from globals]
  have module_ : WasmBytes.named (toStr "env") = "env" := by decide +kernel
  have label : WasmBytes.named (toStr "__table_base") = "__table_base" := by decide +kernel
  simp [List.getElem?_eq_getElem lt,is.1,is.2,module_,label]

omit [Calls σ] in
/-- Where the functions start. -/
theorem start_value {m : WasmLink.Module} {e : elements.Elements} {imports : List Import} (few : imports.length < 2^32) (globals : Imported m imports)
    {pic : Bool} {start : Nat} (movable : isMovable m = pic) (wide : pic = true → e.memory64 = true → e.table64 = true)
    (based : pic = true → ∃ i ∈ imports, isBase (e.memory64 && !e.table64) i = true) (small : pic = false → start < if e.table64 then 2^64 else 2^32) :
    value? m (WasmLink.Tables.expression [base e imports pic start]) =
      some ⟨if isMovable m then .table else .fixed,if pic then 0 else start⟩ := by
  rw [movable]
  cases pic with
  | true =>
    have narrow : (e.memory64 && !e.table64) = false := by
      have := wide rfl
      cases h : e.memory64 <;> simp_all
    have based := based rfl
    simp only [base,narrow,ite_true] at based ⊢
    exact WasmLink.Meaning.value_base (by have := List.findIdx_lt_length.mpr based; omega) (table_base globals based)
  | false =>
    have small := small rfl
    simp only [base,Bool.false_eq_true,ite_false]
    refine WasmLink.Meaning.value_constant ?_
    unfold number
    split <;> rename_i h <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] at small ⊢
    · rw [WasmLink.Meaning.constant_i64,Nat.mod_eq_of_lt small]
    · rw [WasmLink.Meaning.constant_i32,Nat.mod_eq_of_lt small]

omit [Calls σ] in
/-- **Entry `k` of the module's own entries has function `k` of Bald's list.** They start at the base that a loader gives, or at the
option `--table-base`. No segment goes elsewhere, and each that fills a table fits in it. -/
theorem entries_exact {m : WasmLink.Module} {e : elements.Elements} {imports : Slice Import} {patcher : bald_wasm_patch.Patcher}
    {cs a rest : List WasmLink.Element} (taken : Taken e imports patcher a) (elements : m.elements = (cs ++ (a ++ rest)).toArray)
    (idle : ∀ c ∈ cs ++ rest, Idle c) (few : imports.val.length < 2^32) (globals : Imported m imports.val)
    (movable : bald_wasm_options.Options.pic patcher.opts = ok (isMovable m)) (wide : isMovable m = true → e.memory64 = true → e.table64 = true) :
    (∀ s ∈ m.elements, ∀ i o, s.placement = .active i o → (value? m o).map (·.base) = some (if isMovable m then .table else .fixed)) ∧
    (∀ k f, e.functions.val[k]? = some f → ∃ t, e.table = some t ∧
      entryAt m t.val ((if isMovable m then 0 else patcher.opts.module.table_base.val)+k) = some f.val) ∧
    ((∀ t, e.table = some t → (if isMovable m then 0 else patcher.opts.module.table_base.val)+e.functions.val.length ≤ WasmLink.Meaning.tableSize m t.val) →
      ∀ s ∈ m.elements, Idle s ∨ WasmLink.Meaning.Lands m (WasmLink.Meaning.tableSize m) s.items.size s.placement) := by
  rcases taken with ⟨none_,rfl⟩ | ⟨_,t,v,table,off,fit,rfl⟩
  · refine ⟨fun s mem i o active => ?_,fun k f at_ => by simp [none_] at at_,fun _ s mem => .inl ?_⟩
    · rw [elements] at mem
      exact absurd active (idle s (by simpa using mem) i o)
    · rw [elements] at mem
      exact idle s (by simpa using mem)
  · obtain ⟨pic,hpic,based,small,is⟩ := offset_exact few off
    cases same (hpic.symm.trans movable)
    have whole : m.elements.toList = cs ++ active t.val (bytes v.val) e.functions.val :: rest := by rw [elements]; simp
    have value := start_value (e := e) (start := patcher.opts.module.table_base.val) few globals rfl wide based (fun h => by
      cases kind : e.table64 with
      | true => simp only [ite_true]; scalar_tac
      | false => simpa using small h kind)
    rw [← is] at value
    refine ⟨WasmLink.Meaning.based_elements whole idle value,fun k f at_ => ⟨t,table,?_⟩,fun room =>
      WasmLink.Meaning.lands_elements whole idle value (by simpa using room t table)⟩
    refine WasmLink.Meaning.entry_at (type := functionType) (fs := e.functions.val.map (·.val)) (by rw [whole]; simp [active,List.map_map,Function.comp_def]) idle value (by simp [at_])
      (fit f (List.mem_of_getElem? at_))

#print axioms entries_exact
end WasmTableEntries
