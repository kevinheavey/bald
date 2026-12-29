import WasmPrefixSteps
import WasmLinkFinish

/-! Which number each import has. A module counts its imports of each kind apart, and these are Bald's lists. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result bald_wasm_image_prefix LinkBytes WasmFramed WasmPrefix WasmPrefixImports
open WasmLink.Meaning (importsOf isFunc isTable isMemory isGlobal isTag defined? typeAt)
namespace WasmImportSpaces
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The order has each function and each tag once, and both by their numbers. -/
def InOrder (x : Imports) : Prop :=
  ∀ o, x.order = some o → (o.val.filter fun p => p.1 = 0#u8).map (·.2.val) = List.range x.functions.val.length ∧
    (o.val.filter fun p => ¬p.1 = 0#u8).map (·.2.val) = List.range x.tags.val.length

private theorem all_kept {α : Type} {f : α → WasmLink.Import} {t : WasmLink.External → Bool} (h : ∀ a, t (f a).item = true) (l : List α) :
    (l.map f).filter (t ·.item) = l.map f := by
  rw [List.filter_eq_self]
  simpa using fun a _ => h a

private theorem none_kept {α : Type} {f : α → WasmLink.Import} {t : WasmLink.External → Bool} (h : ∀ a, t (f a).item = false) (l : List α) :
    (l.map f).filter (t ·.item) = [] := by
  rw [List.filter_eq_nil_iff]
  simpa using fun a _ => h a

private theorem listed {α β : Type} (g : α → β) (xs : List α) : ((List.range xs.length).filterMap fun i => (xs[i]?).map g) = xs.map g := by
  apply List.ext_getElem?
  intro i
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.range_succ_eq_map]
    cases i with
    | zero => simp
    | succ i => simpa [List.filterMap_map] using ih i

private theorem picks (x : Imports) (o : List (Std.U8 × Std.U32)) {t : WasmLink.External → Bool} (keeps : Std.U8 × Std.U32 → Bool)
    (one : ∀ p r, picked x p = some r → t r.item = keeps p) :
    (o.filterMap (picked x)).filter (t ·.item) = (o.filter keeps).filterMap (picked x) := by
  induction o with
  | nil => rfl
  | cons p o ih =>
    cases e : picked x p with
    | none => cases k : keeps p <;> simp [e,k,ih]
    | some r =>
      have := one p r e
      cases k : keeps p <;> rw [k] at this <;> simp [e,k,this,ih]

theorem picked_function {x : Imports} {p r} (h : picked x p = some r) : isFunc r.item = decide (p.1 = 0#u8) ∧ isTag r.item = decide (¬p.1 = 0#u8) ∧
    isTable r.item = false ∧ isMemory r.item = false ∧ isGlobal r.item = false := by
  unfold picked at h
  by_cases kind : p.1 = 0#u8
  · rw [ite_eq_left kind] at h
    obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [kind]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [ite_eq_right kind] at h
    obtain ⟨f,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [kind]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem ordered_none {x : Imports} {t : WasmLink.External → Bool} (h : ∀ p r, picked x p = some r → t r.item = false)
    (f : ∀ a, t (functionRow a).item = false) (g : ∀ a, t (tagRow a).item = false) : (ordered x).filter (t ·.item) = [] := by
  unfold ordered
  split
  · rw [List.filter_append,none_kept f,none_kept g]; rfl
  · rw [picks x _ (fun _ => false) h]; simp

theorem ordered_functions {x : Imports} (order : InOrder x) : (ordered x).filter (isFunc ·.item) = x.functions.val.map functionRow := by
  unfold ordered
  split
  · rw [List.filter_append,all_kept (fun _ => rfl),none_kept (fun _ => rfl),List.append_nil]
  · rename_i o here
    rw [picks x _ (fun p => decide (p.1 = 0#u8)) fun p r h => (picked_function h).1]
    rw [← listed,← (order o here).1,List.filterMap_map]
    refine List.filterMap_congr fun p m => ?_
    have := (List.mem_filter.mp m).2
    simp only [decide_eq_true_eq] at this
    simp [picked,this]

theorem ordered_tags {x : Imports} (order : InOrder x) : (ordered x).filter (isTag ·.item) = x.tags.val.map tagRow := by
  unfold ordered
  split
  · rw [List.filter_append,none_kept (fun _ => rfl),all_kept (fun _ => rfl),List.nil_append]
  · rename_i o here
    rw [picks x _ (fun p => decide (¬p.1 = 0#u8)) fun p r h => (picked_function h).2.1]
    rw [← listed,← (order o here).2,List.filterMap_map]
    refine List.filterMap_congr fun p m => ?_
    have := (List.mem_filter.mp m).2
    simp only [decide_eq_true_eq] at this
    simp [picked,this]

/-- **The imports of each kind are Bald's list of them**, in its order. -/
theorem spaces {x : Imports} {n : Nat} {m : WasmLink.Module} (imports : m.imports = (rows x n).toArray) (order : InOrder x) :
    importsOf m isMemory = (memoryRows x).toArray ∧ importsOf m isTable = (x.tables.val.map tableRow).toArray ∧
      importsOf m isGlobal = (x.globals.val.map globalRow).toArray ∧ importsOf m isFunc = (x.functions.val.map functionRow).toArray ∧
      importsOf m isTag = (x.tags.val.map tagRow).toArray := by
  have e (t : WasmLink.External → Bool) : importsOf m t = ((rows x n).filter (t ·.item)).toArray := by
    unfold importsOf; rw [imports]; simp
  simp only [e,rows,memoryRows,List.filter_append]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [all_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),
      ordered_none (fun p r h => (picked_function h).2.2.2.1) (fun _ => rfl) (fun _ => rfl)]
    simp
  · rw [none_kept (fun _ => rfl),all_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),
      ordered_none (fun p r h => (picked_function h).2.2.1) (fun _ => rfl) (fun _ => rfl)]
    simp
  · rw [none_kept (fun _ => rfl),none_kept (fun _ => rfl),all_kept (fun _ => rfl),all_kept (fun _ => rfl),
      ordered_none (fun p r h => (picked_function h).2.2.2.2) (fun _ => rfl) (fun _ => rfl)]
    simp only [List.nil_append,← List.map_append,List.take_append_drop]
  · rw [none_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),ordered_functions order]
    simp
  · rw [none_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),none_kept (fun _ => rfl),ordered_tags order]
    simp

/-- What `Spaces` asks of an import. -/
def Outside (m : WasmLink.Module) (module label : Str) (shape : WasmLink.Meaning.Shape) (n : Nat) : Prop :=
  ∀ (l : WasmLink.Meaning.Link) (im : WasmLink.Meaning.Image), l.Placed m im n (.outside (WasmBytes.named module) (WasmBytes.named label) shape)

section
variable {x : Imports} {n : Nat} {m : WasmLink.Module} (imports : m.imports = (rows x n).toArray) (order : InOrder x)
include imports order

/-- The place of an import in Bald's list is its number. -/
theorem function_outside {k f type} (at_ : x.functions.val[k]? = some f) (known : typeAt m f.2.val = some type) :
    Outside m f.1.module f.1.name (.func type) k := fun l im =>
  ⟨functionRow f,by rw [show importsOf m isFunc = _ from (spaces imports order).2.2.2.1]; simp [at_],rfl,rfl,by
    show (typeAt m f.2.val).map _ = _
    rw [known]; rfl⟩

theorem tag_outside {k t type} (at_ : x.tags.val[k]? = some t) (known : typeAt m t.2.val = some type) :
    Outside m t.1.module t.1.name (.tag type) k := fun l im =>
  ⟨tagRow t,by rw [show importsOf m isTag = _ from (spaces imports order).2.2.2.2]; simp [at_],rfl,rfl,by
    show (typeAt m t.2.val).map _ = _
    rw [known]; rfl⟩

theorem global_outside {k g} (at_ : x.globals.val[k]? = some g) :
    Outside m g.module g.name (.global (WasmValues.global g.ty)) k := fun l im =>
  ⟨globalRow g,by rw [show importsOf m isGlobal = _ from (spaces imports order).2.2.1]; simp [at_],rfl,rfl,rfl⟩

theorem table_outside {k t} (at_ : x.tables.val[k]? = some t) : Outside m t.1.module t.1.name (.table (meant t.2)) k := fun l im =>
  ⟨tableRow t,by rw [show importsOf m isTable = _ from (spaces imports order).2.1]; simp [at_],rfl,rfl,rfl⟩

/-- Tables of the module's own come after those that it imports. -/
theorem table_defined {ts : List bald_wasm_image_prefix.bald_wasm_types.table_type.TableType} (tables : m.tables = (ts.map meant).toArray) {k t}
    (at_ : ts[k]? = some t) : defined? m isTable m.tables (x.tables.val.length+k) = some (meant t) := by
  unfold defined?
  rw [show importsOf m isTable = _ from (spaces imports order).2.1,tables]
  simp [at_]

/-- A table has as many entries as Bald's list says, unless a loader makes room for them in table 0. -/
theorem table_size {ts : List bald_wasm_image_prefix.bald_wasm_types.table_type.TableType} (tables : m.tables = (ts.map meant).toArray) {k t}
    (at_ : (x.tables.val.map (·.2) ++ ts)[k]? = some t) (fixed : ¬(WasmLink.Meaning.isMovable m = true ∧ k = 0)) :
    WasmLink.Meaning.tableSize m k = t.minimum.val := by
  have all : (m.imports.toList.filterMap fun i => match i.item with | .table t => some t | _ => none) = x.tables.val.map fun t => meant t.2 := by
    have sieved (l : List WasmLink.Import) : l.filterMap (fun i => match i.item with | .table t => some t | _ => none) =
        (l.filter (isTable ·.item)).filterMap (fun i => match i.item with | .table t => some t | _ => none) := by
      induction l with
      | nil => rfl
      | cons i l ih => cases h : i.item <;> simp [h,isTable,ih]
    have kept := congrArg Array.toList (show importsOf m isTable = _ from (spaces imports order).2.1)
    rw [sieved]
    simp only [importsOf,Array.toList_filter] at kept
    rw [kept]
    simp [List.filterMap_map,Function.comp_def,tableRow,entry,WasmSections.row,WasmSections.item,same_row,item,meant]
  unfold WasmLink.Meaning.tableSize
  rw [ite_eq_right fixed]
  show (match ((m.imports.toList.filterMap fun i => match i.item with | .table t => some t | _ => none) ++ m.tables.toList)[k]? with
    | some t => t.limits.min | none => 0) = _
  rw [all,tables]
  have : (x.tables.val.map fun t => meant t.2) ++ (ts.map meant) = (x.tables.val.map (·.2) ++ ts).map meant := by simp
  simp only [this,List.getElem?_map,at_]
  rfl

/-- So do tags. -/
theorem tag_defined {ks : List Std.U32} (tags : m.tags = (ks.map (·.val)).toArray) {k t} (at_ : ks[k]? = some t) :
    defined? m isTag m.tags (x.tags.val.length+k) = some t.val := by
  unfold defined?
  rw [show importsOf m isTag = _ from (spaces imports order).2.2.2.2,tags]
  simp [at_]

/-- And globals. -/
theorem global_defined {gs : List WasmLink.Global} (globals : m.globals = gs.toArray) {k g} (at_ : gs[k]? = some g) :
    defined? m isGlobal m.globals (x.globals.val.length+k) = some g := by
  unfold defined?
  rw [show importsOf m isGlobal = _ from (spaces imports order).2.2.1,globals]
  simp [at_]

end

#print axioms spaces
#print axioms function_outside
#print axioms tag_outside
#print axioms global_outside
#print axioms table_outside
#print axioms table_defined
#print axioms tag_defined
#print axioms table_size
#print axioms global_defined
end WasmImportSpaces
