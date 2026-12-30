import WasmChosenSaid
import WasmSmallLink

/-! The objects of the small link say what their files say, so the theorems of `WasmChosenSaid` give what selection needs of them: a function in a COMDAT group, one that
calls an import, and the import itself. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds
open WasmLink (WellFormed)
open WasmLink.Plain (Says SaysSymbol SaysPart Unsymboled Agree)
open WasmSmallLink (caller caller' inline' function f_ g_ main_)
namespace WasmChosenSaid.Example

/-- The parts of an object with one function that need no look at its symbols. -/
theorem good {i s c} (symbols_ : ∀ x ∈ s, WasmLink.symbolOk (WasmSmallLink.module i) (WasmSmallLink.module i).imported x = true)
    (names : ((s.toList.filter (!WasmLink.local_ ·)).map (·.name)).Nodup) (tables : WasmLink.tablesOk (WasmSmallLink.file i s c) = true)
    (parts : ∀ p ∈ c.flatMap (·.parts), WasmLink.partOk (WasmSmallLink.module i) (WasmSmallLink.module i).imported p = true)
    (groups : (c.flatMap (·.parts)).Nodup) : WellFormed (WasmSmallLink.file i s c) where
  symbols := symbols_
  names := names
  tables := tables
  segments := rfl
  code := rfl
  data := rfl
  custom := rfl
  codeFields := by intro x h; simp [WasmSmallLink.file,WasmSmallLink.module] at h; subst h; exact trivial
  dataFields := by intro x h; cases h
  customFields := by intro x h; cases h
  parts := parts
  groups := groups
  inits := by intro x h; cases h

theorem good_caller : WellFormed caller' := good (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem good_inline : WellFormed inline' := good (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem name_f : nameOf WasmSmallLink.f_ = "f" := spelled.mp WasmSmallLink.spelled_f
theorem name_g : nameOf WasmSmallLink.g_ = "g" := spelled.mp WasmSmallLink.spelled_g
theorem name_main : nameOf WasmSmallLink.main_ = "main" := spelled.mp WasmSmallLink.spelled_main
theorem name_env : nameOf (toStr "env") = "env" := by decide +kernel

theorem agree_nil {α β : Type} {R : α → β → Prop} : Agree R [] [] := ⟨rfl,fun i a b h => by cases h⟩
theorem agree_cons {α β : Type} {R : α → β → Prop} {a b l l'} (h : R a b) (t : Agree R l l') : Agree R (a::l) (b::l') := by
  refine ⟨congrArg (·+1) t.1,fun i x y hx hy => ?_⟩
  cases i with
  | zero => cases hx; cases hy; exact h
  | succ i => exact t.2 i x y hx hy

theorem func_defined {file : WasmLink.ObjectFile} {n : String} {z : Str} {i f : Std.U32} (name_ : nameOf z = n) (weak : f = 0#u32 ∨ f = 1#u32) :
    SaysSymbol file [] (plainSymbol (function z f i)) ⟨n,.func,.index i.val,none,f.val⟩ := by
  subst name_
  constructor <;> rcases weak with rfl | rfl <;> simp [plainSymbol,function,kindOf] <;> decide

/-- An object with one function says what a file with one says, if the lists of imports, symbols and groups do. -/
theorem object_says {i s c i' s' c'} (imports_ : i.val.map (plainImport fun t => .func t.val) = WasmLink.Plain.imports (WasmSmallLink.module i') .func)
    (rest : ∀ space, space ≠ .func → WasmLink.Plain.imports (WasmSmallLink.module i') space = [])
    (symbols_ : Agree (SaysSymbol (WasmSmallLink.file i' s' c') []) (s.val.map plainSymbol) s'.toList)
    (groups : Agree (fun c w => c.1 = w.name ∧ Agree (SaysPart []) c.2 w.parts) (c.val.map fun c => (nameOf c.name,c.entries.val.map plainPart)) c') :
    Says (WasmSmallLink.file i' s' c') (said (WasmSmallLink.object s i c)) [] := by
  have global_ := rest .global (by decide)
  have tag_ := rest .tag (by decide)
  have table_ := rest .table (by decide)
  constructor
  case functionImports => exact imports_
  case symbols => exact ⟨_,[],(List.append_nil _).symm,symbols_,.inl rfl⟩
  case comdats => exact groups
  case ordered => exact ⟨rfl,.nil⟩
  case globalImports => simpa [said,WasmSmallLink.object,WasmSmallLink.file] using global_.symm
  case tagImports => simpa [said,WasmSmallLink.object,WasmSmallLink.file] using tag_.symm
  case tableImports => simp [said,WasmSmallLink.object,WasmSmallLink.file,table_]
  case tables => simp [said,WasmSmallLink.object,WasmSmallLink.file,table_]; rfl
  case code =>
    simp [said,WasmSmallLink.object,WasmSmallLink.file,WasmSmallLink.module,plainChunk,WasmSmallLink.body,recordsOf,listed,WasmLink.Plain.chunk]; rfl
  all_goals simp [said,WasmSmallLink.object,WasmSmallLink.file,WasmSmallLink.module]
  all_goals rfl

theorem inline_says : Says inline' (said WasmSmallLink.inline) [] := by
  refine object_says (by simp; rfl) (fun _ _ => by rfl) ?_ ?_ <;> simp only [WasmSmallLink.vec_val,List.map_cons,List.map_nil]
  · exact agree_cons (func_defined name_g (.inr rfl)) agree_nil
  · exact agree_cons ⟨name_g,agree_cons rfl agree_nil⟩ agree_nil

theorem caller_says : Says caller' (said caller) [] := by
  refine object_says ?_ (fun x h => by cases x <;> first | rfl | exact absurd rfl h) ?_ ?_ <;> simp only [WasmSmallLink.vec_val,List.map_cons,List.map_nil]
  · rw [plainImport,name_env,name_f]; rfl
  · refine agree_cons (func_defined name_main (.inl rfl)) (agree_cons ?_ agree_nil)
    constructor
    case import_ =>
      intro k
      have one : (WasmLink.importsIn caller'.module .func)[0]? = some 0 := by decide +kernel
      constructor
      · intro h; cases h; exact ⟨rfl,.func,rfl,one⟩
      · rintro ⟨-,_,h,at_⟩; cases h; exact one.symm.trans at_
    all_goals simp [plainSymbol,function,kindOf,name_f]
    all_goals decide
  · exact agree_nil

theorem no_table (k : Nat) : ¬ Unsymboled inline' k := by
  intro h
  have := h.function
  rw [show WasmLink.Plain.imports inline'.module .table = [] from rfl] at this
  cases this

/-- **All that selection needs of an object with a group.** -/
theorem inline_stands : WasmChosen.Stands inline' WasmSmallLink.inline ∧ WasmChosen.Read inline' WasmSmallLink.inline :=
  ⟨stands_said good_inline inline_says (by decide +kernel) WasmModel.unrejected,read_said good_inline inline_says no_table⟩

/-- Its function `main` is its first after the import. -/
theorem main_held : WasmSelected.heldOf caller (function main_ 0#u32 1#u32) = some (.item .func 0) := by
  rw [held_said (counted good_caller caller_says) (x := ⟨"main",.func,.index 1,none,0⟩) (by decide +kernel) (func_defined name_main (.inl rfl))]
  decide +kernel
#print axioms inline_stands
#print axioms main_held
end WasmChosenSaid.Example
