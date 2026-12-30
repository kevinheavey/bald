import WasmImportSpaces

/-! A module that imports a table, a memory, a global, a tag and a function, in a link that puts the tag in front of the function.
It has a table, a tag, a global and a function of its own. -/
open Aeneas Aeneas.Std Result bald_wasm_image_prefix LinkBytes WasmFramed WasmPrefix WasmPrefixImports WasmImportSpaces
open WasmLink.Meaning (isFunc isTable isGlobal isTag defined? typeAt)
namespace WasmImportSpacesExample
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Table := bald_wasm_image_prefix.bald_wasm_types.table_type.TableType
def env : Str := toStr "env"
def table : bald_wasm_object.object.Import := ⟨env,toStr "__indirect_function_table",0#u32⟩
/-- A mutable `i32`. -/
def stack : bald_wasm_object.object.Import := ⟨env,toStr "__stack_pointer",383#u32⟩
def thrown : bald_wasm_object.object.Import := ⟨env,toStr "__cpp_exception",0#u32⟩
def puts : bald_wasm_object.object.Import := ⟨env,toStr "puts",0#u32⟩
/-- At least four functions, and one to nine. -/
def four : Table := ⟨112#u32,false,4#u64,none⟩
def nine : Table := ⟨112#u32,false,1#u64,some 9#u64⟩

/-- What Bald chose. The order names functions with 0 and tags with 1. -/
def chosen : Imports where
  memory := some (env,toStr "memory")
  memory_type := ⟨2#u64,.Unbounded,.Standard,false⟩
  tables := .from [(table,four)] (by simp; scalar_tac)
  globals := .from [stack] (by simp; scalar_tac)
  functions := .from [(puts,1#u32)] (by simp; scalar_tac)
  tags := .from [(thrown,0#u32)] (by simp; scalar_tac)
  order := some (.from [(1#u8,0#u32),(0#u8,0#u32)] (by simp; scalar_tac))

def types : List WasmLink.FuncType := [⟨[.i32],[]⟩,⟨[.i32],[.i32]⟩]
def own : Slice Table := .from [nine] (by simp; scalar_tac)
def counter : WasmLink.Global := ⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩

def module : WasmLink.Module where
  types := types.toArray
  imports := (rows chosen 0).toArray
  functions := #[⟨1,⟨#[0,0x20,0,0x0b]⟩⟩]
  tables := #[⟨.ref true (-16),⟨1,some 9,false,false,none⟩⟩]
  tags := #[0]
  globals := #[counter]

theorem in_order : InOrder chosen := by
  rintro o ⟨⟩
  constructor <;> simp [chosen,List.range_succ]

theorem tables_ : module.tables = ([nine].map meant).toArray := rfl

/-- The function `puts` takes and returns an `i32`, although the tag stands before it in the file. -/
theorem function : Outside module env (toStr "puts") (.func ⟨[.i32],[.i32]⟩) 0 :=
  function_outside (x := chosen) (n := 0) rfl in_order (f := (puts,1#u32)) (by simp [chosen]) rfl
theorem tag : Outside module env (toStr "__cpp_exception") (.tag ⟨[.i32],[]⟩) 0 :=
  tag_outside (x := chosen) (n := 0) rfl in_order (t := (thrown,0#u32)) (by simp [chosen]) rfl
theorem global : Outside module env (toStr "__stack_pointer") (.global ⟨.i32,true⟩) 0 :=
  global_outside (x := chosen) (n := 0) rfl in_order (g := stack) (by simp [chosen])
theorem table_ : Outside module env (toStr "__indirect_function_table") (.table ⟨.ref true (-16),⟨4,none,false,false,none⟩⟩) 0 :=
  table_outside (x := chosen) (n := 0) rfl in_order (t := (table,four)) (by simp [chosen])

/-- **What the module defines itself has the next number.** -/
theorem defined : defined? module isTable module.tables 1 = some ⟨.ref true (-16),⟨1,some 9,false,false,none⟩⟩ ∧
    defined? module isTag module.tags 1 = some 0 ∧ defined? module isGlobal module.globals 1 = some counter :=
  ⟨table_defined (x := chosen) (n := 0) rfl in_order tables_ (k := 0) rfl,
    tag_defined (x := chosen) (n := 0) rfl in_order (ks := [0#u32]) rfl (k := 0) rfl,
    global_defined (x := chosen) (n := 0) rfl in_order (gs := [counter]) rfl (k := 0) rfl⟩

/-- Neither table is one that a loader enlarges, as the module is not movable. -/
theorem sizes : WasmLink.Meaning.tableSize module 0 = 4 ∧ WasmLink.Meaning.tableSize module 1 = 1 := by
  have fixed : WasmLink.Meaning.isMovable module = false := by decide +kernel
  exact ⟨table_size (x := chosen) (n := 0) rfl in_order tables_ (t := four) (by simp [chosen]) (by simp [fixed]),
    table_size (x := chosen) (n := 0) rfl in_order tables_ (t := nine) (by simp [chosen]) (by simp)⟩

/-- The sections up to the tags are those of the Lean linker. -/
theorem sections : WasmPrefixSteps.first chosen own true types [1] [0#u32] 0 = WasmLink.Tables.early module :=
  WasmPrefixSteps.first_early (n := 0) (ns := [1]) (ks := [0#u32]) rfl rfl (by simp [module]) (by simp [own,module]; rfl) rfl rfl

#print axioms function
#print axioms tag
#print axioms global
#print axioms table_
#print axioms defined
#print axioms sizes
#print axioms sections
end WasmImportSpacesExample
