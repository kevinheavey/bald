import WasmImageSections

/-! Single exports and globals on which each fault shows. -/
open Aeneas Aeneas.Std Result bald_wasm_image_sections
namespace WasmExportCases

def seen {α : Type _} {β : Type} (m : Result α) (f : α → β) : Option β :=
  match m.match with
  | .ok x => some (f x)
  | _ => none

/-- The kind and index of each row. -/
def kinds (rows : alloc.vec.Vec (String × Std.U8 × Std.U32)) : List (Nat × Nat) := rows.val.map fun r => (r.2.1.val,r.2.2.val)

/-- The packed type and the bytes of each global. -/
def contents (globals : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) : List (Nat × List Nat) :=
  globals.val.map fun g => (g.1.val,g.2.val.map (·.val))

def addresses : exports.Addresses := ⟨3#u32,127#u8,false,1024#u64⟩

def symbol (kind : Std.U8) (tls : Bool) (value : Std.U64) (wrapper : Option Std.U32) :=
  exports.symbol "x" ⟨kind,tls,value,wrapper⟩ addresses (.new _) (.new _)

def ExportGlobal := seen (symbol 2#u8 false 7#u64 none) fun r => kinds r.2.2
/-- Function 9 runs constructors around function 7. -/
def ExportWrapper := seen (symbol 0#u8 false 7#u64 (some 9#u32)) fun r => kinds r.2.2
/-- An offset of 6 in each thread's block. -/
def ExportThread := seen (symbol 1#u8 true 1030#u64 none) fun r => contents r.2.1
def ExportConstant := seen (exports.Addresses.constant addresses (.new _) 5#u64) fun r => contents r.2
def ExportMemory := seen (exports.memory (some (toStr "memory")) false (.new _)) fun r => kinds r.2

def never : core.ops.function.Fn Unit Str Bool :=
  ⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩

/-- Function 4 applies relocations, and function 5 starts. -/
def ExportStart := seen (exports.functions never
  ⟨none,none,0#usize,0#u32,none,none,some 4#u32,some 5#u32,9#u32⟩ true () (.new _)) fun r => kinds r.2

def initial : globals.Initial := ⟨512#u64,1#u64,1024#u64,8#u64,some 3#u32,false,false⟩

def GlobalStack := seen (globals.Initial.of initial .StackPointer false) fun r => (r.1,r.2.val)
def GlobalThread := seen (globals.Initial.of initial .TlsBase false) fun r => (r.1,r.2.val)
def GlobalAlign := seen (globals.Initial.of initial .TlsAlign false) fun r => (r.1,r.2.val)

/-- The bytes of one section. -/
def written (m : Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)) := seen m fun r => r.1.val.map (·.val)

/-- One global that holds 5. -/
def TailGlobals := written (write_globals (.from [(127#u32,.from [65#u8,5#u8,11#u8] (by simp; scalar_tac))] (by simp; scalar_tac)) (.new _) (.new _))
/-- The name x of global 7. -/
def TailExports := written (write_exports (.from [("x",3#u8,7#u32)] (by simp; scalar_tac)) (.new _) (.new _))
/-- Function 3 clears memory, and function 4 relocates globals. -/
def TailStart := written (write_start ⟨none,none,0#usize,0#u32,none,some ⟨3#u32,.ImportedBss⟩,some 4#u32,none,5#u32⟩ (.new _) (.new _))

/-- Three segments that no code copies from. -/
def TailCount := written (write_data_count 3#u32 false (.new _) (.new _))

/-- Nothing here needs what these types hold. -/
instance : Foreign Unit := by constructor <;> (intros; exact Unit)

/-- Only a segment that declares functions. -/
def ElementCount := seen (elements.Elements.count (σ := Unit) ⟨.new _,.new _,none,false,false⟩ true) (·.val)
/-- The base of the table. -/
def ElementBase := seen (elements.Elements.offset.closure_1.Insts.CoreOpsFunctionFnMutTupleShared7ImportBool.call_mut ()
  ⟨toStr "env",toStr "__table_base",0#u32⟩) (·.1)

end WasmExportCases
