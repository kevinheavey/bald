import WasmSections

/-! The sections of a small module, for which the assumptions of the theorems about their writers hold: a function, a table, a memory, a global and a tag are
imported, and each section has two rows. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_index_sections LinkBytes
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator)
open WasmLink.Tables (Placement.flags)
namespace WasmSectionsExample

abbrev it (T : Type) := core.iter.traits.iterator.IteratorSliceIter T

/-- A list with its count. -/
theorem listed {T : Type} (l : List T) (few : l.length ≤ Usize.max) : (it T).Yields ⟨.from l few,0⟩ l := by
  simpa using Iterator.Yields.ofSlice (.from l few) 0

def table : bald_wasm_index_sections.bald_wasm_types.table_type.TableType := ⟨112#u32,false,1#u64,none⟩
def bounded : bald_wasm_index_sections.bald_wasm_types.table_type.TableType := ⟨112#u32,false,1#u64,some 9#u64⟩
def limits : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType := ⟨1#u64,.Unbounded,.Standard,false⟩

def a : Str := toStr "a"
def b : Str := toStr "env"
theorem short : a.val.length < 2^32 ∧ b.val.length < 2^32 := by decide +kernel

/-- One import of each kind. -/
def imported : List Import := [⟨b,a,.Function 5#u32⟩,⟨b,a,.Table table⟩,⟨b,a,.Memory limits⟩,⟨b,a,.Global 383#u32⟩,⟨b,a,.Tag 5#u32⟩]

theorem imports_ (out : Buffer) : Puts out (WasmLink.Tables.importSection.put (imported.map WasmSections.row).toArray)
    (imports (it _) out 5#u32 ⟨.from imported (by simp [imported]; scalar_tac),0⟩) :=
  WasmSections.imports_put _ _ _ (listed _ _) (by
    intro x m
    simp only [imported,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl <;> refine ⟨short.2,short.1,?_⟩ <;> first | trivial | exact .inr (.inl (by decide)) | exact .inl (by decide)) _ rfl out

def numbers : List Std.U32 := [3#u32,200#u32]

theorem tags_ (out : Buffer) : Puts out (WasmLink.Tables.tagSection.put #[3,200]) (tags (it _) out 2#u32 ⟨.from numbers (by simp [numbers]; scalar_tac),0⟩) :=
  WasmSections.tags_put _ _ numbers (listed _ _) _ rfl out

def both : Slice bald_wasm_index_sections.bald_wasm_types.table_type.TableType := .from [table,bounded] (by simp; scalar_tac)

theorem tables_ (out : Buffer) : Puts out (WasmLink.Tables.tableSection.put (both.val.map fun t => WasmTypeWriters.table (WasmSections.table t)).toArray) (tables out both) := by
  refine WasmSections.tables_put both (by simp [both]) (fun x m => ?_) out
  simp only [both,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> exact .inr (.inl (by decide))

/-- A function without parameters that returns an `i32`, and one that takes it. -/
def types_ : List WasmLink.FuncType := [⟨[],[.i32]⟩,⟨[.i32],[]⟩]
def groups : Slice (alloc.vec.Vec Std.U8) := .from [.from [96#u8,0#u8,1#u8,127#u8] (by simp; scalar_tac),.from [96#u8,1#u8,127#u8,0#u8] (by simp; scalar_tac)] (by simp; scalar_tac)

theorem types_written (out : Buffer) : Puts out (WasmLink.Tables.typeSection.put types_.toArray) (types out groups) :=
  WasmSections.types_put groups (by simp [groups]) types_ (by decide +kernel) out

/-- `i32.const 1` ends an offset, and a mutable `i32` follows a constant one. -/
def offset : Slice Std.U8 := .from [65#u8,1#u8,11#u8] (by simp; scalar_tac)
def values : List (Std.U32 × Slice Std.U8) := [(127#u32,offset),(383#u32,offset)]

theorem globals_ (out : Buffer) : Puts out (WasmLink.Tables.globalSection.put (values.map fun x => ⟨WasmValues.global x.1,bytes x.2.val⟩).toArray)
    (globals (it _) out 2#u32 ⟨.from values (by simp [values]; scalar_tac),0⟩) :=
  WasmSections.globals_put _ _ _ (listed _ _) (by
    intro x m
    simp only [values,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> exact .inl (by decide)) _ rfl out

def exported : List (Str × Std.U8 × Std.U32) := [(a,0#u8,7#u32),(b,3#u8,1#u32)]

theorem exports_ (out : Buffer) : Puts out (WasmLink.Tables.exportSection.put (exported.map fun x => ⟨WasmBytes.named x.1,WasmSections.space x.2.1,x.2.2.val⟩).toArray)
    (exports (it _) out 2#u32 ⟨.from exported (by simp [exported]; scalar_tac),0⟩) :=
  WasmSections.exports_put _ _ _ (listed _ _) (by
    intro x m
    simp only [exported,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨short.1,by decide⟩
    · exact ⟨short.2,by decide⟩) _ rfl out

theorem elements_ (out : Buffer) : Puts out (WasmLink.Tables.elementEntry.put ⟨.active 1 (bytes offset.val),WasmLink.Tables.functionType,
      (numbers.map fun x => WasmLink.Tables.functionRef x.val).toArray⟩) (table_functions (it _) out 1#u32 offset 2#u32 ⟨.from numbers (by simp [numbers]; scalar_tac),0⟩) :=
  WasmSections.table_functions_put _ _ numbers (listed _ _) _ rfl 1#u32 offset out

/-- Six bytes, of which two and one make room for 64. The second is signed. -/
def source : Slice Std.U8 := .from [1#u8,2#u8,3#u8,4#u8,5#u8,6#u8] (by simp; scalar_tac)
def operands : List Operand := [⟨1#usize,3#usize,false,64#u32⟩,⟨4#usize,5#usize,true,64#u32⟩]

theorem initializer_ (out : Buffer) : Puts out (bytes [1#u8] ++ Codec.u32.put 64 ++ (bytes [4#u8] ++ (Codec.signed 33).put 64 ++ bytes [6#u8]))
    (initializer (it _) out source ⟨.from operands (by simp [operands]; scalar_tac),0⟩) :=
  WasmSections.initializer_put _ _ operands (listed _ _) source _ (by rfl) out

/-! ## Parts of `dylink.0` -/

theorem names_ (out : Buffer) : Puts out (WasmLink.Tables.frames.put #[(raw 5#u8,WasmLink.Tables.nameList.put ([a,b].map WasmBytes.named).toArray)])
    (dylink.names (it _) out 5#u8 2#u32 ⟨.from [a,b] (by simp; scalar_tac),0⟩) :=
  WasmSections.dylink_names_put _ _ _ (listed _ _) (by
    intro x m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact short.1
    · exact short.2) _ _ rfl (by decide +kernel) out

def flagged : List (Str × Std.U32) := [(a,4#u32),(b,256#u32)]

theorem flags_ (out : Buffer) : Puts out (WasmLink.Tables.frames.put #[(3,WasmLink.Tables.exportFlags.put (flagged.map fun x => (WasmBytes.named x.1,x.2.val)).toArray)])
    (dylink.exports (it _) out 2#u32 ⟨.from flagged (by simp [flagged]; scalar_tac),0⟩) :=
  WasmSections.dylink_exports_put _ _ _ (listed _ _) (by
    intro x m
    simp only [flagged,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact short.1
    · exact short.2) _ rfl (by decide +kernel) out

def optional : List (Str × Str × Std.U32) := [(b,a,1#u32),(b,b,17#u32)]

theorem optional_ (out : Buffer) : Puts out (WasmLink.Tables.frames.put
      #[(4,WasmLink.Tables.importFlags.put (optional.map fun x => (WasmBytes.named x.1,WasmBytes.named x.2.1,x.2.2.val)).toArray)])
    (dylink.imports (it _) out 2#u32 ⟨.from optional (by simp [optional]; scalar_tac),0⟩) :=
  WasmSections.dylink_imports_put _ _ _ (listed _ _) (by
    intro x m
    simp only [optional,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨short.2,short.1⟩
    · exact ⟨short.2,short.2⟩) _ rfl (by decide +kernel) out

#print axioms imports_
#print axioms tags_
#print axioms tables_
#print axioms types_written
#print axioms globals_
#print axioms exports_
#print axioms elements_
#print axioms initializer_
#print axioms names_
#print axioms flags_
#print axioms optional_
end WasmSectionsExample
