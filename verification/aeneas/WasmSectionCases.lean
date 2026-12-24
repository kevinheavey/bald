import WasmIndexSections

/-! One observation per section, with rows of every kind. -/
open Aeneas Aeneas.Std Result bald_wasm_index_sections
namespace WasmSectionCases

def written (f : alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match (f (alloc.vec.Vec.new Std.U8)).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

abbrev it (T : Type) := core.iter.traits.iterator.IteratorSliceIter T

def rows {T : Type} (n : Std.Usize) (l : List T) (h : l.length = n.val := by rfl) : core.slice.iter.Iter T :=
  ⟨(Array.make n l h).to_slice,0⟩

def row (i : Item) := written fun out => imports (it Import) out 1#u32 (rows 1#usize [⟨toStr "a",toStr "b",i⟩])

def table : bald_wasm_index_sections.bald_wasm_types.table_type.TableType := ⟨112#u32,false,1#u64,none⟩

def limits : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType := ⟨1#u64,.Unbounded,.Standard,false⟩

def indexes := rows 2#usize [3#u32,200#u32]

def offset : Slice Std.U8 := (Array.make 3#usize [65#u8,1#u8,11#u8]).to_slice

def ImportFunction := row (.Function 5#u32)
def ImportTable := row (.Table table)
def ImportMemory := row (.Memory limits)
def ImportGlobal := row (.Global 383#u32)
def ImportTag := row (.Tag 5#u32)
def SectionTypes := written fun out => types out
  (Array.make 1#usize [(.from [96#u8,0#u8,0#u8] (by scalar_tac) : alloc.vec.Vec Std.U8)]).to_slice
def SectionImports := row (.Function 6#u32)
def SectionIndices := written fun out => indices (it Std.U32) out 2#u32 indexes
def SectionTables := written fun out => tables out (Array.make 1#usize [table]).to_slice
def SectionMemory := written fun out => memory out limits
def SectionTags := written fun out => tags (it Std.U32) out 2#u32 indexes
def SectionGlobal := written fun out => global out 127#u32 offset
def SectionGlobals := written fun out => globals (it _) out 1#u32 (rows 1#usize [(127#u32,offset)])
def Initializer := written fun out => initializer (it _) out
  (Array.make 6#usize [1#u8,2#u8,3#u8,4#u8,5#u8,6#u8]).to_slice
  (rows 2#usize [⟨1#usize,3#usize,false,64#u32⟩,⟨4#usize,5#usize,true,64#u32⟩])
def GlobalValue := written fun out => global_value out 3#u32
def SectionExports := written fun out => exports (it _) out 1#u32 (rows 1#usize [(toStr "a",3#u8,7#u32)])
def ElementsTable := written fun out => table_functions (it Std.U32) out 1#u32 offset 2#u32 indexes
def ElementsDeclared := written fun out => declared_functions out 2#u32
def DylinkSizes := written fun out => dylink.sizes out 1#u32 2#u32 3#u32
def DylinkNames := written fun out => dylink.names (it _) out 5#u8 1#u32 (rows 1#usize [toStr "a"])
def DylinkExports := written fun out => dylink.exports (it _) out 1#u32 (rows 1#usize [(toStr "a",4#u32)])
def DylinkImports := written fun out => dylink.imports (it _) out 1#u32 (rows 1#usize [(toStr "a",toStr "b",4#u32)])

end WasmSectionCases
