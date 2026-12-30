import WasmImagePrefix

/-! Sections on which each fault shows. -/
open Aeneas Aeneas.Std Result bald_wasm_image_prefix
namespace WasmPrefixCases

/-- Nothing here needs what these types hold. -/
instance : Foreign Unit := by constructor <;> (intros; exact Unit)

def none_ {T : Type} : Slice T := .from [] (by simp)
def one {T : Type} (x : T) : Slice T := .from [x] (by simp; scalar_tac)
def two {T : Type} (x y : T) : Slice T := .from [x, y] (by simp; scalar_tac)

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)
def object : bald_wasm_object.object.Object := by any
def chunk : bald_wasm_object.object.Chunk := by any
def symbol : bald_wasm_object.object.Symbol := by any
/-- Two segments, a common symbol and one that is not. The second file isn't in the link. -/
def files : alloc.vec.Vec bald_wasm_object.object.Object := ⟨two
  { object with
    data := ⟨two { chunk with alignment_and_flags := 0#u8 } { chunk with alignment_and_flags := 133#u8 }⟩
    symbols := ⟨two { symbol with flags := 3#u32, alignment := 1#u32 } { symbol with flags := 2#u32, alignment := 9#u32 }⟩ }
  { object with symbols := ⟨one { symbol with flags := 3#u32, alignment := 7#u32 }⟩ }⟩
def used : Slice Bool := two true false

/-- A library with threads. -/
instance : Calls Unit := by constructor <;> (intros; first | exact ok true | exact ok files | exact ok used | exact fail .panic)

/-- The bytes of the output. -/
def written (m : Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match m.match with
  | .ok x => some (x.1.val.map (·.val))
  | _ => none

/-- A table for two functions. -/
def PrefixTables := written (write_tables (.from [⟨112#u32,false,2#u64,none⟩] (by simp; scalar_tac)) (.new _) (.new _))
/-- A memory of two pages. -/
def PrefixMemory := written (write_memory ⟨2#u64,.Unbounded,.Standard,false⟩ (.new _) (.new _))

/-- One global that is not one of the loader's bases. -/
def PrefixBases := written (Imports.write
  ⟨none,⟨2#u64,.Unbounded,.Standard,false⟩,none_,one ⟨toStr "a",toStr "b",127#u32⟩,none_,none_,none⟩ (.new _) (.new _))
/-- A function, then a tag. -/
def PrefixOrder := written (Imports.write
  ⟨none,⟨2#u64,.Unbounded,.Standard,false⟩,none_,none_,one (⟨toStr "a",toStr "b",0#u32⟩,3#u32),one (⟨toStr "a",toStr "c",0#u32⟩,4#u32),
    some (.from [(0#u8,0#u32),(1#u8,0#u32)] (by simp; scalar_tac))⟩ (.new _) (.new _))
/-- The dispatcher for constructors, and a function that clears memory. -/
def PrefixFunctions := written (Functions.write (σ := Unit)
  ⟨⟨some 0#u32,none,0#usize,1#u32,none,some ⟨1#u32,.ImportedBss⟩,none,none,2#u32⟩,none_,none_,none_,5#u32,2#u32,none_,none_⟩ (.new _) (.new _))
def PrefixTags := written (write_tags (σ := Unit) ⟨[],false⟩ none_ none_ (.new _) (.new _))

def library : Prefix := by any
def asked (m : Result Std.U32) : Option Nat := match m.match with
  | .ok a => some a.val
  | _ => none
/-- What `dylink.0` asks for: because of the common symbol, a segment, or the word that marks shared memory as filled. -/
def PrefixCommon := asked (dylink.alignment library)
def PrefixSegment := asked (dylink.alignment { library with data := one (0#usize, 1#usize) })
def PrefixFlag := asked (dylink.alignment { library with function_layout := { library.function_layout with initializer := some ⟨1#u32, .ImportedBss⟩ } })

end WasmPrefixCases
