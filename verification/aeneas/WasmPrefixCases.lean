import WasmImagePrefix

/-! Sections on which each fault shows. -/
open Aeneas Aeneas.Std Result bald_wasm_image_prefix
namespace WasmPrefixCases

/-- Nothing here calls another function, or needs what these types hold. -/
instance : Foreign Unit := by constructor <;> (intros; exact Unit)
instance : Calls Unit := by constructor <;> (intros; exact fail .panic)

/-- The bytes of the output. -/
def written (m : Result (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8)) : Option (List Nat) :=
  match m.match with
  | .ok x => some (x.1.val.map (·.val))
  | _ => none

/-- A table for two functions. -/
def PrefixTables := written (write_tables (.from [⟨112#u32,false,2#u64,none⟩] (by simp; scalar_tac)) (.new _) (.new _))
/-- A memory of two pages. -/
def PrefixMemory := written (write_memory ⟨2#u64,.Unbounded,.Standard,false⟩ (.new _) (.new _))

def none_ {T : Type} : Slice T := .from [] (by simp)
def one {T : Type} (x : T) : Slice T := .from [x] (by simp; scalar_tac)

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

end WasmPrefixCases
