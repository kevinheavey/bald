import InputCacheLookup

/-! An entry of a cache against an object, and names at the end of a string table. -/
open Aeneas Aeneas.Std Result bald_input_cache_lookup
namespace CacheLookupCases

instance : Foreign Unit := ⟨fun _ => Unit,fun _ _ => Unit,Unit⟩

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def none_ {α : Type} : Slice α := .from [] (by simp)

def entry (stamp : Std.U32) : bald_input_cache_format.EntryView (σ := Unit) :=
  ⟨0#u32,0#u32,1#u64,2#u64,stamp,4#u32,5#u32,6#u64,7#u64,⟨none_,none_,none_⟩,0#u32,(),none_,none_,none_,(),0#usize,0#usize,0#usize,()⟩
def stamp (s : Std.U32) := got (belongs (entry s) ⟨false,toStr "a",2#u64,3#u32⟩ ⟨1#u64,4#usize,5#usize,6#u64,7#u64⟩)
/-- The same file, and one with another stamp. -/
def LookupStamp := (stamp 3#u32,stamp 4#u32)

def itself : core.ops.function.Fn Unit Std.U32 Std.U32 := ⟨⟨⟨fun _ x => ok x⟩,fun _ x => ok (x,())⟩,fun _ x => ok x⟩
def names (size : Std.Usize) := got (names_in_bounds itself (.from [{len := 2#u32, flags := 0#u32, h := 0#u64, c := 0#u64}] (by simp; scalar_tac)) (.from [1#u32] (by simp; scalar_tac)) () size)
/-- A name of two bytes at 1. A byte has to follow it. -/
def LookupNames := (names 4#usize,names 3#usize)

end CacheLookupCases
