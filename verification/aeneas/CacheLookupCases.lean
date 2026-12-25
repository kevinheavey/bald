import InputCacheStore

/-! An entry of a cache against an object, names at the end of a string table, and a file that could still change. -/
open Aeneas Aeneas.Std Result bald_input_cache_store bald_input_cache_lookup
namespace CacheLookupCases

/-- An index holds at most one entry. -/
instance : Foreign Unit := ⟨fun _ => Unit,fun _ _ => Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => Unit,Unit,Unit,Option,Unit,Unit,Unit,Unit,fun _ => Unit,Unit⟩

/-- No flag is set, no recovery runs, each checksum fits, and an index gives its entry for any path. -/
instance : Calls Unit := ⟨fun _ _ => ok false,fun _ _ _ => ok (),fun _ => ok none,fun _ _ => ok true,fun _ index _ => ok index⟩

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

/-- A cache with one entry, for a file without symbols. -/
def cache : bald_input_cache_state.CacheRead (σ := Unit) :=
  let zeros := Std.Array.repeat 16#usize 0#u8
  let entry : bald_input_cache_format.EntryView (σ := Unit) :=
    ⟨0#u32,0#u32,1#u64,2#u64,3#u32,0#u32,0#u32,6#u64,7#u64,⟨none_,none_,none_⟩,0#u32,(),none_,none_,none_,(),0#usize,0#usize,0#usize,()⟩
  let loaded : bald_input_cache_format.Loaded (σ := Unit) :=
    ⟨none_,zeros,zeros,none,some entry,0#u32,0#u64,0#u64,(),0#u64,0#u64,0#u64,0#u64,0#u64,none,⟨none_,0#usize⟩,0#usize,⟨0#u64,0#u64,0#u64,0#u64⟩,0#u64,0#u32,0#u8,
      false,false,false⟩
  some { rollback := none, recording := (), configuration := ⟨(),(),some loaded,none,(),(),(),(),false,(),none⟩, status := ⟨(),(),(),(),(),(),(),(),(),(),(),()⟩ }
def answered (racy : Bool) :=
  (got (lookup itself cache ⟨racy,toStr "a",2#u64,3#u32⟩ 1#u64 (none_ : Slice Std.U32) 0#usize (6#u64,()) 7#u64)).map (·.isSome)
/-- A file that hasn't changed lately, and one that has. -/
def LookupRacy := (answered false,answered true)

end CacheLookupCases
