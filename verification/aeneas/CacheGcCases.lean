import CacheGcCodec

/-! The tables of a small blob, one after the other. -/
open Aeneas Aeneas.Std Result bald_cache_gc_codec
namespace CacheGcCases

def got {α : Type} (r : Result α) : Option α := match r.match with | .ok x => some x | _ => none
def blob : Slice Std.U8 := .from [0#u8,1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,9#u8] (by simp; scalar_tac)

/-- Two items of four bytes from 1 on, and where the next table starts. -/
def GcTable := got do
  let (t,next) ← table blob 1#usize 2#usize 4#usize
  ok (t.map (·.val.map (·.val)),next.val)
end CacheGcCases
