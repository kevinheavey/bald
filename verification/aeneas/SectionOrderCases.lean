import LayoutBuiltinOrder

/-! Orders of two sections. -/
open Aeneas Aeneas.Std Result
open bald_layout_builtin_order
open bald_layout_merge_types (OutputSection OutputSectionId)
namespace SectionOrderCases

private def word (s : String) : Slice Std.U8 :=
  let bytes := (s.toUTF8.toList.take 20).map fun b => UScalar.ofNatCore (ty := .U8) (b.toNat % 256) (Nat.mod_lt _ (by decide))
  if h : bytes.length ≤ Std.Usize.max then Slice.from bytes h else Slice.new _
private def script : List (Slice Std.U8) := [word ".comment",word ".debug"] ++ List.replicate 92 (word ".x")
private instance : Foreign Unit where
  function0 := ok (Array.make 94#usize script (by simp [script]))

private def part (word : Slice Std.U8) (flags : Std.U64) (rank : Std.U16) : OutputSection :=
  ⟨word,flags,1#u32,none,1#u64,0#u64,0#u64,0#u64,0#u64,0#u64,rank,0#u16,0#u8,true,0#u8,0#u8⟩

/-- LLD's order of a section without memory and `.text`. -/
def MemoryFirst : Option (List Nat) :=
  let word := (Array.make 1#usize [46#u8]).to_slice
  let parts := (Array.make 2#usize [part word 0#u64 100#u16,part word 6#u64 22#u16]).to_slice
  match (sort true parts (Array.make 2#usize [0#u32,1#u32]).to_slice none 62#u16).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

/-- GNU ld's order of `.eh_frame` and initialized thread-local data, which have the same rank. -/
def ThreadsLast : Option (List Nat) :=
  let frame := (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]).to_slice
  let data := (Array.make 6#usize [46#u8,116#u8,100#u8,97#u8,116#u8,97#u8]).to_slice
  let parts := (Array.make 2#usize [part frame 2#u64 29#u16,part data 1027#u64 29#u16]).to_slice
  match (sort false parts (Array.make 2#usize [1#u32,0#u32]).to_slice none 62#u16).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

/-- GNU ld's order of zero-filled memory and data in the file that have the same rank. -/
def TailsLast : Option (List Nat) :=
  let word := (Array.make 2#usize [46#u8,97#u8]).to_slice
  let parts := (Array.make 2#usize [part word 1027#u64 34#u16,{ part word 1027#u64 34#u16 with sh_type := 8#u32 }]).to_slice
  match (sort false parts (Array.make 2#usize [1#u32,0#u32]).to_slice none 62#u16).match with
  | .ok a => some (a.val.map (·.val))
  | _ => none

private def tie (s : String) : Option Nat := match (bald_gnu_default_order.nonalloc_tie (σ := Unit) (word s)).match with
  | .ok v => some v.val
  | _ => none

/-- The places of four names in a script that lists `.comment` first and `.debug` second. -/
def StatementPlaces : List (Option Nat) := [tie ".comment",tie ".debug",tie ".x",tie ".other"]

end SectionOrderCases
