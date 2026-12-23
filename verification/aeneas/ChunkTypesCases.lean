import LayoutBinChunks

/-! Runs named `a`, and the types that they get. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_chunks
namespace ChunkTypesCases

private def text (n : Nat) : Slice Std.U8 := .from (List.replicate (min n 3) 97#u8) (by simp; scalar_tac)

private def chunk (n : Nat) (t : Std.U32) : Chunk := ⟨text n,none,2#u64,0#u64,t,0#u64,1#u64,none⟩

private def look (lld : Bool) : lookup.ChunkLookup := ⟨lld,false,none⟩

/-- The type of a run of type `a` after a section of type `b`. -/
def ChunkMerge : Option (List Nat) :=
  match (do
    let x ← (look true).merge_type (chunk 1 1#u32) ⟨text 1,8#u32⟩
    let y ← (look true).merge_type (chunk 1 8#u32) ⟨text 1,14#u32⟩
    let z ← (look false).merge_type (chunk 1 8#u32) ⟨text 1,14#u32⟩
    ok [x.sh_type.val,y.sh_type.val,z.sh_type.val]).match with
  | .ok ts => some ts
  | _ => none

/-- Which run an array joins after a longer name, a note and a run of ordinary data. -/
def ChunkFound : Option (Option Nat) :=
  let chunks : Slice Chunk := .from [chunk 2 1#u32,chunk 1 7#u32,chunk 1 1#u32,chunk 1 14#u32] (by simp; scalar_tac)
  match ((look true).first_match chunks (text 1) 14#u32 none 2#u64).match with
  | .ok r => some (r.map (·.val))
  | _ => none

/-- The type of a note among the legacy constructors, which become an array only if they hold data. -/
def ChunkFolded : Option Nat :=
  let key : Slice Std.U8 := .from [46#u8,105#u8,110#u8,105#u8,116#u8,95#u8,97#u8,114#u8,114#u8,97#u8,121#u8] (by simp; scalar_tac)
  let input : Slice Std.U8 := .from [46#u8,99#u8,116#u8,111#u8,114#u8,115#u8] (by simp; scalar_tac)
  match (bald_layout_bin_names.FoldedSection.classify (T2 := Unit) ⟨fun _ _ => ok input⟩ key () 7#u32 true).match with
  | .ok s => some s.sh_type.val
  | _ => none

/-- An offset past 4 GiB, written to the class table and read back. -/
def ClassHigh : Option (Nat × Nat) :=
  match (do let p ← PackedClass.new (.Normal 7#u32 6442450945#u64); p.get).match with
  | .ok (.Normal chunk rel) => some ((let c : Std.U32 := chunk; c.val),rel.val)
  | _ => none

private def run (size align : Std.U64) (latest : Option Std.U32) : Chunk :=
  ⟨text 1,none,2#u64,0#u64,1#u32,size,align,
    latest.bind fun n => if h : n.val ≠ 0 then some ⟨⟨n,by simpa using h⟩⟩ else none⟩

/-- The run after one aligned to 8, for sections aligned to 16 and 4: its size and alignment, if it is another one. -/
def RunStrict : List (Option (Nat × Option (Nat × Nat))) :=
  let runs : Slice Chunk := .from [run 32#u64 16#u64 (some 1#u32),run 5#u64 8#u64 none] (by simp; scalar_tac)
  [16#u64,4#u64].map fun align => match (choose_run runs 0#usize align).match with
    | .ok (i,new) => some (i.val,new.map fun c => (c.size.val,c.align.val))
    | _ => none

/-- The offset of 3 bytes aligned to 4 after 5 bytes, and the size of the run. -/
def RunRoom : Option (Option Nat × Nat) :=
  match (Chunk.reserve (run 5#u64 8#u64 none) 4#u64 3#u64).match with
  | .ok (r,c) => some ((match r with | .Ok o => some o.val | .Err _ => none),c.size.val)
  | _ => none

/-- The key of an input that rule `number - 1` placed, or no rule. -/
def key (number : Option bald_layout_bin_script.ContribRank) (t : Std.U32) : Option Nat :=
  match (lookup.rank_key (number.getD none) t 0#u64 true).match with
  | .ok k => some k.val
  | _ => none

def KeyRule := [key none 1#u32,key (some (some ⟨⟨1#u32,by decide⟩⟩)) 1#u32]
def KeyClass := [key none 7#u32,key (some (some ⟨⟨2147483648#u32,by decide⟩⟩)) 1#u32]

end ChunkTypesCases
