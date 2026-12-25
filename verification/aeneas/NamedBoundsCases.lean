import LayoutSymbolRange

/-! The ends of sections that exist and of ones that do not. -/
open Aeneas Aeneas.Std Result
open bald_layout_symbol_range
namespace NamedBoundsCases

-- Which foreign types there are, and whether they have parameters, depends on the rest of the workspace.
set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- The table has its first section under every name, and an empty table has none. The
functions have no fixed order, so their types tell them apart. -/
instance : Calls Unit := by
  constructor
  all_goals first
    | exact fun _ _ _ _ _ _ m _ => ok (m.head?.map Prod.snd)
    | exact fun _ _ _ _ _ _ m _ => ok (!m.isEmpty)
    | exact fun _ x => ok x
    | exact fun _ _ stop _ => ok stop
    | (intros; exact fail .panic)

/-- Every table is empty, every number zero and every condition false. -/
macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none
  | exact alloc.vec.Vec.new _ | exact Slice.from [] (by simp) | exact "" | exact id | constructor!)

def letter : Slice Std.U8 := Slice.from [120#u8] (by scalar_tac)

/-- A section of 24 bytes at 4096, loaded from 512. -/
def ends (present : Bool) (gnu : Option (Std.U64 × Std.U64)) : Option (Nat × Nat) :=
  let output := { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with addr := 4096#u64, size := 24#u64, lma := 512#u64 }
  match (array_bounds (σ := Unit) (Slice.from [output] (by scalar_tac)) (if present then [(letter,0#u32)] else []) letter 7#u64 gnu).match with
  | .ok r => some (r.1.val,r.2.val)
  | _ => none

/-- A section that exists, one that does not, and one in GNU mode. -/
def NamedEnds : List (Option (Nat × Nat)) := [ends true none,ends false none,ends false (some (9#u64,8#u64))]

/-- A section with these flags, type and address, 16 bytes long. -/
def item (x : Std.U64 × Std.U32 × Std.U64) : bald_layout_merge_types.OutputSection (σ := Unit) :=
  { (by blank : bald_layout_merge_types.OutputSection (σ := Unit)) with flags := x.1, sh_type := x.2.1, addr := x.2.2, size := 16#u64 }

def image (l : List (Std.U64 × Std.U32 × Std.U64)) (small : l.length ≤ 8 := by decide) :
    Slice (bald_layout_merge_types.OutputSection (σ := Unit)) :=
  Slice.from (l.map item) (by simp; scalar_tac)

def result (r : Result (Option Std.Usize)) : Option (Option Nat) :=
  match r.match with
  | .ok r => some (r.map (·.val))
  | _ => none

/-- The addresses of an image in the order 3, 2, 1, 0. The section at 16 is a `.tbss`, and the one at 32 takes no memory. -/
def EdgeImage : Option (List Nat) :=
  match (edges.image (image [(2#u64,1#u32,0#u64),(1027#u64,8#u32,16#u64),(0#u64,1#u32,32#u64),(3#u64,8#u32,48#u64)])
      (Slice.from [3#u32,2#u32,1#u32,0#u32] (by scalar_tac))).match with
  | .ok v => some (v.val.map (·.addr.val))
  | _ => none

/-- The first run of code ends at 2. More code follows at 4. -/
def EdgeCode : Option (Option Nat) :=
  result (edges.last_code (image [(2#u64,1#u32,0#u64),(6#u64,1#u32,16#u64),(6#u64,1#u32,32#u64),(2#u64,1#u32,48#u64),(6#u64,1#u32,64#u64)]))

/-- Accept every section, as without a script. -/
def every : core.ops.function.Fn Unit (bald_layout_merge_types.OutputSection (σ := Unit)) Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok true }, call_mut := fun _ _ => ok (true,()) }
  call := fun _ _ => ok true

/-- Data at 0, RELRO at 32, and `.bss`. -/
def EdgeData : Option (Option Nat) :=
  result (edges.last_initialized every (image [(3#u64,1#u32,0#u64),(3#u64,1#u32,32#u64),(3#u64,8#u32,48#u64)]) (.X86_64,false) (32#u64,48#u64) ())

/-- The end of an image is a whole number of words. -/
def EdgeEnd : Option Nat :=
  match (end_value 13#u64 .X86_64 true).match with
  | .ok r => some r.val
  | _ => none

/-- Code up to 16, data up to 48 and an empty `.bss` with alignment 64, which follows both. -/
def EdgeStart : Option (List Nat) :=
  let bss := { item (3#u64,8#u32,0#u64) with size := 0#u64, align := 64#u64, rank := 9#u16 }
  match (edges.stocked (image [(6#u64,1#u32,0#u64),(3#u64,1#u32,32#u64)]) (some bss) (0#u64,0#u64)).match with
  | .ok (some e) => some [e.code.val,e.data.val,e.bss.val,e.image.val]
  | _ => none

/-- The same image. For a `.bss` with bytes in the file the given values stay, and otherwise the code ends at 16. -/
def EdgeTaken : List (Option Nat) := [1#u32,8#u32].map fun kind =>
  match (edges.proved (0#u64,0#u64,0#u64,0#u64) (image [(6#u64,1#u32,0#u64),(3#u64,1#u32,32#u64)]) (some (item (3#u64,kind,48#u64))) (0#u64,0#u64)).match with
  | .ok e => some e.1.val
  | _ => none

/-- The list of a link without a script. -/
def EdgePlaced : Option (List Nat) :=
  match (edges.placed (image [(2#u64,1#u32,0#u64),(3#u64,8#u32,48#u64)]) (Slice.from [1#u32,0#u32] (by scalar_tac)) false none).match with
  | .ok v => some (v.val.map (·.addr.val))
  | _ => none

end NamedBoundsCases
