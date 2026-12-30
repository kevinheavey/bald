import WasmStrings

/-! `merge` on three inputs, with and without threads, and the pools of two groups with the addresses of some offsets. Here `lay_out` puts strings one after the other, and does not look for common ends. -/
open Aeneas Aeneas.Std Result bald_wasm_strings
namespace MergeStringCases

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

instance foreign : Foreign Unit where

def number (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

/-- Strings with a zero after each, and where they start. -/
def lay (names : List (Slice Std.U8)) : List Std.U8 × List Std.U64 :=
  names.foldl (init := ([], [])) fun (bytes, at_) n => (bytes ++ n.val ++ [0#u8], at_ ++ [number bytes.length])

/-- The hash of a string is its length, moved to where the shard comes from. So some strings have equal ones. -/
instance calls : Calls Unit where
  function0 s := ok (number (s.val.length*2^32))
  function1 _ names _ :=
    let (bytes, offsets) := lay names.val
    if h : bytes.length ≤ Std.Usize.max ∧ offsets.length ≤ Std.Usize.max then ok (.from bytes h.1, .from offsets h.2) else fail .panic
  function2 _ := ok (.Sparse [])

/-- `a`, `b` and `a`, nothing, then `b` and an empty one. -/
def inputs : Slice (Slice Std.U8) := slice [slice [97#u8, 0#u8, 98#u8, 0#u8, 97#u8, 0#u8], slice [], slice [98#u8, 0#u8, 0#u8]]

def merged (par : Option bald_par.Par) : Option (List Nat × List (List (Nat × Nat))) :=
  match (merge.merge par inputs).match with
  | .ok (bytes, offsets) => some (bytes.val.map (·.val), offsets.val.map fun rows => rows.val.map fun x => (x.1.val, x.2.val))
  | _ => none

/-- Each string is there once. With threads, the empty one comes first, as it is in an earlier shard. -/
def both := (merged none, merged (some default))

/-- One group with two segments, and one with a segment. Pools are placed at 100 and 200. The end of a segment has an address, and an offset after it has none. -/
def pooled : Option (List (List Nat) × List (Option Nat)) :=
  let groups : alloc.collections.btree.map.BTreeMap Str (alloc.vec.Vec ((Std.Usize × Std.Usize) × Slice Std.U8)) alloc.alloc.Global :=
    ⟨[(toStr "a", .from [((0#usize, 0#usize), slice [97#u8, 0#u8, 98#u8, 98#u8, 0#u8]), ((1#usize, 0#usize), slice [98#u8, 98#u8, 0#u8])] (by small)),
      (toStr "b", .from [((0#usize, 1#usize), slice [99#u8, 0#u8])] (by small))], true⟩
  match (strings.Strings.merge none groups).match with
  | .ok (.Ok s) =>
    let bases := s.pools.val.zipIdx.map fun (p, i) => { p with base := some (number (100*(i+1))) }
    if h : bases.length ≤ Std.Usize.max then
      let s := { s with pools := .from bases h }
      let ask := fun key offset => match (strings.Strings.address s key offset).match with | .ok x => x.map (·.val) | _ => some 0
      some (s.pools.val.map fun p => p.bytes.val.map (·.val), [ask (0#usize, 0#usize) 0#u64, ask (0#usize, 0#usize) 3#u64, ask (0#usize, 0#usize) 5#u64, ask (0#usize, 0#usize) 6#u64,
        ask (1#usize, 0#usize) 1#u64, ask (0#usize, 1#usize) 0#u64, ask (2#usize, 0#usize) 0#u64])
    else none
  | _ => none

/-- What each form of the index has for a segment and for another one, after 5 is stored for the first. -/
def indexed : List (Option (List (Option Nat))) :=
  [.Dense ⟨[[none, none], [none, none]]⟩, .Sparse []].map fun (index : strings.PieceIndex) =>
    match (strings.PieceIndex.insert index (0#usize, 1#usize) 5#usize).match with
    | .ok index => some ([(0#usize, 1#usize), (1#usize, 1#usize)].map fun key => match (strings.PieceIndex.get index key).match with | .ok x => x.map (·.val) | _ => none)
    | _ => none

def IndexDense := indexed
def IndexSparse := indexed
def PoolNumber := pooled
def PoolSize := pooled
def PoolOffset := pooled
def PoolRow := pooled
def StringFirst := both
def StringSame := both
def StringStart := both
def StringEnds := both

end MergeStringCases
