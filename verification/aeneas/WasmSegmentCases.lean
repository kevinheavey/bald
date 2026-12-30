import WasmImageData

/-! Two segments of one object with a gap between them, a common symbol and a pool of strings. -/
open Aeneas Aeneas.Std Result bald_wasm_image_data
namespace WasmSegmentCases

/-- Nothing that an example reaches uses most of these types. The pools are a list. -/
instance types : Foreign Unit where
  type0 := Unit
  type1 _ _ := Unit
  type2 _ := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 _ _ _ := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 _ := Unit
  type18 := Unit
  type19 := Unit
  type20 := Unit
  type21 := Unit
  type22 := Unit
  type23 := List bald_wasm_image_data.bald_wasm_strings.strings.Pool
  type24 := Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

/-- All segments are `.data`, and the patcher writes a seven. -/
instance calls : Calls Unit where
  function0 _ := ok (slice [])
  function1 _ _ := ok true
  function2 _ _ _ _ := ok ()
  function3 _ _ _ _ offsets := ok (.Ok (vec [7#u8]), offsets)
  function4 _ _ _ := ok (toStr ".data")
  function5 l := ok (.from (l.take 1) (by have := l.length_take_le 1; scalar_tac))
  function6 _ _ := ok (some 0#usize)

def object : bald_wasm_image_data.bald_wasm_object.object.Object := by any
def chunk : bald_wasm_image_data.bald_wasm_object.object.Chunk := by any
def patcher : bald_wasm_image_data.bald_wasm_patch.Patcher := by any

/-- Bytes 1 and 2 at 8, a patched one at 13, and strings that are in the pool. -/
def file : bald_wasm_image_data.bald_wasm_object.object.Object := { object with
  data := vec [{ chunk with bytes := slice [1#u8, 2#u8] }, { chunk with bytes := slice [0#u8], relocs := ⟨0#usize, 1#usize⟩ }, { chunk with bytes := slice [5#u8] }]
  data_strings := vec [false, false, true] }

def input : Input where
  patcher := { patcher with
    inputs := ⟨vec [file], slice [vec []], vec [true]⟩
    data_addrs := ⟨slice [0#usize, 3#usize], vec [some 8#u64, some 13#u64, some 20#u64]⟩ }
  strings := [⟨"", vec [9#u8, 0#u8], some 20#u64⟩]
  data := slice [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize)]
  names := ()
  code_offsets := .Simple (by any)
  commons := 1#usize
  zero_fill := true

/-- The address, size and bytes of each output segment. The common symbol, two bytes at 16, has none. -/
def joined : Option (Option (List (Nat × Nat × List Nat))) :=
  match (join (core.iter.traits.iterator.IteratorVecIntoIter (Std.U64 × Std.U64)) input (vec [(16#u64, 2#u64)])).match with
  | .ok (.Ok (os, _)) => some (some (os.val.map fun o => (o.runtime.address.val, o.runtime.size.val, match o.bytes with
      | .Borrowed b => b.val.map (·.val)
      | .Owned b => b.val.map (·.val))))
  | .ok (.Err _) => some none
  | _ => none

/-- Whether two zeros are stored if they may not be left out, as for an imported memory. -/
def SegmentZeros : Option (List Bool) :=
  match (pending.append (alloc.vec.Vec.new _) (toStr ".bss") 16#u64 (.Borrowed (slice [0#u8, 0#u8])) false false).match with
  | .ok (.Ok (), os) => some (os.val.map (·.runtime.index.isSome))
  | _ => none

/-- The sizes of what a thread-local and other data after it become. -/
def SegmentLocal : Option (List Nat) :=
  match (do
    let (_, os) ← pending.append (alloc.vec.Vec.new _) (toStr ".data") 16#u64 (.Borrowed (slice [1#u8, 2#u8])) true false
    pending.append os (toStr ".data") 18#u64 (.Borrowed (slice [3#u8])) false false).match with
  | .ok (.Ok (), os) => some (os.val.map (·.runtime.size.val))
  | _ => none

/-- Four segments, of which the first is left out and only the third has thread-locals. -/
def numbers (only_tls : Bool) : Option (List (Option Nat) × Nat) :=
  let one (stored tls : Bool) : bald_wasm_image_data.bald_wasm_segments.segments.Output := ⟨"",⟨if stored then some 9#u32 else none,0#u64,0#u32,tls⟩,.Borrowed (slice [])⟩
  match (number (slice [one false false,one true false,one true true,one true false]) 5#u32 only_tls).match with
  | .ok (n,os) => some (os.val.map (·.runtime.index.map (·.val)),n.val)
  | _ => none

def SegmentNumbers := numbers false
def SegmentTemplates := numbers true
def SegmentGap := joined
def SegmentKind := joined
def DataPooled := joined
def DataCommon := joined
def DataPool := joined

end WasmSegmentCases
