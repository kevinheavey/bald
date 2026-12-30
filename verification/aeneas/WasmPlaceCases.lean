import WasmMemoryLayout

/-! An object with two ordinary segments, two of strings that share a pool, and one that is marked as strings but isn't merged. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout
namespace WasmPlaceCases

/-- Nothing that the example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 _ := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 _ _ _ := Unit
  type8 := Unit
  type9 _ := Unit

/-- All errors are one value, and there is no saved plan. -/
instance calls : Calls Unit where
  function0 _ f := ok (.Ok (), f)
  function1 _ _ h := ok h
  function2 _ _ _ _ h := ok h
  function3 f n := f n
  function4 f n := do let a ← f n; ok (a, f)
  function5 _ _ := fail .undef
  function6 _ _ _ _ := ok ()
  function7 _ _ _ := ok ()
  function8 _ _ _ _ := ok ()
  function9 _ _ _ := ok none
  function10 _ := fail .undef
  function11 k _ := ok k
  function12 k _ := ok k
  function13 _ := ok ()
  function14 _ _ := ok none

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def object : bald_wasm_object.object.Object := by any
def chunk : bald_wasm_object.object.Chunk := by any

def bytes (n : Nat) (h : n ≤ Std.Usize.max := by scalar_tac) : Slice Std.U8 := slice (.replicate n 1#u8) (by simpa using h)

def file : bald_wasm_object.object.Object := { object with
  data := vec [{ chunk with bytes := bytes 5, alignment_and_flags := 2#u8 }, { chunk with bytes := bytes 3, alignment_and_flags := 3#u8 },
    { chunk with bytes := bytes 4 }, { chunk with bytes := bytes 4 }, { chunk with bytes := bytes 2, alignment_and_flags := 1#u8 }]
  data_strings := vec [false, false, true, true, true] }

def strings : bald_wasm_strings.strings.Strings where
  pools := vec [⟨"", vec (.replicate 8 1#u8) (by simp; scalar_tac), none⟩]
  index := .Sparse [((0#usize, 2#usize), 0#usize), ((0#usize, 3#usize), 1#usize)]
  pieces := vec [⟨0#usize, vec [(0#u64, 0#u64)], 4#u64⟩, ⟨0#usize, vec [(0#u64, 4#u64)], 4#u64⟩]

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

/-- The address of each segment, and the end of all of them. -/
def addresses : Option (List (Option Nat) × Nat) := do
  let (r, _) ← get (place.segments (slice [file]) (slice [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize), (0#usize, 3#usize), (0#usize, 4#usize)])
    (slice [0#usize, 2#usize, 5#usize]) strings none 1030#u64)
  match r with
  | .Ok p => return (p.addresses.flatten.map (·.map (·.val)), p.«end».val)
  | .Err _ => none

def PlaceAlign : Option (Option Nat) :=
  (get (AlignmentPower.align 3#u32 17#u64)).map fun r => match r with
    | .Ok x => some x.val
    | .Err _ => none
def PlaceSize := addresses
def PlaceSequence := addresses
def PlacePool := addresses
def PlaceEnd := addresses
def PlaceGap := addresses

/-- The last output segment is one of thread-locals, from a multiple of 16 on. -/
def PlaceThreads : Option (Option (Nat × Nat × Nat)) := do
  let o := { object with
    data := vec [{ chunk with bytes := bytes 5 }, { chunk with bytes := bytes 3, alignment_and_flags := 4#u8, tls := true }, { chunk with bytes := bytes 4, tls := true }]
    data_strings := vec [false, false, false] }
  let (r, _) ← get (place.segments (slice [o]) (slice [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize)]) (slice [0#usize, 1#usize, 3#usize]) strings none 1030#u64)
  match r with
  | .Ok p => return p.tls.map fun t => (t.1.val, t.2.1.val, t.2.2.val)
  | .Err _ => none

/-- Where the stack of 48 bytes is behind 1042 bytes of data, and the heap behind both and some room. -/
def edges : Option (Nat × Nat × Nat) :=
  match get (Stack.place 1042#u64 48#u64 false false) with
  | some (.Ok s) => match get (Stack.heap_base (T0 := Unit) ⟨fun _ _ => ok true⟩ s 1110#u64 false () 5000#u64) with
    | some (.Ok n) => some (s.bottom.val, s.top.val, n.val)
    | _ => none
  | _ => none
def EdgeStack := edges
def EdgeHeap := edges
def EdgeRoom := edges

/-- Where the flag is behind 9 bytes, and what comes next. -/
def PlaceFlag : Option (Nat × Nat) :=
  match get (reserve_flag 9#u64) with
  | some (.Ok flag, next) => some (flag.val, next.val)
  | _ => none

end WasmPlaceCases
