import WasmImageCode

/-! A code section of three functions, whose bodies stand for themselves. -/
open Aeneas Aeneas.Std Result bald_wasm_image_code
namespace WasmBodyCases

/-- A patcher is a list of bodies, and a source is one of them. -/
instance types : Foreign Unit where
  type0 := Unit
  type1 := List (Slice Std.U8)
  type2 := Slice Std.U8
  type3 := Unit

instance calls : Calls Unit where
  function0 _ v := ok (alloc.vec.Vec.len v)
  function1 _ _ _ _ := ok ()
  function2 n := ok n
  function3 s _ := ok s
  function4 s := ok s.len
  -- Writing leaves the body itself.
  function5 s _ _ := ok (.Ok (), s)
  function6 l _ i := let bodies : List (Slice Std.U8) := l; match bodies[i.val]? with | some s => ok s | none => fail .panic
  function7 _ := ok 4#usize
  function8 _ _ s := ok (.Err (), s)
  function9 _ _ := ok false
  function10 _ := ok ⟨.new _⟩
  function11 _ _ _ _ := ok none

/-- For the lengths of the lists below. -/
macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

abbrev functions : List (Std.Usize × Std.Usize) := [(0#usize, 0#usize), (0#usize, 1#usize), (0#usize, 2#usize)]
def sources : List (Slice Std.U8) := [slice [0#u8, 11#u8], slice [0#u8, 1#u8, 11#u8], slice [0#u8, 11#u8]]
def offsets : bald_wasm_compress.compress.locations.Locations := .Simple ⟨slice [0#usize, 3#usize], vec [5#u32, 12#u32, 16#u32]⟩

/-- One body of the linker's, one of the inputs, a trap, two more of the inputs and a wrapper. -/
def input : Input where
  code_offset := 18#u32
  function_count := 6#u32
  functions := slice functions
  code_offsets := offsets
  passive_ids := []
  element_ids := []
  pool := some ()
  passive_data := vec []
  patcher := sources
  code_prefix := slice [2#u8, 0#u8, 11#u8]
  code_middle := slice [3#u8, 0#u8, 0#u8, 11#u8]
  signature_prefix := 1#usize
  code_tail := slice [2#u8, 1#u8, 11#u8]
  compressed := false
  compressed_bodies := slice []
  output_data_count := 0#u32
  output_segments := slice []

def native : Native := { patcher := sources, code_offsets := offsets, passive_ids := [], element_ids := [], padded := ⟨.new _⟩, base := 0#usize }

def get {α β : Type} (r : Result α) (f : α → β) : Option β :=
  match r.match with
  | .ok x => some (f x)
  | _ => none

/-- After one byte of the output. -/
def emitted : Option (Option (List Nat)) := get (emit .alone input (vec [9#u8]) (vec [])) fun
  | (.Ok _, out, _) => some (out.val.map (·.val))
  | (.Err _, _) => none

/-- The same with finished bodies, as `--compress-relocations` has them. -/
def finished : Option (Option (List Nat)) :=
  let bodies := { input with compressed := true, compressed_bodies := slice [vec [0#u8, 11#u8], vec [0#u8, 1#u8, 11#u8], vec [0#u8, 11#u8]] }
  get (emit .alone bodies (vec [9#u8]) (vec [])) fun
    | (.Ok _, out, _) => some (out.val.map (·.val))
    | (.Err _, _) => none

/-- The last two functions, each by its own worker. -/
def shared : Option (Option (List Nat)) := get (bodies.share Native.Insts.Bald_wasm_image_codeBodiesBodies .alone native (slice (functions.drop 1)) 11#usize (vec (.replicate 18 0#u8)) 2#usize) fun
  | .Ok out => some (out.val.map (·.val))
  | .Err _ => none

/-- No functions, but room for a byte. -/
def nothing : Option Bool := get (bodies.code_bodies Native.Insts.Bald_wasm_image_codeBodiesBodies .alone (vec []) (slice []) 1#usize native none) fun
  | (.Ok _, _) => true
  | (.Err _, _) => false

def BodyId := emitted
def BodyTail := emitted
def BodyEnd := emitted
def BodyStart := shared
def BodyNothing := nothing
def BodyRest := finished

end WasmBodyCases
