import WasmGcWalk

/-! What the ordered walk marks in a small link. A function calls one in an archive member, which brings the member's constructor, its
`used` variable and its retained segment. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReachCases

/-- Nothing that an example reaches uses these types. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 := Unit
  type2 := Unit
  type3 _ _ _ := Unit
  type4 := Unit
  type5 _ _ _ _ := Unit
  type6 _ _ _ _ := Unit

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

/-- All errors are one value, and no example looks up a name. -/
instance calls : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ _ _ h := ok h
  function2 _ := fail .undef
  function3 _ := fail .undef
  function4 _ _ := fail .undef
  function5 _ _ _ := ok ()
  function6 _ _ _ := fail .undef
  function7 _ _ _ _ _ := fail .undef
  function8 _ _ _ _ _ _ := fail .undef
  function9 _ _ := fail .undef
  function10 _ _ _ := fail .undef

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def object : bald_wasm_object.object.Object := by any
def symbol : bald_wasm_object.object.Symbol := by any
def chunk : bald_wasm_object.object.Chunk := by any

abbrev Reloc := bald_wasm_object.object.Reloc

/-- A function that calls one it does not define, and uses a variable that names a tag. Another function is dead. Relocations for a type
and for the offset of a section are no references. -/
def main : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 0#u8 }, { symbol with kind := 0#u8, flags := 16#u32 }, { symbol with kind := 1#u8, flags := 2#u32 },
    { symbol with kind := 0#u8, index := 1#u32 }, { symbol with kind := 4#u8 }]
  relocations := .Wide (vec [⟨0#u8, 0#usize, 1#u32, 0#i64⟩, ⟨6#u8, 0#usize, 3#u32, 0#i64⟩, ⟨9#u8, 0#usize, 3#u32, 0#i64⟩,
    ⟨5#u8, 0#usize, 2#u32, 0#i64⟩, ⟨10#u8, 0#usize, 4#u32, 0#i64⟩])
  code := vec [{ chunk with relocs := ⟨0#usize, 4#usize⟩ }, chunk]
  data := vec [{ chunk with relocs := ⟨4#usize, 5#usize⟩ }] }

/-- A member with the function, a constructor, a `used` variable, a dead function and a retained segment that names another function. -/
def member : bald_wasm_object.object.Object := { object with
  lazy := true
  symbols := vec [{ symbol with kind := 0#u8 }, { symbol with kind := 0#u8, flags := 2#u32, index := 1#u32 },
    { symbol with kind := 1#u8, flags := 130#u32 }, { symbol with kind := 0#u8, index := 2#u32 }, { symbol with kind := 0#u8, index := 3#u32 }]
  relocations := .Wide (vec [⟨2#u8, 0#usize, 4#u32, 0#i64⟩])
  constructors := vec [(0#u32, 1#usize)]
  code := vec [chunk, chunk, chunk, chunk]
  data := vec [chunk, { chunk with retain := true, relocs := ⟨0#usize, 1#usize⟩ }] }

def objects : Slice bald_wasm_object.object.Object := slice [main, member]

/-- The call goes to the member. -/
def target (r : Std.Usize × Std.Usize) : Std.Usize × Std.Usize := if r = (0#usize, 1#usize) then (1#usize, 0#usize) else r

def resolve : core.ops.function.Fn Unit (Std.Usize × Std.Usize) (Std.Usize × Std.Usize) :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (target r) }, call_mut := fun _ r => ok (target r, ()) }, call := fun _ r => ok (target r) }

def kept : core.ops.function.Fn Unit Str (Option (Std.Usize × Std.Usize)) :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok none }, call_mut := fun _ _ => ok (none, ()) }, call := fun _ _ => ok none }

def bits (rows : List (Std.Usize × Std.Usize)) (words : List Std.U64) (h : rows.length ≤ Std.Usize.max := by simp; scalar_tac)
    (h' : words.length ≤ Std.Usize.max := by simp; scalar_tac) : bald_wasm_values.reachable.Reachable := .Bits (vec rows h) (vec words h') 0#usize

/-- Nothing is live but the symbols in `main` and `member`. -/
def marks (main member : Std.U64) : reach.Marks := {
  symbols := bits [(0#usize, 5#usize), (1#usize, 5#usize)] [main, member]
  code := bits [(0#usize, 2#usize), (1#usize, 4#usize)] [0#u64, 0#u64]
  data := bits [(0#usize, 1#usize), (1#usize, 2#usize)] [0#u64, 0#u64]
  globals := ⟨[], false⟩
  tags := ⟨[], false⟩ }

def pending : Slice Std.Usize := slice [1#usize]
def queue : alloc.vec.Vec (Std.Usize × Std.Usize) := vec [(0#usize, 0#usize)]

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def words : bald_wasm_values.reachable.Reachable → List Nat
  | .Bits _ w _ => w.val.map (·.val)
  | _ => []

/-- The marks of symbols, functions and segments as bits, then the tags and the members with their roots. -/
def walked : Option (List Nat × List Nat × List Nat × List (Nat × Nat) × List Bool) := get do
  let m ← reach.members (marks 0#u64 0#u64) objects pending
  let (r, _, m, members) ← reach.reach resolve kept queue (marks 0#u64 0#u64) m objects () ()
  match r with
  | .Ok _ => ok (words m.symbols, words m.code, words m.data, m.tags.entries.map fun e => (e.1.1.val, e.1.2.val), members.promoted.val)
  | .Err _ => fail .panic

/-- A relocation for a type or for the offset of a section keeps nothing. -/
def ReachNamed := walked.map (·.2.1)
/-- A tag that a segment names. -/
def ReachTag := walked.map (·.2.2.2.1)
/-- A segment that a function names. -/
def ReachSegment := walked.map (·.2.2.1)
/-- The definition of a live symbol. -/
def ReachDefined := walked.map (·.1)
/-- The constructor, the `used` variable and the retained segment of the member. -/
def ReachConstructor := walked.map (·.1)
def ReachUsed := walked.map (·.1)
def ReachRetained := walked.map (·.2.2.1)
def ReachPromoted := walked.map (·.2.2.2.2)
/-- The member waits until the walk reaches its function. -/
def ReachWaits := walked.map (·.2.2.2.2)
/-- It doesn't wait if that is live before. -/
def ReachBefore := (get (reach.members (marks 0#u64 1#u64) objects pending)).map (·.reached.val.map (·.val))
/-- Marking a bit twice. -/
def ReachTwice := (get do
  let (a, s) ← bald_wasm_values.reachable.Reachable.insert (marks 0#u64 0#u64).symbols (1#usize, 2#usize)
  let (b, s) ← bald_wasm_values.reachable.Reachable.insert s (1#usize, 2#usize)
  ok (a, b, words s) : Option (Bool × Bool × List Nat))

/-- A function whose group another file supplies. -/
def ReachDropped := get (bald_wasm_object.object.Object.discarded { object with
  comdats := vec [⟨symbol.name, .new _,true⟩]
  code := vec [{ chunk with discarded := true }] } { symbol with kind := 0#u8 })

/-- What runs for the member's constructor: if the member is live, if only its function stays, and if nothing does. -/
def ReachRuns := [(true, 0#u64), (false, 2#u64), (false, 0#u64)].map fun (live, code) =>
  (get (constructor.runs resolve kept objects (bits [(0#usize, 2#usize), (1#usize, 4#usize)] [0#u64, code]) (1#usize, 1#usize) live () ())).map Option.isSome

/-! ## Roots -/

/-- A file on the command line. Its first symbol has the export flag, the second is hidden, the third is plain, and the fourth lost its name to
the third. A COMDAT group drops the first of each kind of its definitions. -/
def eager : bald_wasm_object.object.Object := { object with
  symbols := vec [{ symbol with kind := 0#u8, flags := 32#u32 }, { symbol with kind := 0#u8, flags := 4#u32 }, { symbol with kind := 0#u8 },
    { symbol with kind := 0#u8, flags := 1#u32 }]
  relocations := .Wide (vec [⟨0#u8, 0#usize, 1#u32, 0#i64⟩])
  code := vec [{ chunk with discarded := true }, { chunk with relocs := ⟨0#usize, 1#usize⟩ }]
  data := vec [{ chunk with discarded := true }, chunk]
  defined_globals := vec [{ chunk with discarded := true }, chunk]
  global_refs := vec [.new _, .new _]
  discarded_tags := vec [true, false] }

/-- A member that only has a segment to keep. -/
def later : bald_wasm_object.object.Object := { object with
  lazy := true
  data := vec [{ chunk with retain := true }] }

def names : roots.Names Unit where
  resolve _ r := ok (if r = (0#usize, 3#usize) then (0#usize, 2#usize) else r)
  original _ _ := ok none
  internal _ _ _ := ok false
  suppressed _ _ := ok false
  stays _ _ _ := ok false
  unwrapped _ _ _ := ok false

/-- The queue and the exports, by the number of the symbol. -/
def asked (policy : roots.Policy) : Option (List Nat × List (Nat × Nat)) := get do
  let (out, q) ← roots.symbols names (.new _) () policy (slice [eager]) (slice [true])
  ok (q.val.map fun r => r.2.val, out.val.map fun e => (e.1.2.val, e.2.2.val))

/-- A symbol with the export flag. -/
def RootFlagged := asked ⟨true, false, false⟩
/-- The option for shared names leaves out the hidden one. -/
def RootVisible := asked ⟨true, false, true⟩
/-- The symbol without its name leads to the one that has it. -/
def RootQueued := (asked ⟨true, true, false⟩).map (·.1)
def RootListed := (asked ⟨true, true, false⟩).map (·.2)
def RootDefined := (asked ⟨true, true, false⟩).map (·.2)

def none_ : reach.Marks := {
  symbols := bits [(0#usize, 4#usize), (1#usize, 0#usize)] [0#u64]
  code := bits [(0#usize, 2#usize), (1#usize, 0#usize)] [0#u64]
  data := bits [(0#usize, 2#usize), (1#usize, 1#usize)] [0#u64, 0#u64]
  globals := ⟨[], false⟩
  tags := ⟨[], false⟩ }

def every : core.ops.function.Fn Unit Str Bool :=
  { FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok true }, call_mut := fun _ _ => ok (true, ()) }, call := fun _ _ => ok true }

/-- The members that wait, and the marks. -/
def begun (gc : Bool) : Option (List Nat × reach.Marks) := get do
  let (r, _, m) ← roots.files kept every (.new _) none_ gc (slice [eager, later]) (slice [true, true]) () ()
  match r with
  | .Ok pending => ok (pending.val.map (·.val), m)
  | .Err _ => fail .panic

/-- The member waits under `--gc-sections`, but not a file on the command line. -/
def RootWaits := (begun true).map (·.1)
def RootNothing := (begun true).map (·.1)
def RootEager := (begun false).map (·.1)
/-- Without it, all of a file is marked that no group drops. -/
def WholeCode := (begun false).map fun x => words x.2.code
def WholeData := (begun false).map fun x => words x.2.data
def WholeGlobals := (begun false).map fun x => x.2.globals.entries.map fun e => (e.1.1.val, e.1.2.val)
def WholeTags := (begun false).map fun x => x.2.tags.entries.map fun e => (e.1.1.val, e.1.2.val)

/-! ## Parallel workers -/

/-- What one worker has marked, how many jobs it may still start, and the batches of those that it did. -/
structure Board where
  symbols : List (Std.Usize × Std.Usize) := []
  code : List (Std.Usize × Std.Usize) := []
  data : List (Std.Usize × Std.Usize) := []
  globals : List (Std.Usize × Std.Usize) := []
  tags : List (Std.Usize × Std.Usize) := []
  jobs : Nat := 0
  sent : List (List (Std.Usize × Std.Usize)) := []

open bald_wasm_reachability in
def board : worker.Shared Board where
  resolve _ r := ok (target r)
  symbol b r := ok (!decide (r ∈ b.symbols), { b with symbols := r :: b.symbols })
  code b r := ok (!decide (r ∈ b.code), { b with code := r :: b.code })
  data b r := ok (!decide (r ∈ b.data), { b with data := r :: b.data })
  global b r := ok (!decide (r ∈ b.globals), { b with globals := r :: b.globals })
  tag b r := ok (!decide (r ∈ b.tags), { b with tags := r :: b.tags })
  failed _ := ok false
  split b := ok (decide (b.jobs ≠ 0), { b with jobs := b.jobs-1 })
  spawn b batch := ok { b with sent := batch.val :: b.sent }

def plain (l : List (Std.Usize × Std.Usize)) : List (Nat × Nat) := l.map fun r => (r.1.val, r.2.val)

/-- Whether the worker succeeds, and what it has at the end. -/
def shared (jobs : Nat) : Option (Bool × Board) :=
  get (bald_wasm_reachability.worker.work board { jobs } objects (vec [(0#usize, 0#usize)]))

/-- The worker follows the same relocations as the ordered walk. -/
def ShareNamed := (shared 0).map fun x => plain x.2.symbols
/-- A symbol that this worker marks first is on its list, or on that of another job. -/
def ShareFirst := (shared 0).map fun x => plain x.2.code
def ShareFound := (shared 0).map fun x => plain x.2.code
def ShareCode := (shared 0).map fun x => plain x.2.symbols
/-- Only data that names nothing is left off the list. -/
def ShareLiteral := (shared 0).map fun x => plain x.2.tags
def ShareEnd := (shared 0).map fun x => plain x.2.tags
/-- Half of the list goes to another job. -/
def ShareSpawn := (shared 1).map fun x => x.2.sent.map plain
def ShareFailed := (shared 0).map (·.1)
/-- Every symbol of the queue. -/
def ShareSeed := (get (bald_wasm_reachability.worker.seed board {} objects (slice [(0#usize, 0#usize), (0#usize, 1#usize)]))).map fun x => plain x.1.val

end WasmReachCases
