import PeSectionGc

/-! What the walk does in small examples: a worker with a section that leads to many, a section with one relocation of each kind, and an object
with one root under each name of the linker. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
namespace PeWalkCases

abbrev Ref := bald_pe_write_types.InputSectionRef

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := .from l h

def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def ref (o n : Nat) : Ref := ⟨number o, number n⟩

/-! ## A worker -/

/-- Section 0 leads to 40 others. The worker writes down what it expands and what it leaves to others. -/
def worker : walk.Worker (List Nat × List (List Nat)) where
  expand t s stack :=
    let new := if s.section.val = 0 then (List.range 40).map fun n => ref 0 (n + 1) else []
    if h : (stack.val ++ new).length ≤ Std.Usize.max then ok ((t.1 ++ [s.section.val], t.2), .from _ h) else fail .panic
  spawn t work := ok (t.1, t.2 ++ [work.val.map (·.section.val)])

def visited := get (walk.visit worker ([], []) (alloc.vec.Vec.from [ref 0 0] (by simp; scalar_tac)))

/-- How many sections the worker expands, and how many it leaves to others. -/
def PeVisitGives := visited.map fun t => (t.1.length, t.2.map List.length)

/-! ## A section -/

/-- An object is its symbols here, and nothing else of it matters. -/
instance types : Foreign Unit where
  type0 := List bald_coff_types.Symbol
  type1 := Unit
  type2 := Nat
  type3 := Unit
  type4 _ := Unit

/-- The name of a symbol is its value, and leads to that section of object 1. -/
instance calls : Calls Unit where
  function0 _ s := ok (slice [⟨BitVec.ofNat 8 s.value.val⟩])
  function1 _ i := ok (if i.val = 1 then slice [46#u8, 116#u8, 108#u8, 115#u8] else slice [46#u8, 105#u8])
  function2 _ _ := ok false
  function3 key _ := ok (slice [⟨BitVec.ofNat 8 key⟩])
  function4 _ n := ok (n.val.head?.map fun b => ref 1 b.val)
  function5 (object : List bald_coff_types.Symbol) i := ok object[i.val]?
  function6 _ id _ _ := ok (some (ref 2 id.val))

def symbol (value place class_ : Nat) : bald_coff_types.Symbol :=
  ⟨.repeat _ 0#u8, 0#u32, number value, ⟨BitVec.ofNat 32 place⟩, 0#u16, ⟨BitVec.ofNat 8 class_⟩, 0#u8⟩

/-- A static symbol in section 1, an external one, a static one without a section, a static one in a copy that lost, whose group is led by
the name 7, and one with an ID. -/
def object : bald_coff.CoffObject (σ := Unit) := [symbol 0 2 3, symbol 5 0 2, symbol 6 0 3, symbol 0 3 3, symbol 0 0 2]

def none32 : Std.U32 := number (2^32 - 1)

def graph : walk.Graph (σ := Unit) where
  objects := slice [object]
  kept := slice [vec [true, true, false, true, true]]
  roles := slice [vec [none, none, some (.Leader (7 : Nat) ()), some (.Associative (number 0)), some (.LocalOnlyAssociative (number 0))]]
  bindings := {
    definitions := ()
    weak := ⟨[]⟩
    alternate := ⟨[]⟩
    imports := ⟨[]⟩
    symbol_ids := vec [some (slice [none32, none32, none32, none32, number 9])]
    ends := () }

/-- The marks of a single thread: what is reached, which names are asked for, and which symbols are referred to. -/
structure Marks where
  reached : List (Nat × Nat) := []
  names : List (Bool × Nat) := []
  noted : List Nat := []

def marks : walk.Marks Marks where
  reach m s := let p := (s.object.val, s.section.val); ok (!m.reached.contains p, { m with reached := if m.reached.contains p then m.reached else m.reached ++ [p] })
  «name» m i := ok (!m.names.contains (true, i.val), { m with names := m.names ++ [(true, i.val)] })
  symbol m i := ok (!m.names.contains (false, i.val), { m with names := m.names ++ [(false, i.val)] })
  note m i := ok { m with noted := m.noted ++ [i.val] }
  note_loose m := ok m

/-- Numbers from a list. -/
def numbers : core.iter.traits.iterator.Iterator (List Std.Usize) Std.Usize where
  next l := ok (l.head?, l.tail)

def expanded := get do
  let (r, m, stack) ← walk.Graph.expand numbers marks graph (ref 0 0) [0#usize, 1#usize, 2#usize, 3#usize, 4#usize]
    (slice [(number 0, number 3), (number 0, number 4), (number 1, number 5)]) {} (vec [])
  match r with
  | .Ok _ => ok (m, stack)
  | .Err _ => fail .panic

/-- What section 0 leads to: a section of its own object, three by their names, the group of the copy that lost, and those that go with it. -/
def PeWalkReached := expanded.map (·.1.reached)
/-- Those that go with it come last. -/
def PeWalkChildren := expanded.map (·.1.reached.drop 5)
/-- The search for the first of them. -/
def PeWalkFirst := expanded.map (·.1.reached.length)
/-- All of them are queued. -/
def PeWalkQueued := expanded.map fun t => t.2.val.map fun s => (s.object.val, s.section.val)
/-- All of its symbols are referred to. -/
def PeWalkNoted := expanded.map (·.1.noted)
/-- The names that it asks for, one of them by its ID. -/
def PeWalkNamed := expanded.map (·.1.names)

def rows := get (walk.children (slice [true, true, false, true, true])
  (slice [none, some (.Associative (number 3)), some (.Associative (number 0)), some (.Leader (7 : Nat) ()), some (.LocalOnlyAssociative (number 0))] :
    Slice (Option (bald_pe_comdat.Comdat (σ := Unit)))))

/-- The sections that go with others, by those. -/
def PeWalkRows := rows.map fun v => v.val.map fun p => (p.1.val, p.2.val)

/-! ## The start -/

/-- A closure that is never true. -/
def never : core.ops.function.Fn Unit Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok false }, call_mut := fun _ _ => ok (false, ()) }
  call _ _ := ok false

/-- Section 0 is in no group, section 1 has the name `.tls`, and selection did not keep section 2. -/
def begun (gnu : Option Bool) := get (start.sections never 0#usize object (slice [true, true, false, true])
  (slice [none, some (.Leader (7 : Nat) ()), none, some (.Associative (number 0))] : Slice (Option (bald_pe_comdat.Comdat (σ := Unit)))) gnu ())

/-- What stays without a reference under the names of LLD. -/
def PeStartKept := (begun none).map fun v => v.val.map (·.section.val)
def PeStartRole := PeStartKept
/-- The same for GNU ld. -/
def PeStartName := (begun (some false)).map fun v => v.val.map (·.section.val)

/-- How long the names are that every link asks for on i386. -/
def PeStartFixed := (get (start.fixed (slice [7#u8]) true)).map fun a => a.val.map (·.val.length)

def texts : core.iter.traits.iterator.Iterator (List (Slice Std.U8)) (Slice Std.U8) where
  next l := ok (l.head?, l.tail)

/-- It writes down what it reaches. -/
def reach : core.ops.function.FnMut (List Nat) Ref Bool where
  FnOnceInst := { call_once := fun _ _ => ok true }
  call_mut seen r := ok (!seen.contains r.section.val, r.section.val :: seen)

/-- Two names, the first of them twice, and one that leads nowhere. -/
def PeStartQueue := (get (start.queue texts reach [slice [5#u8], slice [6#u8], slice [], slice [5#u8]] graph.bindings [9]
  (vec [ref 0 9]))).map fun v => v.val.map (·.section.val)

/-- `.jcr`, `.CRT$XIU` and `.text`. -/
def named := [slice [46#u8, 106#u8, 99#u8, 114#u8], slice [46#u8, 67#u8, 82#u8, 84#u8, 36#u8, 88#u8, 73#u8, 85#u8],
  slice [46#u8, 116#u8, 101#u8, 120#u8, 116#u8]].map fun n => get (bald_pe_gnu_reach.keep.section n false)
def PeKeepWhole := named
def PeKeepBegins := named

end PeWalkCases

