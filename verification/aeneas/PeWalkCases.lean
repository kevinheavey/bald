import PeSectionGc

/-! What the walk does in small examples: a worker with a section that leads to many, and a section with one relocation of each kind. -/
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
  function1 _ _ := ok false
  function2 key _ := ok (slice [⟨BitVec.ofNat 8 key⟩])
  function3 _ n := ok (n.val.head?.map fun b => ref 1 b.val)
  function4 (object : List bald_coff_types.Symbol) i := ok object[i.val]?
  function5 _ id _ _ := ok (some (ref 2 id.val))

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

end PeWalkCases

