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

/-- An object is its symbols here, and nothing else of it matters. A table of names is its lookup. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 _ := Unit
  type2 := List bald_coff_types.Symbol
  type3 := Unit
  type4 := Nat
  type5 := Unit
  type6 V := List Nat → Option V

/-- The name of a symbol is its value, a name with an ID leads to that section of object 2, and section 1 has the name `.tls`. Symbol 7
leads a copy that was replaced. -/
instance calls : Calls Unit where
  function0 _ s := ok (slice [⟨BitVec.ofNat 8 s.value.val⟩])
  function1 _ i := ok (if i.val = 1 then slice [46#u8, 116#u8, 108#u8, 115#u8] else slice [46#u8, 105#u8])
  function2 _ _ := ok false
  function3 key _ := ok (slice [⟨BitVec.ofNat 8 key⟩])
  function4 _ _ i := ok (i.val == 7)
  function5 _ m n := ok (m (n.val.map (·.val)))
  function6 d := ok d
  function7 _ _ _ _ _ := ok none
  function8 _ m n := ok (m (n.val.map (·.val))).isSome
  function9 (object : List bald_coff_types.Symbol) i := ok object[i.val]?
  function10 _ id _ _ := ok (some (ref 2 id.val))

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
    definitions := ⟨fun n => n.head?.map fun b => .Section (ref 1 b) 0#u32, vec [], none⟩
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

/-! ## Names -/

def byte (n : Nat) : Slice Std.U8 := slice [⟨BitVec.ofNat 8 n⟩]
def pointer (n : Nat) : Slice Std.U8 := slice [95#u8, 95#u8, 105#u8, 109#u8, 112#u8, 95#u8, ⟨BitVec.ofNat 8 n⟩]

/-- Name 1 is in section 5, name 2 in none, and name 3 is a number for one object and in section 6 for another. A weak one leads to 1 and an
alternate one to that. Names 6 and 7 lead to each other. Name 8 is code of a DLL, and 9 data of one. A long chain begins at 10. -/
def links : bald_pe_gc_bindings.Bindings (σ := Unit) where
  definitions := ⟨fun n => match n with
    | [1] => some (.Section (ref 1 5) 0#u32)
    | [2] => some .Common
    | [3] => some (.Alternatives 0#usize)
    | _ => none, vec [vec [.Absolute 7#u64, .Section (ref 1 6) 0#u32]], none⟩
  weak := ⟨[(byte 4, byte 1)]⟩
  alternate := ⟨[(byte 5, byte 4), (byte 6, byte 7), (byte 7, byte 6), (byte 8, byte 1), (byte 9, byte 3), (byte 30, byte 1)] ++
    (List.range 20).map fun n => (byte (n + 10), byte (n + 11))⟩
  imports := ⟨[(byte 8, true), (byte 9, false)]⟩
  symbol_ids := vec []
  ends := ()

def leads (n : Slice Std.U8) : Option (Option Nat) := (get (bald_pe_gc_bindings.Bindings.resolve links n)).map fun r => r.map (·.section.val)

/-- A name that is defined, a weak one, an alternate one, one that leads to itself, code and data of DLLs, and pointers to 1 and 9. -/
def PeBindCode := [byte 1, byte 2, byte 3, byte 4, byte 5, byte 6, byte 8, byte 9, pointer 1, pointer 9].map leads
def PeBindWeak := PeBindCode
def PeBindPointer := PeBindCode

/-- The long chain. -/
def PeChainLong := leads (byte 10)

/-- What `end` keeps of a short one. -/
def PeChainKept := (get (bald_pe_names.chains.end (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8)
  (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) (core.option.Option.Insts.CoreMarkerCopy bald_pe_write_types.InputSectionRef.Insts.CoreMarkerCopy)
  { FnMutInst := { FnOnceInst := { call_once := bald_pe_gc_bindings.Bindings.step }, call_mut := fun b n => do let r ← bald_pe_gc_bindings.Bindings.step b n; ok (r, b) },
    call := bald_pe_gc_bindings.Bindings.step } ⟨[]⟩ (byte 5) none links)).map fun t => t.2.entries.map fun p => (p.1.val.map (·.val), p.2.map (·.section.val))

/-! ## Rows -/

/-- What symbol `i` in section `s` (from one) defines, in an object whose section 2 was not kept: a section, or something else. -/
def defines (i s : Nat) : Option (Option Nat) := (get (bald_pe_gc_definitions.scan.define 0#usize object ⟨number i, 0#u32, ⟨BitVec.ofNat 32 s⟩, 0#u16⟩
  (slice [true, false, true]) (slice [none, none, some (.Leader (7 : Nat) ())] : Slice (Option (bald_pe_comdat.Comdat (σ := Unit)))) (slice []))).bind fun r =>
    match r with
    | .Ok (some (.Section m _)) => some (some m.section.val)
    | .Ok _ => some none
    | .Err _ => none

/-- Symbols in each of the three sections, and one that leads a copy that was replaced. -/
def PeDefineKept := [defines 1 1, defines 1 2, defines 1 3, defines 7 3]
def PeDefineLeader := PeDefineKept

/-- What a name has whose first definition is in section 5 and whose second is in section 6. -/
def PeAddHistory := (get do
  let (d, all) ← bald_pe_gc_definitions.Definition.add (.Section (ref 1 5) 0#u32) (.Section (ref 1 6) 0#u32) (vec [])
  bald_pe_gc_definitions.Definitions.section ⟨fun _ => none, all, none⟩ d).map fun r => r.map (·.section.val)

def records : core.iter.traits.iterator.Iterator (List (Slice Std.U8 × Bool)) (Slice Std.U8 × Bool) where
  next l := ok (l.head?, l.tail)

/-- Name 1 is code in one of two records, and name 2 is data. -/
def PeImportCode := (get (bald_pe_gc_bindings.imported records [(byte 1, false), (byte 2, false), (byte 1, true)])).map fun m =>
  [byte 1, byte 2].map fun n => (m.entries.find? fun e => e.1.val == n.val).map (·.2)

/-- What is defined: only name 1. -/
def one : core.ops.function.Fn Unit (Slice Std.U8) Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ n => ok (n.val == [1#u8]) }, call_mut := fun _ n => ok (n.val == [1#u8], ()) }
  call _ n := ok (n.val == [1#u8])

/-- The last bytes of the alternate names that stay, of a pointer that leads to 1 through 5, one that leads to 6, which nothing defines, and of 5. -/
def PeDropDead := (get (bald_pe_gc_bindings.drop_dead_pointers one ⟨[(pointer 3, byte 5), (pointer 4, byte 6), (byte 5, byte 1)]⟩ ())).map fun m =>
  m.entries.map fun e => e.1.val.getLast?.map (·.val)

/-- A weak name, an imported pointer, the plain name of imported data, and one that nothing defines. -/
def PeKnownImport := [byte 4, pointer 9, byte 9, byte 40, pointer 40].map fun n =>
  get (bald_pe_gc_bindings.is_known n links.definitions links.weak links.imports)

end PeWalkCases

