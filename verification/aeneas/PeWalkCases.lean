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

/-- An object is its symbols here, the names of its sections, and those of them that are no COMDATs. -/
structure Object where
  symbols : List bald_coff_types.Symbol
  titles : List (List Std.U8)
  plain : List Nat := []

/-- A table of names is its lookup. -/
instance types : Foreign Unit where
  type0 _ := Unit
  type1 _ := Unit
  type2 := Object
  type3 := Unit
  type4 V := List Nat → Option V

def title (o : Object) (i : Nat) : Result (Slice Std.U8) :=
  match o.titles[i]? with
  | some t => if h : t.length ≤ Std.Usize.max then ok (.from t h) else fail .panic
  | none => fail .panic

/-- The name of a symbol is its value, or its index without one, and a name with an ID leads to that section of object 2. In a table, 9 is the ID of name 1. A definition with
an odd symbol after it has a leader of its own. -/
instance calls : Calls Unit where
  function0 _ i := ok (slice [⟨BitVec.ofNat 8 i.val⟩])
  function1 _ s := ok (slice [⟨BitVec.ofNat 8 s.value.val⟩])
  function2 o i := title o i.val
  function3 _ _ := ok false
  function4 _ _ t := ok (false, t)
  function5 (o : Object) := ok (⟨BitVec.ofNat _ o.titles.length⟩ : Std.Usize)
  function6 (o : Object) i := ok (!o.plain.contains i.val)
  function7 _ _ _ := ok ()
  function8 _ _ d fallback note := do
    let key ← bald_pe_comdat.Key.section (UScalar.cast .Usize d.section)
    ok (.Ok (if d.next.val % 2 = 1 then .Unique else .Leader key ⟨.Any, .repeat _ 0#u8⟩), fallback, note)
  function9 _ _ := ok none
  function10 _ _ _ := ok ()
  function11 _ s := ok s
  function12 _ _ := ok false
  function13 _ m n := ok (m (n.val.map (·.val)))
  function14 d := ok d
  function15 _ _ m id _ := ok (id.bind fun i => if i.val = 9 then m [1] else none)
  function16 _ m n := ok (m (n.val.map (·.val))).isSome
  function17 (object : Object) i := ok object.symbols[i.val]?
  function18 _ id _ _ := ok (some (ref 2 id.val))

/-- The group that symbol 7 leads. -/
def led7 : bald_pe_comdat.Comdat := .Leader (number 7) ⟨.Any, .repeat _ 0#u8⟩

def symbol (value place class_ : Nat) : bald_coff_types.Symbol :=
  ⟨.repeat _ 0#u8, 0#u32, number value, ⟨BitVec.ofNat 32 place⟩, 0#u16, ⟨BitVec.ofNat 8 class_⟩, 0#u8⟩

/-- A static symbol in section 1, an external one, a static one without a section, a static one in a copy that lost, whose group is led by
the name 7, and one with an ID. -/
def object : bald_coff.CoffObject (σ := Unit) := Object.mk [symbol 0 2 3, symbol 5 0 2, symbol 6 0 3, symbol 0 3 3, symbol 0 0 2]
  [[46#u8, 105#u8], [46#u8, 116#u8, 108#u8, 115#u8], [46#u8, 105#u8], [46#u8, 105#u8], [46#u8, 105#u8]] []

def none32 : Std.U32 := number (2^32 - 1)

def graph : walk.Graph (σ := Unit) where
  objects := slice [object]
  kept := slice [vec [true, true, false, true, true]]
  roles := slice [vec [none, none, some led7, some (.Associative (number 0)), some (.LocalOnlyAssociative (number 0))]]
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
  (slice [none, some (.Associative (number 3)), some (.Associative (number 0)), some led7, some (.LocalOnlyAssociative (number 0))] :
    Slice (Option bald_pe_comdat.Comdat)))

/-- The sections that go with others, by those. -/
def PeWalkRows := rows.map fun v => v.val.map fun p => (p.1.val, p.2.val)

/-! ## The start -/

/-- A closure that is never true. -/
def never : core.ops.function.Fn Unit Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok false }, call_mut := fun _ _ => ok (false, ()) }
  call _ _ := ok false

/-- Section 0 is in no group, section 1 has the name `.tls`, and selection did not keep section 2. -/
def begun (gnu : Option Bool) := get (start.sections never 0#usize object (slice [true, true, false, true])
  (slice [none, some led7, none, some (.Associative (number 0))] : Slice (Option bald_pe_comdat.Comdat)) gnu ())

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
  (slice [true, false, true]) (slice [none, none, some (.LocalOnly (number 7))] : Slice (Option bald_pe_comdat.Comdat)) (slice []))).bind fun r =>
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

/-! ## Roles -/

/-- `.text$a`, `.pdata$a`, `.xdata$a`, `.text$a` once more, `.data`, which is no COMDAT, `.eh_frame$b` and `.text$b`. -/
def grouped : bald_coff.CoffObject (σ := Unit) := Object.mk []
  [[46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 97#u8], [46#u8, 112#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 97#u8],
    [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8, 97#u8], [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 97#u8], [46#u8, 100#u8, 97#u8, 116#u8, 97#u8],
    [46#u8, 101#u8, 104#u8, 95#u8, 102#u8, 114#u8, 97#u8, 109#u8, 101#u8, 36#u8, 98#u8], [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8, 98#u8]] [4]

/-- The definition of a section, by its selection, its parent, and the symbol after it. -/
def definition (section_ selection parent next : Nat) : bald_coff_index.comdats.ComdatDefinition :=
  ⟨number section_, Array.make 4#usize [⟨BitVec.ofNat 8 parent⟩, 0#u8, 0#u8, 0#u8], number next, ⟨BitVec.ofNat 8 selection⟩, .Elsewhere⟩

def noteless : core.ops.function.FnMut Unit (Std.Usize × Std.Usize) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut _ _ := ok ((), ())

/-- 0 for a section without a role, one more than its parent for one that goes with another, and 100 for the rest. The definition of `.xdata$a`
counts more than its name, and that of `.eh_frame$b` has no leader. `.pdata$a` has none, and goes with the first `.text$a`. -/
def grades := (get (bald_pe_comdat.roles noteless grouped (slice [definition 0 2 0 1, definition 2 5 4 1, definition 3 2 0 1, definition 5 2 0 0, definition 6 2 0 1]) ())).bind fun r =>
  match r with
  | .Ok v => some (v.val.map fun role => match role with
    | none => 0
    | some (.Associative p) => p.val + 1
    | some _ => 100)
  | .Err _ => none
def PeRoleParent := grades
def PeRoleFirst := grades
def PeRoleDefined := grades
def PeRolePlain := grades
def PeRoleSuffix := grades
def PeRoleNamed := grades

end PeWalkCases

