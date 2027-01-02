import MachoLive

/-! What the walk does in small examples: a worker with an atom that leads to many, atoms with references of each kind, and atoms that wait for
each other. -/
open Aeneas Aeneas.Std Result bald_macho_live
namespace MachoLiveCases

abbrev Ref := bald_macho_ids.AtomId

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : alloc.vec.Vec α := ⟨.from l h⟩
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) : Slice α := .from l h
def number (n : Nat) : Std.U32 := ⟨BitVec.ofNat 32 n⟩
def ref (o n : Nat) : Ref := ⟨number o, number n⟩
def places (l : List Ref) : List (Nat × Nat) := l.map fun a => (UScalar.val a.object, UScalar.val a.section)

/-! ## A worker -/

/-- Atom 0 leads to 200 others. The worker writes down what it expands and what it leaves to others. -/
def worker : walk.Worker (Nat × List Nat) where
  expand t a stack :=
    let new := if UScalar.val a.section = 0 then (List.range 200).map fun n => ref 0 (n + 1) else []
    if h : (stack.val ++ new).length ≤ Std.Usize.max then ok ((t.1 + 1, t.2), .from _ h) else fail .panic
  shares _ := ok true
  spawn t work := ok (t.1, t.2 ++ [work.val.length])
  prefetch _ _ := ok ()

/-- How many atoms the worker expands, and how many it leaves to others. -/
def LiveHalf := get (walk.visit worker (0, []) (vec [ref 0 0]))

/-! ## An atom -/

/-- A section has a number for a name: 1 for unwind records and 2 for frames. -/
instance types : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Nat
  type3 := Unit

/-- An offset from a symbol leads to atom 4. -/
instance calls : Calls Unit where
  function0 _ _ := ok none
  function1 (s : bald_macho_input.MachoSection (σ := Unit)) kind :=
    let kindOf : Nat := s.sectname
    ok (match kind with | .CompactUnwind => kindOf == 1 | .EhFrame => kindOf == 2 | _ => false)
  function2 _ _ _ _ := ok none
  function3 _ _ _ _ := ok (some (number 4))
  function4 _ _ _ := ok none

/-- A record of type `code` at `place`, which names a symbol or section `n`. -/
def record (place n : Nat) (symbolic : Bool) (code : Nat) : bald_macho_types.RelocationInfo :=
  ⟨⟨BitVec.ofNat 32 place⟩, number (n + symbolic.toNat * 2^27 + code * 2^28)⟩

def symbol (type desc : Nat) : bald_macho_types.Nlist64 := ⟨0#u32, ⟨BitVec.ofNat 8 type⟩, 1#u8, ⟨BitVec.ofNat 16 desc⟩, 0#u64⟩

def atom (kind : Nat) (relocs : List bald_macho_types.RelocationInfo) (h : relocs.length ≤ Std.Usize.max := by first | (simp; done) | (simp; scalar_tac)) :
    bald_macho_input.MachoSection (σ := Unit) :=
  ⟨(0 : Nat), kind, 0#u64, 64#u64, 0#u32, 0#u32, 0#u64, 0#u32, number 0, vec relocs h, none⟩

/-- The symbols are a local one in atom 1, an external one in atom 1, one that the object doesn't define, and a weak one in atom 2. Atom 0 refers
to all but the first, and to atom 3 by a section. Atom 5 has unwind records: the one at 48 names a personality function. -/
def object : bald_macho_input.MachoObject (σ := Unit) where
  copy_hashes := none
  «name» := ""
  data := slice []
  cputype := 16777228#i32
  cpusubtype := 0#i32
  flags := 0#u32
  layout_order := 0#u32
  platform := 0#u8
  minimum_os := 0#u32
  has_weak_definitions := false
  lto_generated := false
  lto_mtime := 0#u32
  lto_weak_losers := none
  outranked := false
  sections := vec [atom 0 [record 4 1 true 2, record 8 9 false 10, record 8 2 true 2, record 12 3 true 2, record 16 4 false 0],
    atom 0 [record 0 0 true 0], atom 0 [], atom 0 [], atom 0 [], atom 1 [record 32 1 true 0, record 48 2 true 0]]
  symbols := vec [symbol 14 0, symbol 15 0, symbol 1 0, symbol 15 128]
  references := ()
  has_indirect_symbols := false
  sym_name_lens := slice []
  sym_name_starts := slice []
  sym_name_hashes := slice []
  linker_options := vec []
  optimization_hints := vec []
  data_in_code := (0#u32, 0#u32)
  sym_sect := vec [number 1, number 1, number 0, number 2]
  strtab_off := 0#usize
  strtab_len := 0#usize

/-- Names 2 and 3 lead to object 1. Atom 2 has two frames, which name symbols 2 and 3. Atom 0 keeps atom 3, and atom 4 keeps one of object 1. -/
def graph : graph.Graph (σ := Unit) where
  objects := slice [object]
  lookups := slice [()]
  names := ⟨vec [0#usize, 4#usize], vec [0#u32, 1#u32, 2#u32, 3#u32]⟩
  definitions := ⟨vec [none, some (ref 0 1, false), some (ref 1 2, false), some (ref 1 3, true)]⟩
  edges := {
    «local» := ⟨slice [0#usize, 6#usize], vec [vec [ref 0 3], vec [], vec [], vec [], vec [ref 1 9], vec []]⟩
    named := ⟨vec [some ⟨vec [0#usize, 0#usize, 2#usize, 0#usize, 0#usize, 0#usize], vec [⟨⟨0#usize, 1#usize⟩, 0#usize⟩, ⟨⟨1#usize, 2#usize⟩, 1#usize⟩],
      vec [record 0 2 true 0, record 0 3 true 0]⟩]⟩ }

/-- The marks of a single thread: what is reached, and which names something refers to. -/
structure Marks where
  reached : List (Nat × Nat) := []
  names : List Nat := []

def marks : graph.Marks Marks where
  reach m a := let p := (UScalar.val a.object, UScalar.val a.section)
    ok (!m.reached.contains p, { m with reached := if m.reached.contains p then m.reached else m.reached ++ [p] })
  «name» m k := ok (!m.names.contains (UScalar.val k), { m with names := if m.names.contains (UScalar.val k) then m.names else m.names ++ [UScalar.val k] })

def expanded (n : Nat) := get (graph.Graph.expand marks graph (ref 0 n) {} (vec []))
def reached (n : Nat) := (expanded n).map (·.1.reached)

/-- All that atom 0 reaches is queued. -/
def LiveQueued := (expanded 0).map fun t => places t.2.val
/-- The definitions of names. -/
def LiveNamed := reached 0
/-- The external symbol leads to the atom itself, apart from its name. -/
def LiveOwn := (get (graph.Graph.refer marks graph (ref 0 0) { names := [1] } (vec []))).map (·.1.reached)
/-- The offset from a symbol in atom 1 leads to a literal. -/
def LiveLiteral := reached 1
/-- The personality function of an unwind record, but not the function. -/
def LiveRecord := (expanded 5).map (·.1.names)
/-- Both frames of atom 2. -/
def LiveFrames := (expanded 2).map (·.1.names)
/-- What the table of edges has for an atom. -/
def LiveEdges := reached 4
/-- No record is left out. -/
def LivePaired := (expanded 0).map (·.1.names)

/-! ## Rounds -/

/-- Atoms 1 to 3 each refer to the one before. The state has the marks. -/
def rounds : walk.Rounds (List Nat) where
  run t _ _ := ok t
  is_marked t a := ok (t.contains (UScalar.val a.section))
  supported t a := ok (t.contains (UScalar.val a.section - 1))
  mark t a := ok (t ++ [UScalar.val a.section])

def settled := get (walk.settle rounds [0] (vec [ref 0 0]) (vec [ref 0 3, ref 0 2, ref 0 1]))
/-- Each joins in a round of its own. -/
def LiveJoins := settled
/-- The others wait. -/
def LiveWaits := settled

end MachoLiveCases
