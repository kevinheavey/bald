import WasmGcRoots

/-! Which definitions are queued for the names of an option. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots
namespace WasmNamesCases

abbrev Ref := Std.Usize × Std.Usize

/-- The linker makes the name with one letter. Of the others, those with an even number have a definition. Nothing is an error. -/
def naming : names.Naming Unit where
  settled _ n := ok (decide (n.val.length = 1), ())
  definition _ n := ok (match n.val.length with
    | 0 => some ((0#usize, 0#usize), "")
    | 1 => some ((0#usize, 1#usize), "")
    | 2 => some ((0#usize, 2#usize), "")
    | _ => none)
  «export» _ _ _ := ok (.Ok (), ())
  optional _ := ok true
  shared _ _ := ok false
  asker _ _ := ok (.Export, ())
  weak _ _ := ok (false, ())
  stub _ _ := ok ()
  no_entry _ _ := ok ()
  no_export _ _ := ok ()

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h

def queued : Option (List Nat) :=
  match (names.export_names naming () (slice ["", "a", "ab", "abc"]) (.new _)).match with
  | .ok (.Ok _, _, q) => some (q.val.map (·.2.val))
  | _ => none

/-- The definition of each name is queued. -/
def NamesQueued := queued
/-- But not of a name that the linker makes. -/
def NamesSettled := queued

/-- Something asks for a name that nothing defines. The state says whether that is recorded as an error. -/
def absent (asker : names.Asker) (shared weak : Bool) : names.Naming Bool where
  settled w _ := ok (false, w)
  definition _ _ := ok none
  «export» w _ _ := ok (.Ok (), w)
  optional _ := ok false
  shared _ _ := ok shared
  asker w _ := ok (asker, w)
  weak w _ := ok (weak, w)
  stub _ _ := ok true
  no_entry _ _ := ok ()
  no_export _ _ := ok true

/-- Whether such a name is refused. -/
def refused (asker : names.Asker) (shared := false) (weak := false) : Option Bool :=
  match (names.export_names (absent asker shared weak) false (slice ["f"]) (.new _)).match with
  | .ok (.Ok _, w, _) => some w
  | .ok (.Err _, _, _) => some true
  | _ => none

/-- A program needs its entry point, -/
def NamesEntry := refused .Entry
/-- and the exports that options ask for, -/
def NamesExport := refused .Export
/-- and what a library needs, -/
def NamesStub := refused .Library
/-- but another library can have them. -/
def NamesShared := refused .Entry (shared := true)

def answer (m : Result Bool) : Option Bool := match m.match with | .ok b => some b | _ => none

/-- C code can't name a section with a dot. -/
def MadeName := answer (made.identifier (toStr "a.b"))
/-- A program that a loader places has an end of its data. -/
def MadeKind := answer (made.defines .DataEnd true false)

/-! The names that Bald defines itself. -/

inductive Listed | listed

/-- Nothing that an example reaches uses these types. -/
instance : bald_wasm_archive_rounds.Foreign Listed := by constructor <;> intros <;> exact Unit
/-- A set is the list of its elements. -/
instance : bald_wasm_gc_roots.Foreign Listed where
  type8 := Unit
  type9 T _ := List T
  type10 T := List T
  type11 _ := Unit
  type12 := Unit
  type13 := Unit
  type14 := Unit
  type15 := Unit
  type16 := Unit
  type17 _ := Unit
  type18 := Unit
  type19 := Unit
  type20 := Unit

/-- What returns something that it takes, returns that. The rest has no value. -/
instance rest : bald_wasm_archive_rounds.Calls Listed := by constructor <;> (intros; first | exact ok () | exact ok ‹_› | exact ok true | exact fail .undef)
instance : bald_wasm_archive_rounds.Calls Listed := {rest with
  function18 := fun d z r => match d with | .Serial l => ok (none,.Serial ((z,r)::l)) | _ => fail .undef }

def joined {S : Type} (text : S → Result Str) : List S → Result (List Std.U8)
  | [] => ok []
  | x :: l => do
    let a ← text x
    let b ← joined text l
    ok (a.val ++ b)

/-- An object whose fields say nothing. -/
def bare : bald_wasm_object.object.Object := by
  repeat' first | exact () | exact default | exact .new _ | exact .Compact (.new _) | constructor

instance : bald_wasm_gc_roots.Calls Listed where
  function28 x := ok x
  function29 _ _ s x := ok (true,x::s)
  function30 _ _ := ok 0#usize
  function31 _ s := ok (show List _ from s).isEmpty
  function32 _ s := ok s
  function33 _ := ok []
  function34 it := match it with | [] => ok (none,[]) | x :: l => ok (some x,l)
  function35 inst s := inst.concat s
  function36 inst s := do
    let bytes ← joined inst.borrow s.val
    if h : bytes.length ≤ Usize.max then Str.Insts.AllocBorrowToOwnedString.to_owned (Slice.from bytes h) else fail .panic
  function37 _ _ := fail .undef
  function38 _ _ := fail .undef
  function39 d z := match d with | .Serial l => ok (l.any fun e => decide (e.1 = z)) | _ => fail .undef
  function40 := ok bare
  function41 _ := fail .undef
  function42 _ := fail .undef

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := .from l h

def chunk : bald_wasm_object.object.Chunk := ⟨.new _,0#u32,0#u8,false,⟨0#usize,0#usize⟩,false,false,false⟩

/-- The names for a shared library that has the section `x`. The input defines one of them. -/
def given : Option (List String) :=
  match (made.names (slice [{bare with data_names := vec [toStr "x"], data := vec [chunk]}]) (slice [true]) (true,true) (.Serial [(toStr "__dso_handle",(0#usize,0#usize))])).match with
  | .ok m => some m.names
  | _ => none

def MadeDefined := given
def MadeBounds := given

/-- Where a name of Bald's own leads if there is another object. -/
def MadePlace : Option (List Nat) :=
  match (made.add (show List String from ["x"]) (vec [bare],vec [true],.Serial []) ⟨Unit,⟨⟨⟨fun _ z => ok z⟩,fun _ z => ok (z,())⟩,fun _ z => ok z⟩,()⟩).match with
  | .ok (_,.Serial l,_) => some (l.map (·.2.1.val))
  | _ => none

end WasmNamesCases
