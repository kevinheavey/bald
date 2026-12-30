import MachoArchiveNumbers

/-! Small tables of names, some of which begin at the same slot. -/
open Aeneas Aeneas.Std Result bald_macho_archive_numbers
namespace MachoNameCases

def few {α} (l : List α) (h : l.length ≤ 64 := by decide) : Slice α := .from l (by have : 64 ≤ Std.Usize.max := by scalar_tac
                                                                                   omega)

/-- A name is its hash and one more number. -/
abbrev Text := Std.U64 × Nat

def text : table.Name Text where
  coremarkerCopyInst := { cloneInst := { clone := ok } }
  hash t := ok t.1
  is a b := ok (decide (a = b))

/-- Two names with one hash, whose home is slot 1, and one with a home of its own. -/
def a : Text := (0x100000001#u64,0)
def b : Text := (0x100000001#u64,1)
def c : Text := (0x700000002#u64,2)

/-- The names, their first members, and the numbers of all definitions. -/
def numbers (members : List (Slice Text)) (h : members.length ≤ 64 := by decide) : Option (List Nat × List Nat × List Nat) :=
  match (table.number_all text (few members h) 8#usize 6#usize).match with
  | .ok x => some (x.names.val.map (·.2),x.definers.val.map (·.val),x.ids.val.map (·.val))
  | _ => none

def NameMember := numbers [few [],few [a,b],few [c,a]]
def NameEach := numbers [few [a],few [b,a]]
def NameHash := numbers [few [a],few [a]]

/-- One table of the numbers of `a`, `b` and `c`, and the search for a name in it. -/
def tells : core.ops.function.Fn Text Std.Usize Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok false }, call_mut := fun t _ => ok (false,t) }
  call t i := ok (decide ([a,b,c][i.val]? = some t))

def found (t : Text) : Option (Option Nat) :=
  match (do let x ← table.number_all text (few [few [a,b,c]]) 8#usize 3#usize
            table.find tells x.slots.slice t.1 t : Result _).match with
  | .ok o => some (o.map (·.val))
  | _ => none

def NameFound := found b
def NameNone := found (0x100000001#u64,3)

/-- What slot 1 holds after the name of `b` was put there with one number and then another. -/
def lowered (first second : Std.Usize) : Option Nat :=
  let same : core.ops.function.Fn Unit Std.Usize Bool := { FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok true }, call_mut := fun _ _ => ok (true,()) }, call := fun _ _ => ok true }
  match (do let v ← alloc.vec.from_elem_global core.clone.CloneU64 table.EMPTY 4#usize
            let (_,v) ← table.insert alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots same v b.1 first ()
            let (slot,v) ← table.insert alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots same v b.1 second ()
            let x ← alloc.vec.Vec.index_usize v slot
            table.number x : Result _).match with
  | .ok n => some n.val
  | _ => none

def NameLower := lowered 1#usize 0#usize
def NameWrite := lowered 1#usize 0#usize
end MachoNameCases
