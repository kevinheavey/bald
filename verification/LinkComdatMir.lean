-- Decisions shared by the COMDAT proof, Aeneas checks and native replay.
namespace LinkComdat.Mir

structure Key where
  shard : Nat
  confirm : Nat
  length : Nat
  deriving DecidableEq, Repr

def hit (a b : Key) : Bool :=
  a.shard == b.shard && (if a.confirm == b.confirm then a.length == b.length else false)

inductive Action where
  | skip | insert | lose
  deriving DecidableEq, Repr

def action (comdat occupied : Bool) : Action :=
  match comdat, occupied with
  | false, false => .skip
  | false, true => .skip
  | true, false => .insert
  | true, true => .lose

def initial := false

def mark (member size : Nat) : Option Bool :=
  if member ≥ size then none else some true

end LinkComdat.Mir
