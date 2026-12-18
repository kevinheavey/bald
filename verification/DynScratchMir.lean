import Std

/-! Contracts for the PLT writer when some of the output is file-backed. -/
namespace Relr.Dynamic.Scratch.Mir

def divert (split anyMissing : Bool) :=
  (if split then false else anyMissing)

def skip (allMissing : Bool) :=
  allMissing

def reuse (previous : Bool) :=
  previous

def space (required size : Nat) (backed : Bool) :=
  max required (if backed then size else 0)

def capacities (header stride count rel : Nat) (power : Bool) :=
  (header+count*stride+(if power then (16*count+32) else 0), (count+3)*24, count*rel)

def seed (omitted duplicate : Bool) :=
  (if omitted then false else (!duplicate))

def restore (omitted duplicate : Bool) :=
  (if omitted then false else (!duplicate))

def resume (err : Bool) :=
  (!err)

def initial (omitted : Bool) :=
  (!omitted)

def header (omitted : Bool) :=
  (!omitted)

def bound (omitted : Bool) :=
  (!omitted)

def tail (omitted : Bool) :=
  (!omitted)

def slot (omitted : Bool) :=
  (!omitted)

def rel (omitted : Bool) :=
  (!omitted)

end Relr.Dynamic.Scratch.Mir
