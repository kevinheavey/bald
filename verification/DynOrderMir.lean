import Std

/-! Shared specification for Aeneas checks and the linked-image proofs. -/

namespace Relr.Dynamic.Order.Mir

def parts (width info : Nat) := (if width == 4 then (info / 2^8,info % 256) else (info / 2^32,info % 2^32))

def ifunc (ty shndx : Nat) := (if ty == 10 then shndx != 0 else false)

def authenticated (isAarch64 : Bool) (irel : Nat) := if isAarch64 then 1044 else irel

def category (kind relative irel auth : Nat) (lld defined : Bool) : Nat :=
  if kind == irel then 3
  else if kind == auth then 3
  else if lld then (if kind == relative then 0 else 1)
  else if defined then 2
  else if kind == relative then 0 else 1

def rest (lld combine : Bool) (symbol offset : Nat) : Nat × Nat :=
  (if lld then (if combine then (symbol, offset) else (0, 0)) else (0, 0))

/-- The key returned by the closure, before the choice of sort mode. -/
def full (relative irel auth : Nat) (lld : Bool) (syms : List (Nat × Nat))
    (width info site : Nat) : Nat × Nat × Nat :=
  let (sym,k) := parts width info
  let defined := syms[sym]?.any fun s => ifunc s.1 s.2
  (category k relative irel auth lld defined,sym,site)

def usable (lld combine : Bool) (key : Nat × Nat × Nat) :=
  (key.1, rest lld combine key.2.1 key.2.2)

def consultGot (lld noCombine x86 noInputLayout : Bool) :=
  !lld && noCombine && x86 && noInputLayout

/-- Physical order before any stable category sort. -/
def relativeRuns {α : Type} (inputOnly gotFirst : Bool) (files got : List α) :=
  if inputOnly then files else if gotFirst then got ++ files else files ++ got

def countStep : Nat := 1

def scatterStep : Nat := 1

end Relr.Dynamic.Order.Mir

namespace Relr.Dynamic.Order

inductive Issue where
  | multiply | addition | wrongEnd
  deriving DecidableEq, Repr

def checkEnd (start count stride actual : Nat) : Option Issue :=
  if count*stride ≥ 2^64 then some .multiply
  else if start+count*stride ≥ 2^64 then some .addition
  else if actual != start+count*stride then some .wrongEnd
  else none

end Relr.Dynamic.Order
