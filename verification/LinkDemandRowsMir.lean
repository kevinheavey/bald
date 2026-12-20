/-! The ordinary symbol table and the exported symbol may describe
different storage for one pinned function. Nonlocal, non-TLS branch. -/
namespace LinkDemand.Rows

structure Symbol where
  name : Nat
  info : Nat
  other : Nat
  sectionId : Nat
  value : Nat
  size : Nat
  deriving DecidableEq

def publish (lookup : Nat → Nat) (s : Symbol) (offset base pin jump : Nat) :
    Option (Symbol × Symbol) :=
  let body := base + s.value
  if body < 2^64 then
    let ordinary := {s with name := offset, sectionId := lookup body, value := body}
    let size := if pin ≠ body ∧ s.info % 16 = 2 then jump else s.size
    let exported := {s with name := offset, sectionId := lookup pin, value := pin, size}
    some (ordinary,exported)
  else none

end LinkDemand.Rows
