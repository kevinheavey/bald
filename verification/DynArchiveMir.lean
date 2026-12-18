import Std

namespace Relr.Dynamic.Archive.Mir

inductive Ref where
  | strong | common | weak
  deriving DecidableEq, Repr

/-- State byte and whether this reference grows the undefined list. -/
def note (f : Nat) (k : Ref) : Nat × Bool :=
  if (f &&& 2) != 0 || (k != .common && (f &&& 16) != 0) then (f, false)
  else
    let g := if k == .common then (f ||| 8) &&& (255 ^^^ 16) else f
    let strong := (g ||| 1) &&& (255 ^^^ 4)
    if k == .common && (f &&& 16) != 0 then (strong, false)
    else if k == .weak then
      (if (g &&& 1) == 0 then g ||| (1 ||| 4) else g, false)
    else if (g &&& 1) == 0 || (k == .strong && (g &&& 4) != 0) then (strong, true)
    else (g, false)

def define (f : Nat) (weak : Bool) : Nat × Bool :=
  if weak then (if (f &&& (2 ||| 8)) == 0 then f ||| 16 else f, false)
  else ((f ||| 2) &&& (255 ^^^ 16), false)

def commit (upgrade upgrades prior common settled member live lld admits : Bool) : Bool :=
  (if upgrade then upgrades && !prior && common else !settled) &&
    member && !live && (lld || admits)

def allows (pass : Nat) (changed : Bool) := (if pass == 0 then true else changed)

def classOf (lld : Bool) (rank src i referrer start archive : Nat) :=
  (if lld then 0 else (if rank == src then (if i ≥ referrer then 0 else (if start == archive then 0 else 1)) else (if rank > src then 2 else 3)))

structure Visit where
  rank : Nat
  pass : Nat
  start : Nat
  deriving DecidableEq, Repr

def visit (rank start : Nat) (prev : Visit) : Visit :=
  if rank < prev.rank then prev
  else if rank == prev.rank then ⟨rank,prev.pass + (if start < prev.start then 1 else 0),start⟩
  else ⟨rank,0,start⟩

def sweep (rank start i prior : Nat) (prev : Visit) (n : Nat) :=
  let v := visit rank start prev
  (v, (if v == prev then (n + (if i < prior then 1 else 0)) else 0))

end Relr.Dynamic.Archive.Mir
