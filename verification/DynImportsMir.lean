-- Version index and strength rules checked against Aeneas in aeneas/control/Imports.lean.
import Std

namespace Relr.Dynamic.Incremental.Mir

def start := 2
def scan (n raw : Nat) := max n ((raw &&& 32767) + 1)
def reuse (raw : Nat) := raw &&& 32767
def allocate (n : Nat) : Option (Nat × Nat × Nat) :=
  if n + 1 < 32768 then some (n, n+1, 0) else none

def bare (had : Bool) := !had
def keep (used permanent : Bool) := if used then true else permanent
def flags (old : BitVec 16) (permanent strong : Bool) :=
  if !permanent then
    if strong then old &&& ~~~2 else old ||| 2
  else old

end Relr.Dynamic.Incremental.Mir
