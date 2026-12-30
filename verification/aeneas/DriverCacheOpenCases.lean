import InputCacheState

namespace DriverCacheOpenCases
open Aeneas Aeneas.Std Result bald_input_cache_state

/- Path 1 has a readable cache. Path 2 has no namespace. Path 3 has
a namespace and no record. Output 0 has no default directory.
Opening a session only initializes the opaque pending records.
These examples model their successful construction with Unit. -/
abbrev types (σ : Type) : Foreign σ :=
  ⟨fun _ => Unit,fun _ _ => Bool,Unit,Nat,Nat,fun _ => Unit,Unit,Unit,
    Bool,Unit,Unit,Unit,Unit,fun _ => Unit,Unit,Unit,Nat,
    Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => Unit⟩

scoped instance : Foreign Nat := types Nat

scoped instance : Calls Nat :=
  ⟨ok,fun _ _ => ok false,ok,ok,ok,fun _ => ok none,fun _ => ok (),
    fun _ _ _ => ok false,ok (),ok (),fun _ => ok (),ok (),
    fun out => ok (if Nat.beq out 0 then none else some (1 : Nat)),fun _ _ => ok (),
    fun _ p => ok (if Nat.beq p 1 then some (42 : Nat) else none),ok (),
    fun p _ => ok (if Nat.beq p 2 then none else some true),
    ok (),fun _ => ok (),ok (),fun _ => ok (),fun _ => ok (),fun _ => ok ()⟩

def run (mode : bald_env.CacheMode (σ := Nat)) (out : Nat) (inc : Bool) :=
  open_for_output () mode out 5#u64 7#u64 9#u64 inc

def inspect (mode : bald_env.CacheMode (σ := Nat)) (out : Nat) (inc : Bool) :
    Option (Nat × Option Nat × Bool × Bool) :=
  match (run mode out inc).match with
  | .ok (some c) => some (c.configuration.path,c.configuration.loaded,
      c.configuration.incremental,c.configuration.arguments)
  | _ => none

def CacheOpenRead := inspect .Default 4 false
def CacheOpenFlag := inspect (.Path (1 : Nat)) 4 true

end DriverCacheOpenCases
