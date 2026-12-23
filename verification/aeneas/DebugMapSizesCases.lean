import MachoSymtabEvents

/-! Which records of a debug map survive, for one function and its size after an earlier state. -/
open Aeneas Aeneas.Std Result bald_macho_symtab_events
namespace DebugMapSizesCases

def once (T : Type) : core.ops.function.FnOnce (Result T) Unit T := ⟨fun r _ => r⟩

abbrev Place := core.result.Result (Option (Std.U8 × Std.U64)) Unit

def label : Name := .Bytes (.from [97#u8] (by simp; scalar_tac))

def record (value : Std.U64) : bald_macho_types.Nlist64 := { n_strx := 1#u32, n_type := 36#u8, n_sect := 1#u8, n_desc := 0#u16, n_value := value }

def address : Option Event → Option Nat
  | some (.Symbol _ _ _ _ value) => some value.val
  | _ => none

/-- The values of the two rows, starting from `omitted`. -/
def pair (omitted : Bool) (place : Option (Std.U8 × Std.U64)) (expected : Option Nat × Option Nat) : Bool :=
  let run : Result (Option Nat × Option Nat) := do
    let (a,state) ← FunctionStabs.forward (once Bool) (once Name) (once Place) ⟨omitted⟩ (record 5#u64) false (ok false) (ok label) (ok (.Ok place))
    let (b,_) ← FunctionStabs.forward (once Bool) (once Name) (once Place) state (record 9#u64) true (ok false) (ok label) (ok (.Ok none))
    match a, b with
    | .Ok a, .Ok b => ok (address a,address b)
    | _, _ => fail .panic
  match run.match with
  | .ok r => r == expected
  | _ => false

/-- A stripped function takes its size with it. -/
def X158 : Bool := pair false none (none,none)

/-- A kept function has its size even after an omitted one. -/
def StabsResume : Bool := pair true (some (2#u8,7#u64)) (some 7,some 9)

end DebugMapSizesCases
