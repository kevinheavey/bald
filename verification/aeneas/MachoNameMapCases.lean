import MachoNameMap

/-! A map of a few names. -/
open Aeneas Aeneas.Std Result bald_macho_name_map
namespace MachoNameMapCases

def few {α} (l : List α) (h : l.length ≤ 64 := by decide) : alloc.vec.Vec α :=
  .from l (h.trans (by scalar_tac))

/-- What two names have after some steps. -/
def seen (m : Result (NameMap Nat)) : Option (Option Nat × Option Nat) :=
  match (do let m ← m; let a ← NameMap.get m 1#u32; let b ← NameMap.get m 3#u32; ok (a,b)).match with
  | .ok p => some p
  | _ => none

def two : Result (NameMap Nat) := do
  let (_,m) ← NameMap.insert { slots := few [], entries := few [] } 1#u32 10
  let (_,m) ← NameMap.insert m 3#u32 30
  ok m

def less : Result (NameMap Nat) := do
  let m ← two
  let (_,m) ← NameMap.remove m 1#u32
  ok m

def MapFind := seen two
def MapInsert := seen two
/-- The last entry takes the place of the first. -/
def MapRemove := seen less
def MapMoved := seen less
end MachoNameMapCases
