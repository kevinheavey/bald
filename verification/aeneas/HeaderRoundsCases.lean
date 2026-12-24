import LayoutScriptPhdrMembers

/-! Four rounds in which the LOADs and the other headers alternate, LLD's table when it is too small, and what makes a round count as settled. -/
open Aeneas Aeneas.Std Result bald_layout_script_phdr_members.reserve
namespace HeaderRoundsCases

def answer {α} (r : Result α) : Option α := match r.match with
  | .ok x => some x
  | _ => none

def room (lld : Bool) (loads extras : Std.U64) : HeaderRoom :=
  ⟨lld,none,loads,extras,0#u64,0#u64,⟨none,0#u64⟩,⟨none,0#u64⟩⟩

def rounds (r : HeaderRoom) : List Made → Option (List (Nat × Nat × Nat × Bool))
  | [] => some []
  | m::ms => do
    let table ← answer (r.table none)
    let done ← answer (r.settled table m)
    let r' ← answer (r.advance table m)
    return (r'.loads.val,r'.extras.val,r'.dropped.val,done) :: (← rounds r' ms)

/-- The LOADs go from 2 to 3 and back, and the other headers from 5 to 4 and back. -/
def HeaderFlips : Option (List (Nat × Nat × Nat × Bool)) :=
  rounds (room false 2#u64 5#u64) [⟨3#u64,5#u64,none,0#u64⟩,⟨2#u64,4#u64,none,0#u64⟩,⟨3#u64,5#u64,none,0#u64⟩,⟨3#u64,4#u64,none,0#u64⟩]

/-- LLD predicted 6 rows for 4 LOADs and 3 others. The next table has at least 7. -/
def HeaderShort : Option (Bool × Nat × Nat) := do
  let r := room true 5#u64 3#u64
  let table ← answer (r.table (some 6#u64))
  let m : Made := ⟨4#u64,3#u64,none,0#u64⟩
  let done ← answer (r.settled table m)
  let r' ← answer (r.advance table m)
  return (done,r'.floor.val,(← answer (r'.table (some 6#u64))).val)

/-- A table can have more or fewer rows than there are headers. -/
def HeaderRows : List (Option Nat) :=
  [5#u64,9#u64].map fun t => (answer ((room true 5#u64 3#u64).rows t)).map (·.val)

/-- Only the first of these passes leaves everything as it was. -/
def HeaderSettled : List (Option Bool) :=
  let r := { room false 2#u64 3#u64 with declared := some 6#u64 }
  [(⟨9#u64,3#u64,some 6#u64,0#u64⟩ : Made),⟨2#u64,4#u64,some 6#u64,0#u64⟩,⟨2#u64,3#u64,some 5#u64,0#u64⟩,⟨2#u64,3#u64,some 6#u64,2#u64⟩].map
    fun m => answer (r.settled 6#u64 m)

end HeaderRoundsCases
