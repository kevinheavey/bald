import ElfReplacePopulation

/-! Archive members around a member that is not loaded, and a reference to a function f. -/
open Aeneas Aeneas.Std Result bald_elf_replace_population
open bald_elf_replace_reach
namespace SelectedMembersCases

/-- A member that left the link is retired. -/
def MemberRetired : Option Nat :=
  match (selection.membership.Change.between true false).match with
  | .ok .Add => some 0
  | .ok .Retire => some 1
  | .ok .Keep => some 2
  | _ => none

/-- Its definition no longer binds a weak pointer. -/
def MemberUnbound : Option Bool :=
  match (selection.membership.weak_change true false).match with
  | .ok (some .Undefined) => some true
  | .ok _ => some false
  | _ => none

/-- The third input is the second one loaded. -/
def MemberPlaces : List (Option Nat) :=
  match (archive.SelectedOwner.positions (.from [true,false,true] (by simp; scalar_tac))).match with
  | .ok places => places.val.map fun place => place.bind fun owner =>
    match (archive.SelectedOwner.index owner).match with
    | .ok i => some i.val
    | _ => none
  | _ => []

/-- A weak reference to f loads no member. -/
def MemberWeak : Option Nat :=
  match (input.external ⟨1#u32,0x20#u8,0#u8,0#u32,0#u64,0#u64⟩ (.from [102#u8] (by simp; scalar_tac))).match with
  | .ok (some .Demand) => some 0
  | .ok (some .WeakReference) => some 1
  | .ok (some (.Definition _)) => some 2
  | _ => none

end SelectedMembersCases
