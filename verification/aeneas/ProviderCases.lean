import ArchiveProviders

/-! Provider indexes of small archives, and choices from them. -/
open Aeneas Aeneas.Std Result
open bald_archive_providers
namespace ProviderCases

def view : core.convert.AsRef (Slice Std.Usize) (Slice Std.Usize) := { as_ref := fun s => ok s }

def ids (l : List Std.Usize) (h : l.length ≤ Usize.max := by scalar_tac) : Slice Std.Usize := Slice.from l h

/-- The first and last of three members define symbol one, and the other defines symbol zero. -/
def shared : Slice (Slice Std.Usize) := Slice.from [ids [1#usize],ids [0#usize],ids [1#usize]] (by scalar_tac)

/-- Each symbol has one definition. -/
def distinct : Slice (Slice Std.Usize) := Slice.from [ids [1#usize],ids [2#usize],ids [0#usize]] (by scalar_tac)

def zeros (n : Nat) (h : (List.replicate n 0#usize).length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec Std.Usize :=
  alloc.vec.Vec.from (List.replicate n 0#usize) h

/-- No provider is shown as nothing, so the word size does not matter. -/
def member (m : Std.Usize) : Option Nat := if m.val = Usize.max then none else some m.val

def shown : IdProviders → List (List (Option Nat))
  | .Single v => v.val.map (fun m => [member m])
  | .Multiple t => t.map (·.map member)

def grouped (n : alloc.vec.Vec Std.Usize) (s : Slice (Slice Std.Usize)) : Option (Option (List (List (Option Nat)))) :=
  match (group view n s).match with
  | .ok p => some (p.map shown)
  | _ => none

def entered (s : Slice (Slice Std.Usize)) (n : Nat) (h : (List.replicate n core.num.Usize.MAX).length ≤ Usize.max := by scalar_tac) :
    Option (Nat × List (Option Nat)) :=
  match (enter_unique view (Slice.from (List.replicate n core.num.Usize.MAX) h) s).match with
  | .ok (v,c) => some ((match v with | .Once => 0 | .Outside => 1 | .Twice => 2),c.val.map member)
  | _ => none

def order (p : IdProviders) (l : List Bool) (h : l.length ≤ Usize.max := by scalar_tac) : IdMemberOrder := ⟨p,alloc.vec.Vec.from l h⟩

def single : IdProviders := .Single (alloc.vec.Vec.from [2#usize,0#usize,core.num.Usize.MAX] (by scalar_tac))
def several : IdProviders := .Multiple [[1#usize],[0#usize,2#usize]]

def choice (r : Result (Option Std.Usize)) : Option (Option Nat) :=
  match r.match with
  | .ok m => some (m.map (·.val))
  | _ => none

def ProviderCount := grouped (zeros 2) shared
def ProviderDomain := grouped (zeros 1) distinct
def ProviderOutside := entered distinct 2
def ProviderTwice := entered shared 2
def ProviderSingle := choice ((order single [false,false,true]).first_unselected_provider 0#usize)
/-- No member defines the last name. -/
def ProviderFirst := choice ((order single [true,true,true]).first_provider 2#usize)
def ProviderOrder := choice ((order several [false,false,false]).first_unselected_provider 1#usize)
def ProviderSelect :=
  match ((order several [false,false,false]).select_member 1#usize).match with | .ok (b,o) => some (b,o.selected.val) | _ => none
def ProviderRelease :=
  match ((order several [true,true,true]).deselect 1#usize).match with | .ok o => some o.selected.val | _ => none

end ProviderCases
