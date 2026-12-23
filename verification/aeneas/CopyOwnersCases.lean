import ElfReplaceCopies

/-! Object 4 follows object 3, and a name with a shared place moves or is made afresh. -/
open Aeneas Aeneas.Std Result bald_elf_replace_copies bald_elf_replace_copies.entry
namespace CopyOwnersCases

private def owner (binding : Std.U8) : Option (Option Nat) :=
  match (select_owner (some 3#usize) 4#usize binding).match with
  | .ok (.Ok o) => some (o.map (·.val))
  | _ => none

def OwnerWeak := owner 2#u8
def OwnerStrong := owner 1#u8

private def noAlias : core.ops.function.FnOnce Unit Unit (Option Pinned) := ⟨fun _ _ => ok none⟩

private def place (goes afresh : Bool) : Option (Nat × Nat × Option (Nat × Nat)) :=
  match (Pinned.publish noAlias (some ⟨10#u64,20#u64,true,8#u64,false,none,true⟩) () goes afresh (30#u64,40#u64)).match with
  | .ok e => some (e.address.val,e.room.val,e.retired.map fun p => (p.1.val,p.2.val))
  | _ => none

def PublishMoved := place true false
def PublishAfresh := place false true

end CopyOwnersCases
