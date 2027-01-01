import ElfReplaceState

/-! Write lists of members, and read lists back with a callback that takes every key. -/
open Aeneas Aeneas.Std Result bald_elf_replace_state
namespace MemberTrailerCases

abbrev Bytes := Slice Std.U8

def asRef : core.convert.AsRef Bytes Bytes := ⟨fun s => ok s⟩

def write : core.ops.function.FnMut (List Std.U8) Bytes Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut w s := ok ((),w ++ s.val)

def visit : core.ops.function.FnMut (List Nat) Bytes (core.result.Result Unit bald_failure.Failure) where
  FnOnceInst := ⟨fun _ _ => ok (.Ok ())⟩
  call_mut w s := ok (.Ok (),w ++ s.val.map (·.val))

def written (keys : Option (Slice Bytes)) : List Nat :=
  match (write_members asRef write keys []).match with
  | .ok out => out.map (·.val)
  | _ => []

def got (r : Result (Option Bool × List Nat)) : Option Bool × List Nat :=
  match r.match with
  | .ok x => x
  | _ => (none,[])

/-- One key of two bytes. -/
def MemberCount := written (some (.from [.from [7#u8,9#u8] (by simp; scalar_tac)] (by simp; scalar_tac)))
def MemberLength := MemberCount
/-- No list at all. -/
def MemberUnknown := got (read_members visit (.from [] (by simp)) [])
/-- An empty list and a byte after it. -/
def MemberTail := got (read_members visit (.from (List.replicate 8 0#u8 ++ [1#u8]) (by simp; scalar_tac)) [])

end MemberTrailerCases
