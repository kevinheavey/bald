import DriverOptions

/-! Observations with `-m` and `-o` owning the next word and `-sectcreate` the next three. -/
open Aeneas Aeneas.Std Result bald_driver_options
namespace OptionScanCases

instance : Foreign Unit where
  function0 _ word _ := ok (if word = toStr "-m" ∨ word = toStr "-o" ∨ word = toStr "-L" then 1#usize else if word = toStr "-sectcreate" then 3#usize else 0#usize)
  function1 _ := ok 3#usize

def words (ws : List Std.Str) : Slice Std.Str := .from (ws.take 8) (by have := List.length_take_le 8 ws; scalar_tac)

def shown (s : Std.Str) : String := String.ofList ((Slice.val s).map fun b => Char.ofNat b.val)

/-- The first two directories that the scan finds. -/
def paths (ws : List Std.Str) : Option (List String) :=
  let run : Result (List String) := do
    let (a,o) ← scan.next_library_path ⟨words ws,0#usize,.Elf⟩
    let (b,_) ← scan.next_library_path o
    ok ((a.toList ++ b.toList).map shown)
  match run.match with
  | .ok v => some v
  | _ => none

def emulation (ws : List Std.Str) : Option (Option String) :=
  match (scan.gnu_emulation_option (words ws)).match with
  | .ok none => some none
  | .ok (some .Missing) => some (some "missing")
  | .ok (some (.Named n)) => some (some (shown n))
  | _ => none

def FarOwner := paths [toStr "-sectcreate",toStr "s",toStr "t",toStr "-Lghost",toStr "-Lreal"]
def OwnedPath := paths [toStr "-L",toStr "-Lone",toStr "-o",toStr "-Ltwo",toStr "-Lthree"]
def LastEmulation := emulation [toStr "-m",toStr "a",toStr "-m",toStr "b"]
def OwnedEmulation := emulation [toStr "-m",toStr "a",toStr "-o",toStr "-m"]
def MissingName := emulation [toStr "-m"]

end OptionScanCases
