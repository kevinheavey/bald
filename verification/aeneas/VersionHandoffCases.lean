import ArgsNative

/-! Observations on conflicting output options, the question to WebAssembly and a kept banner. -/
open Aeneas Aeneas.Std Result bald_args_native
namespace VersionHandoffCases

instance : Foreign Unit := by
  constructor
  case function0 => exact fun _ => ok ()
  case function1 => exact fun _ => ok ()
  all_goals exact Unit

/-- The first two characters of each line. -/
def lines (r : elf_output.Requests) (limit : Std.Usize) : Option (List String) :=
  match (elf_output.conflicts r limit).match with
  | .ok text => some ((text.splitOn "\n").map fun line => String.ofList (line.toList.take 2))
  | _ => none

def LimitNotice := lines ⟨false,false,false,true,true,false,false,false⟩ 1#usize
def SharedFilter := lines ⟨true,false,true,true,false,false,false,false⟩ 0#usize

/-- WebAssembly answers with what it was asked. -/
def ProbeMode : Option Bool :=
  match (information.LinkParse.reject (T := Bool) (T2 := Unit) (T3 := Unit) ⟨fun _ undetected => ok (some undetected)⟩ ⟨fun _ _ => ok false⟩
    ⟨none,none,none,true⟩ () ()).match with
  | .ok v => some v
  | _ => none

def KeptBanner : Option (Option (Option String)) :=
  match (information.settle (T0 := Unit) ⟨fun _ _ => ok "v"⟩ .Continue () (some none)).match with
  | .ok (_,slot) => some slot
  | _ => none

end VersionHandoffCases
