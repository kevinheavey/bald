import ArgsOutputMode

/-! Short runs of output requests. -/
open Aeneas Aeneas.Std Result bald_args_output_mode
namespace OutputModeCases
open bald_args_elf (OutputKind)

def number : OutputKind → Nat
  | .Executable => 0
  | .Pie => 1
  | .Shared => 2
  | .Relocatable => 3

/-- The kind, whether `-shared` was seen, and how many requests failed. -/
def after (lld : Bool) (kinds : List OutputKind) : Option (Nat × Bool × Nat) :=
  let run := do
    let m ← OutputMode.new lld
    let (m,bad) ← kinds.foldlM (fun (m,bad) kind => do
      let (r,m) ← OutputMode.select m kind false
      ok (m,bad + match r with | .Ok _ => 0 | .Err _ => 1)) (m,0)
    let r ← OutputMode.resolve m false
    let saw ← OutputMode.saw_shared m
    ok ((match r with | .Ok kind => number kind | .Err _ => 9),saw,bad)
  match run.match with
  | .ok r => some r
  | _ => none

def ModeForgets := after false [.Shared,.Pie]
def ModeConflict := after false [.Pie,.Relocatable]
def ModeClears := after true [.Pie,.Executable]
def ModePending := after true [.Shared,.Pie]

end OutputModeCases
