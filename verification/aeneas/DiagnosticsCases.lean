import ArgsDiagnostics

/-! Terminal names, color options and input errors that a wrong rule gets wrong. -/
open Aeneas Aeneas.Std Result bald_args_diagnostics
namespace DiagnosticsCases

def colored (term : String) (h : term.toList.length ≤ 16 := by decide) : Option Bool :=
  match (terminal.ansi_name (.from (term.toList.map fun c => ⟨BitVec.ofNat 8 c.toNat⟩)
    (by have := Std.Usize.max_def; simp; scalar_tac))).match with
  | .ok v => some v
  | _ => none

def TermWhole := colored "kitty"
def TermLast := colored "linux"
def TermPrefix := colored "vt100-w"
def TermSuffix := colored "dumb-256color"

/-- The mode for a command line on which `-o` alone takes an operand. -/
def mode (args : List Str) (h : args.length ≤ 16 := by decide) : Option Nat :=
  let separate : core.ops.function.Fn Unit Str Bool :=
    ⟨⟨⟨fun _ a => ok (decide (a = toStr "-o"))⟩,fun _ a => ok (decide (a = toStr "-o"),())⟩,fun _ a => ok (decide (a = toStr "-o"))⟩
  match (color_mode_with_operands separate (.from args (by have := Std.Usize.max_def; scalar_tac)) ()).match with
  | .ok .Never => some 0
  | .ok .Always => some 1
  | .ok .Auto => some 2
  | _ => none

def ColorConsumed := mode [toStr "--color-diagnostics",toStr "-o",toStr "--no-color-diagnostics"]
def ColorSeparator := mode [toStr "--color-diagnostics",toStr "--",toStr "--no-color-diagnostics"]
def ColorUnknown := mode [toStr "--color-diagnostics",toStr "--color-diagnostics=bad"]
def ColorSpelling := mode [toStr "-color-diagnostics=never"]

def ColorShown := match (ColorMode.resolved ⟨fun () () => ok true⟩ .Never ()).match with | .ok b => some b | _ => none

/-- A callback that accepts only these errors in this order. -/
def expects : core.ops.function.FnMut (List Nat) Nat Unit :=
  let step (left : List Nat) (e : Nat) : Result (Unit × List Nat) := match left with
    | x :: left => if x = e then ok ((),left) else fail .panic
    | [] => fail .panic
  ⟨⟨fun s e => do let (r,_) ← step s e; ok r⟩,step⟩

def ends (r : Result (Option (input_errors.Terminal Nat))) : Option (Option (Bool × Nat)) :=
  match r.match with
  | .ok none => some none
  | .ok (some (.Error e)) => some (some (false,e))
  | .ok (some (.LimitAfter e)) => some (some (true,e))
  | _ => none

/-- Inputs 0, 1, 2 … of which some fail. -/
def inputs (failed : List Bool) (limit : Std.Usize) (reports : List Nat) :=
  ends (input_errors.finish (core.iter.traits.iterator.IteratorIntoIterArray (core.result.Result Unit Nat) 0#usize) expects
    ⟨failed.mapIdx fun i bad => if bad then .Err i else .Ok ()⟩ limit reports)

def ErrorsFit := inputs [true,false,true] 2#usize [0]
def ErrorsPast := inputs [true,true,true] 2#usize [0,1]
def ErrorsUnlimited := inputs [true,true,true] 0#usize [0,1]

/-- Bad inputs 1 and 3 with bad donors 0, before both, and 2, between them. The option's error is 9. -/
def mixed (option : input_errors.OptionError Nat) (limit : Std.Usize) (reports : List Nat) :=
  ends (do
    let t ← input_errors.finish_rejected (core.iter.traits.iterator.IteratorIntoIterArray (core.result.Result Unit Nat) 0#usize)
      (core.iter.traits.iterator.IteratorIntoIterArray (Std.Usize × core.result.Result Unit Nat) 0#usize) expects option
      ⟨[.Err 1,.Err 3]⟩ ⟨[(0#usize,.Err 0),(1#usize,.Err 2)]⟩ limit reports
    ok (some t))

def DonorsMixed := mixed (.AfterInputs 9) 0#usize [0,1,2]
def DonorsEarly := mixed (.BeforeInputs 9) 2#usize [9,0]

end DiagnosticsCases
