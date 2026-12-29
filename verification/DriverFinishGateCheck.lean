import DriverFinishGate
import Std.Data.HashMap

/-! Drift check for rustc 1.100.0 normal MIR. From the repository root,
for each of yes/no and each of bald-elf-finish-resolution, bald-elf-finish:

    CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 RUSTFLAGS="-Cdebug-assertions=$m -Coverflow-checks=$m" cargo rustc --locked --lib --no-default-features -p "$crate" -- --emit=mir=/tmp/$crate-$m.mir
    lean -DwarningAsError=true --run verification/DriverFinishGateCheck.lean "$m" /tmp/bald-elf-finish-resolution-$m.mir /tmp/bald-elf-finish-$m.mir

The normal successors, not unwind edges, implement the projection.
Check that each Break moves the same error to _0 and can only exit via
cleanup. The graph overapproximates drop flags and enum discriminants,
so an impossible discriminant can also reach unreachable. -/
namespace DriverFinishGateCheck
open LinkReference.Equivalence.DriverFinishGate

private def tag : Flow Unit Unit → String
  | .next _ => "0"
  | .stop _ => "1"

abbrev Blocks := Std.HashMap Nat String

def body (mir name : String) : Option Blocks := do
  let [_,tail] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  let s :: _ :: _ := tail.splitOn "\n}" | none
  let mut blocks : Blocks := {}
  for part in (s.splitOn "\n    bb").drop 1 do
    let [label,rest] := part.splitOn ": {\n" | none
    if label.endsWith "(cleanup)" then continue
    let pc ← label.toNat?
    guard (!blocks.contains pc)
    let b :: _ :: _ := rest.splitOn "\n    }" | none
    blocks := blocks.insert pc b.trimAscii.toString
  return blocks

def number (s pre : String) : Option Nat := do
  let [_,tail] := s.splitOn pre | none
  (tail.takeWhile Char.isDigit).toString.toNat?

def lastLine (s : String) : String :=
  ((s.splitOn "\n").getLast?.getD "").trimAscii.toString

/-- Memoize completed drop tails. Cycles, extra calls and writes to
the return slot are rejected, including on either side of a flag. -/
def cleanup (bs : Blocks) (pc : Nat) (done : List Nat) : Nat → Option (List Nat)
  | 0 => none
  | fuel+1 => do
    if done.contains pc then return done
    let b ← bs[pc]?
    let last := lastLine b
    for line in (b.splitOn "\n").dropLast do
      guard (!line.contains "_0 =" && (line.endsWith " = const false;" ||
        line.endsWith " = const true;" || line.contains " = discriminant("))
    let mut seen := done
    if last.startsWith "drop(" then
      seen ← cleanup bs (← number last "return: bb") seen fuel
    else if last.startsWith "goto -> bb" then
      seen ← cleanup bs (← number last "goto -> bb") seen fuel
    else if last.startsWith "switchInt(" then
      let arms := (last.splitOn ": bb").drop 1
      guard (!arms.isEmpty)
      for arm in arms do
        let next ← (arm.takeWhile Char.isDigit).toString.toNat?
        seen ← cleanup bs next seen fuel
    else
      guard (last == "return;" || last == "unreachable;")
    return pc :: seen

/-- Follow the call destination through Try, switch and both payload
moves. Return the Continue block and its payload local to the next check. -/
def trySite (bs : Blocks) (site : Nat) (dst : String) : Option (Nat × String) := do
  let test := lastLine (← bs[site]?)
  guard (test.contains (" as Try>::branch(move " ++ dst ++ ") ->"))
  let [flow,_] := test.splitOn " = " | none
  let sw ← bs[← number test "return: bb"]?
  let [tag,_] := sw.splitOn " = " | none
  let next := "[" ++ DriverFinishGateCheck.tag (branch (.ok ())) ++ ": bb"
  let stop := ", " ++ DriverFinishGateCheck.tag (branch (.error ())) ++ ": bb"
  guard (sw.startsWith (tag ++ " = discriminant(" ++ flow ++ ");\n        switchInt(move " ++ tag ++ ") -> " ++ next))
  let ok ← number sw next
  let bad ← bs[← number sw stop]?
  let [residual,ret] := bad.splitOn "\n        _0 = <Result" | none
  let [err,source] := residual.splitOn " = move " | none
  guard (source == "((" ++ flow ++ " as Break).0: std::result::Result<!, anyhow::Error>);" &&
    ret.contains (" as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy " ++ err ++ ") ->"))
  let exits ← cleanup bs (← number ret "return: bb") [] 256
  guard (exits.any fun n => bs[n]? == some "return;")
  let good ← bs[ok]?
  let [value,_] := good.splitOn (" = move ((" ++ flow ++ " as Continue).0:") | none
  guard (!(value.contains "\n"))
  return (ok,value)

def gate (bs : Blocks) (pc : Nat) (callee : String) : Option (Nat × String) := do
  let call := lastLine (← bs[pc]?)
  guard (call.contains callee)
  let [dst,_] := call.splitOn " = " | none
  trySite bs (← number call "return: bb") dst

def has (bs : Blocks) (pc : Nat) (parts : List String) : Bool :=
  bs[pc]?.any fun s => parts.all (s.contains ·)

def withoutGc (mir : String) : Option Unit := do
  let mid ← body mir "run::{closure#9}"
  guard (has mid 14 ["_3 = resolve_mid(", "return: bb15,"] &&
    has mid 15 ["discriminant((_1.12: resolution::GcWork", "switchInt(move _24) -> [0: bb17,"] &&
    has mid 17 ["_78 = move _3;", "WithoutGc(move _78)", "_0 = Result::<ResolveArm<'_>, anyhow::Error>::Ok(move _77)"])
  let b ← body mir "run"
  let arm ← trySite b 99 "_190"
  let pre ← trySite b arm.1 "_196"
  guard (arm == (101,"_193") && pre == (104,"_199"))
  guard (has b 98 ["_158 = bald_join::join::<", "return: bb99,"] &&
    has b 99 ["_156 = move (_158.0:", "_157 = move (_158.1:", "_190 = move _156;",
      "as Try>::branch(move _190)"] &&
    has b 100 ["discriminant(_189)", "[0: bb101,"] &&
    has b 101 ["_193 = move ((_189 as Continue)", "_188 = move _193;", "_196 = move _157;",
      "as Try>::branch(move _196)"] &&
    has b 103 ["discriminant(_195)", "[0: bb104,"] &&
    has b 104 ["_199 = move ((_195 as Continue)", "_194 = move _199;", "return: bb106,"] &&
    has b 106 ["_212 = discriminant(_188)", "switchInt(move _212) -> [0: bb107,"] &&
    has b 107 ["_231 = move ((_188 as WithoutGc).0:", "_234 = &mut _136;", "_235 = (copy _1, copy _231);"])
  let (ok,a) ← gate b 107 "as FnMut<(&Par, ResolveMid<'_>)>>::call_mut(move _234, move _235)"
  guard (has b ok ["_239 = Option::<GcMarking<'_>>::None;", "_211 = (copy " ++ a ++ ", move _239);", "goto -> bb120;"] &&
    has b 120 ["_209 = move (_211.0:", "_210 = move (_211.1:", "_240 = discriminant(_210);",
      "switchInt(move _240) -> [1: bb121, 0: bb162,"] &&
    has b 162 ["Timer::phase(", "return: bb163,"] && has b 163 ["metadata_resolved()"])

def binder (mir : String) : Option Unit := do
  let b ← body mir "run::{closure#7}"
  let (ok,a) ← gate b 19 " = resolve_finish(copy _2,"
  guard (has b ok ["_20 = move " ++ a ++ ";", "0: bb37,"] &&
    has b 37 ["_75 = &mut _20;", "default_bounds(move _74, copy _75,", "return: bb38,"] &&
    has b 38 ["return: bb39,"] && has b 39 ["0: bb43,"] &&
    has b 43 ["is_empty(", "return: bb44,"] && has b 44 ["otherwise: bb57"] &&
    has b 57 ["_121 = &mut _20;", "return: bb58,"] &&
    has b 58 ["apply_common_provides(copy _121,", "return: bb59,"] &&
    has b 59 ["0: bb63,"] && has b 63 ["is_empty(", "return: bb64,"] &&
    has b 64 ["otherwise: bb70"] && has b 70 ["0: bb72,"] &&
    has b 72 ["_139 = &mut _20;", "bald_script_rejected::install(move _138, copy _139)", "return: bb73,"] &&
    has b 73 ["0: bb78,"] && has b 78 ["_146 = move _20;", "::Ok(move _146)", "goto -> bb81;"] &&
    b[81]? == some "return;")

/-- Disabling overflow checks removes four blocks and seven locals
before dedup_comdats, then one more block and two more locals before
the resolution request. Use the same profile for the entire caller. -/
def caller (checked : Bool) (mir : String) : Option Unit := do
  let gc ← body mir "finish_link_expanded::{closure#4}"
  guard (has gc 0 ["LayoutArgs).1: bool)", "switchInt(move _3) -> [0: bb1,"] &&
    has gc 1 ["_4 = GcWork::<'_>::Disabled;", "::Ok(move _4)"])
  let b ← body mir "finish_link_expanded"
  let pc := fun n : Nat => if checked then n else n - (if n < 200 then 4 else 5)
  let reg := fun n : Nat => "_" ++ toString (if checked then n else n - (if n < 300 then 7 else 9))
  guard (has b (pc 121) [s!"{reg 216} = dedup_comdats::<", s!"return: bb{pc 122},"] &&
    has b (pc 122) [s!"{reg 213} = move ({reg 216}.0:", s!"{reg 214} = move (({reg 216}.1:",
      s!"{reg 215} = move (({reg 216}.1:", s!"{reg 227} = move {reg 213};"])
  guard ((← trySite b (pc 122) (reg 227)) == (pc 124,reg 230))
  guard (has b (pc 124) [s!"{reg 223} = copy ({reg 230}.0:", s!"{reg 225} = copy ({reg 230}.2:",
      s!"return: bb{pc 126},"] &&
    has b (pc 126) [s!"return: bb{pc 127},"] && has b (pc 127) ["is_empty(", s!"return: bb{pc 128},"] &&
    has b (pc 128) [s!"otherwise: bb{pc 137}"] && has b (pc 137) [s!"return: bb{pc 138},"] &&
    has b (pc 138) [s!"{reg 258} = move {reg 214};"])
  guard ((← trySite b (pc 138) (reg 258)) == (pc 140,reg 261))
  guard (has b (pc 140) [s!"{reg 256} = move {reg 261};", s!"{reg 263} = move {reg 215};"])
  guard ((← trySite b (pc 140) (reg 263)) == (pc 143,reg 266))
  guard (has b (pc 143) [s!"{reg 255} = (move {reg 256}, copy {reg 266});",
      s!"{reg 253} = move ({reg 255}.0:", s!"{reg 254} = move ({reg 255}.1:"] &&
    has b (pc 347) [s!"{reg 613} = move {reg 253};", s!"{reg 614} = move {reg 223};", s!"return: bb{pc 348},"] &&
    has b (pc 348) [s!"{reg 617} = move {reg 254};", s!"{reg 456} = ResolutionRequest::",
      s!"phase1: move {reg 613},", s!"discarded: move {reg 614}, gc_work: move {reg 617}"])
  let (ok,out) ← gate b (pc 348) s!" = run(copy _1, copy _2, copy _3, move {reg 456})"
  guard (has b ok [s!"{reg 451} = copy ({out}.0:", s!"{reg 452} = copy ({out}.1:",
      s!"{reg 453} = copy ({out}.2:", s!"{reg 623} = &{reg 452};", s!"return: bb{pc 353},"] &&
    has b (pc 353) [s!"validate(copy _112, copy {reg 623},"])

end DriverFinishGateCheck
open DriverFinishGateCheck

def main (args : List String) : IO Unit := do
  let [mode,inner,outer] := args | throw (IO.userError "expected yes/no, resolution MIR and finish MIR")
  unless mode == "yes" || mode == "no" do throw (IO.userError "invalid profile")
  let checked := mode == "yes"
  let resolution ← IO.FS.readFile inner
  let finish ← IO.FS.readFile outer
  unless (binder resolution).isSome do throw (IO.userError "resolve_finish closure mismatch")
  unless (withoutGc resolution).isSome do throw (IO.userError "WithoutGc mismatch")
  if (caller (!checked) finish).isSome then throw (IO.userError "accepted opposite profile")
  unless (caller checked finish).isSome do throw (IO.userError "finish_link_expanded mismatch")
  for (old,new) in [("branch(move _22)", "branch(move _23)"),
      ("from_residual(copy _47)", "from_residual(copy _46)"),
      ("_20 = move _48;", "_20 = move _3;"),
      ("copy _121, copy _122", "copy _123, copy _122")] do
    if (binder (resolution.replace old new)).isSome then throw (IO.userError ("accepted " ++ old))
  for (old,new) in [("WithoutGc(move _78)", "WithoutGc(move _3)"),
      ("_196 = move _157;", "_196 = move _156;"),
      ("copy _1, copy _231", "copy _1, copy _219"),
      ("0: bb118, 1: bb119", "0: bb119, 1: bb118"),
      ("from_residual(copy _237)", "from_residual(copy _192)"),
      ("drop(_205) -> [return: bb405", "drop(_205) -> [return: bb118"),
      ("copy _238, move _239", "copy _238, move _210")] do
    if (withoutGc (resolution.replace old new)).isSome then throw (IO.userError ("accepted " ++ old))
  let changes := if checked then
    [("_227 = move _213;", "_227 = move _214;"),
      ("branch(move _455)", "branch(move _454)"),
      ("from_residual(copy _619)", "from_residual(copy _229)"),
      ("_452 = copy (_620.1:", "_452 = copy (_620.2:")]
  else
    [("_220 = move _206;", "_220 = move _207;"),
      ("branch(move _446)", "branch(move _445)"),
      ("from_residual(copy _610)", "from_residual(copy _222)"),
      ("_443 = copy (_611.1:", "_443 = copy (_611.2:")]
  for (old,new) in changes do
    if (caller checked (finish.replace old new)).isSome then throw (IO.userError ("accepted " ++ old))
  IO.println s!"Finish gate MIR ({mode}), opposite profile and 15 negative controls passed"
