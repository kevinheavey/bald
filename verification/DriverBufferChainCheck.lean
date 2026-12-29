import DriverBufferChain

/-! External drift and control check for the hand projection. Run from the
root with the compiled imports on LEAN_PATH. For m=true and m=false use
separate targets and CARGO_PROFILE_DEV_DEBUG=0, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$m,
CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$m with
  cargo +nightly-2026-11-25 rustc --locked --no-default-features --lib -p bald-output -- --emit=mir=/tmp/output-$m.mir
  lean -DwarningAsError=true --run verification/DriverWriterShortcutCheck.lean /tmp/output-$m.mir
  lean -DwarningAsError=true --run verification/DriverBufferChainCheck.lean $m /tmp/output-$m.mir

The structural check follows normal Try edges, including residual moves.
Whole-body fingerprints also detect drift in captures, disabled arms,
drops and other instructions omitted from the projection. They are
regression guards, not a proof of the semantics of rustc or callees. -/
open LinkReference.Equivalence.DriverProductionObserve.BufferChain

private def body (mir name : String) : Option String := do
  let [_,tail] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  let s :: _ :: _ := tail.splitOn "\n}" | none
  return s

private def block (s : String) (pc : Nat) : Option String := do
  let [_,tail] := s.splitOn s!"\n    bb{pc}: \{\n" | none
  let b :: _ :: _ := tail.splitOn "\n    }" | none
  return b

private def reg (n : Nat) := "_" ++ toString n

/-- Read a unique decimal operand, including its delimiter. -/
private def number (s pre post : String) : Option Nat := do
  let [_,rest] := s.splitOn pre | none
  let n :: _ :: _ := rest.splitOn post | none
  n.toNat?

/-- Return the Continue successor and the local consumed by Try. Check
the other edge constructs the caller's residual from this very Break. -/
private def gate (s : String) (pc : Nat) : Option (Nat × Nat) := do
  let b ← block s pc
  let arg ← number b " as Try>::branch(move _" ")"
  let some line := (b.splitOn "\n").getLast? | none
  let out ← number line "        _" " = <Result"
  let discr ← number line "return: bb" ","
  let d ← block s discr
  let tag ← number d "        _" " = discriminant"
  guard (d.startsWith ("        " ++ reg tag ++ " = discriminant(" ++ reg out ++
    ");\n        switchInt(move " ++ reg tag ++ ") -> [0: bb"))
  let ok ← number d "[0: bb" ","
  let err ← number d ", 1: bb" ","
  let bad ← block s err
  let payload ← number ((bad.splitOn "\n").head!) "        _" (" = move ((" ++ reg out ++ " as Break).0:")
  guard (bad.contains "\n        _0 = <Result" &&
    bad.contains ("::from_residual(copy " ++ reg payload ++ ") ->"))
  return (ok,arg)

private def moved (s : String) (pc : Nat) : Option (Nat × Nat) := do
  let (ok,arg) ← gate s pc
  let fromReg ← number (← block s pc) (reg arg ++ " = move _") ";"
  return (ok,fromReg)

private def parallel (s : String) : Option Unit := do
  let call ← block s 62
  guard (call.contains "_130 = bald_join::join::<" &&
    call.contains "(copy _1, copy _18, move _131, copy _120) -> [return: bb63,")
  let start ← block s 63
  guard (start.contains "_126 = move ((_130.0:" && start.contains "_127 = move ((_130.0:" &&
    start.contains "_129 = move (_130.1:")
  let (a,x) ← moved s 63
  let (b,y) ← moved s a
  let (c,z) ← moved s b
  guard (c == 72 && [x,y,z] == parallelChecks.map fun
    | .content => 126 | .dynamic => 127 | .tables => 129)

private def outer (s : String) (checked : Bool) : Option Unit := do
  -- The unchecked build eliminates eleven preceding blocks and locals.
  let sub := if checked then 0 else 11
  let n := fun i : Nat => i - sub
  let call ← block s (n 147)
  guard (call.contains (reg (n 279) ++ " = map_output(copy _1,") &&
    call.contains s!"return: bb{n 148},")
  let (a,alloc) ← gate s (n 148)
  guard (alloc == n 279 && a == n 150)
  let returns := fun i j => (block s (n i)).any (·.contains s!"return: bb{n j},")
  guard (returns 150 153 && returns 153 154 && returns 154 155)
  guard ((← block s (n 153)).contains (reg (n 307) ++ " = Par::in_place_scope::"))
  let pair ← block s (n 154)
  guard (pair.contains (reg (n 305) ++ " = move (" ++ reg (n 307) ++ ".0:") &&
    pair.contains (reg (n 306) ++ " = move (" ++ reg (n 307) ++ ".1:"))
  let (b,x) ← moved s (n 155)
  guard (b == n 157 && returns 157 159 && returns 159 160)
  let (c,y) ← moved s (n 160)
  guard (c == n 162 && [x,y] == scopeChecks.map fun
    | .finish => n 305 | .written => n 306)
  -- shrink = None and hash_id = false
  guard ((← block s c).contains s!", 0: bb{n 172}," &&
    (← block s (n 172)).contains s!"[0: bb{n 173}," && returns 173 174 && returns 174 175)
  guard ((← block s (n 174)).contains (reg (n 372) ++ " = write_elf_headers(copy _1, copy " ++
    reg (n 343) ++ ","))
  guard ((← gate s (n 175)) == (n 178,n 372))

private def valid (checked : Bool) (mir : String) : Option Unit := do
  let inner ← body mir "write_inner"
  let par ← body mir "write_parallel"
  outer inner checked
  parallel par
  let scope ← body mir "write_inner::{closure#10}"
  let tail ← body mir "write_parallel::{closure#11}"
  let first ← body mir "write_parallel::{closure#12}"
  let apply ← body mir "write_parallel::{closure#12}::{closure#2}"
  guard ((← block scope 10).contains "_11 = write_parallel(copy _52, move _12) -> [return: bb11," &&
    (← block scope 11).contains "PopulatingMap::finish(move _49) -> [return: bb12," &&
    (← block scope 12).contains "_50 = move _11;\n        _0 = (move _48, move _50);")
  guard (par.contains "split_at_mut(copy _3, move _27)" &&
    first.contains ">>::call(copy _126, move _13)" && apply.contains "RelAddends::apply_noting::<" &&
    first.contains "_67 = write_auxiliary_remapped(copy _2, copy _152," &&
    tail.contains "_0 = write_tail(copy _2, move _3, copy _63)")
  guard (hash inner == (if checked then 5571281833674852948 else 15002228341235489306) &&
    hash scope == 14555977555736881107 && hash par == 9095299543926008323 &&
    hash tail == 11525746365489401332 && hash first == 11580544551237381328 &&
    hash apply == 245831912819969377)

def main (args : List String) : IO Unit := do
  let [mode,path] := args | throw (IO.userError "expected true/false and bald-output MIR path")
  unless mode == "true" || mode == "false" do throw (IO.userError "unknown profile")
  let checked := mode == "true"
  let mir ← IO.FS.readFile path
  unless (valid checked mir).isSome do throw (IO.userError "buffer MIR mismatch")
  for (name,pin) in [("bald-join",16977830653483185225),("bald-output-populate-write",4806730156554620612),
      ("bald-output-plt",15143266468669825518)] do
    unless hash (← IO.FS.readFile ("crates/" ++ name ++ "/src/lib.rs")) == (pin : UInt64) do
      throw (IO.userError ("changed dependency " ++ name))
  if (valid (!checked) mir).isSome then throw (IO.userError "accepted opposite profile")
  for (a,b) in [("map_output(copy _1","other(copy _1"),("move _131, copy _120","copy _120, move _131"),
      ("_149 = move _126","_149 = move _127"),("0: bb69, 1: bb70","0: bb70, 1: bb69"),
      ("from_residual(copy _159)","from_residual(copy _151)"),
      ("_0 = (move _48, move _50)","_0 = (move _50, move _48)"),
      ("write_auxiliary_remapped(","skip("),("write_tail(copy _2","skip(copy _2"),
      ("write_elf_headers(copy _1,","skip(copy _1,")] do
    if (valid checked (mir.replace a b)).isSome then throw (IO.userError ("accepted mutation " ++ a))
  IO.println s!"Buffer chain, overflow/debug {mode}, opposite profile and nine mutations passed"
