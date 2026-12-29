import DriverLayoutExitMir

/-! Run with the compiled import on LEAN_PATH. For m=true and false use
separate CARGO_TARGET_DIRs and CARGO_PROFILE_DEV_DEBUG=0,
CARGO_PROFILE_DEV_OVERFLOW_CHECKS=$m, CARGO_PROFILE_DEV_DEBUG_ASSERTIONS=$m.
For p=bald-elf-finish and bald-elf-header-symbols:
  cargo +nightly-2026-11-25 rustc --locked --no-default-features --lib -p $p -- --emit=mir=/tmp/$p-$m.mir
  lean -DwarningAsError=true --run verification/DriverLayoutExitCheck.lean $m /tmp/bald-elf-finish-$m.mir /tmp/bald-elf-header-symbols-$m.mir

External drift test for the hand projection. Follow all normal edges,
including conditional drops on each residual path. Panic, unwind, the
semantics of callees and the extraction itself are outside the proof. -/
open LinkReference.Equivalence.DriverLayoutExit

private def body (mir name : String) : Option String := do
  let [_,tail] := mir.splitOn ("\nfn " ++ name ++ "(") | none
  let s :: _ :: _ := tail.splitOn "\n}" | none
  return s

private abbrev Graph := Array String

private def graph (s : String) : Option Graph := do
  let mut out := #[]
  for part in (s.splitOn "\n    bb").tail do
    let line :: rest := part.trimAscii.toString.splitOn "\n" | none
    guard (line == s!"{out.size}: \{" || line == s!"{out.size} (cleanup): \{")
    let some instructions := rest.getLast? | none
    guard (instructions.trimAscii.toString == "}")
    out := out.push (String.intercalate "\n" (rest.dropLast.map (·.trimAscii.toString)))
  return out

private def edges (b : String) : Option (List Nat) := do
  let line ← (b.splitOn "\n").getLast?
  let normal ← (line.splitOn ", unwind").head?
  let es ← (normal.splitOn "bb").tail.mapM fun t =>
    (String.ofList (t.toList.takeWhile Char.isDigit)).toNat?
  guard (!es.isEmpty)
  return es

/-- Stop at the first observed site on every branch. Outside the sites
a normal return may neither assign nor borrow the caller's result. -/
private def frontier (g : Graph) (start : Nat) (cuts : List Nat)
    (finalOutput : Option Nat := none) : Option (List Nat) := do
  let mut seen := []
  let mut todo := [start]
  let mut found := []
  for _ in [:g.size] do
    let some i := todo.head? | break
    todo := todo.tail
    seen := i :: seen
    if cuts.contains i then
      found := i :: found
    else
      let b ← g[i]?
      guard (!b.contains "_0" && !b.contains " as Try>::branch")
      if b == "unreachable;" then continue
      if b == "return;" then
        guard cuts.isEmpty
        found := i :: found
        continue
      let mut es ← edges b
      if finalOutput == some i then
        guard (b.startsWith "switchInt(move " && b.contains " -> [0: bb")
        es := es.take 1
      for j in es do
        if !seen.contains j && !todo.contains j then todo := j :: todo
  guard (todo.isEmpty && !found.isEmpty)
  return found.mergeSort

private def between (s pre post : String) : Option String := do
  let [_,t] := s.splitOn pre | none
  let x :: _ :: _ := t.splitOn post | none
  return x

/-- Match the Try argument to the call, its discriminant to the switch,
and the Break payload to FromResidual, then check cleanup to return. -/
private def gate (g : Graph) (pc : Nat) (source : String) (producer : Option Nat := none) : Option Nat := do
  let b ← g[pc]?
  let arg ← between b " as Try>::branch(move " ")"
  let [out,_] := b.splitOn " = <Result" | none
  let prev ← g[producer.getD (pc-1)]?
  guard (prev.contains (arg ++ " = " ++ source))
  let [test] ← edges b | none
  let d ← g[test]?
  let [tag,_] := d.splitOn " = discriminant(" | none
  let [good,bad,other] ← edges d | none
  guard (d == tag ++ " = discriminant(" ++ out ++ ");\nswitchInt(move " ++ tag ++
    s!") -> [0: bb{good}, 1: bb{bad}, otherwise: bb{other}];" && g[other]? == some "unreachable;")
  let fail ← g[bad]?
  let [payload,_] := fail.splitOn " = move ((" | none
  guard (fail.startsWith (payload ++ " = move ((" ++ out ++
    " as Break).0: std::result::Result<!, anyhow::Error>);\n" ++
    "_0 = <Result<(), anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy " ++
    payload ++ ") -> [return: bb"))
  let [cleanup] ← edges fail | none
  let [_] ← frontier g cleanup [] | none
  return good

open Point

private def incoming (g : Graph) (pcs : List Nat) (final : Nat) : Option Unit := do
  let [res,pol,dep,post,edit,mat,opt,sp,first] := pcs | none
  let sites : List (Point × Nat × String) := [
    (resolution,res,"run("),(policy,pol,"bald_elf_partial_policy::validate("),
    (dependencies,dep,"print_dependencies("),(apply,post,"<{closure@crates/bald-elf-finish/src/lib.rs:374:"),
    (stabs,edit,"discard("),(common,mat,"materialize_all("),(options,opt,"build("),
    (sparse,sp,"LayoutPrepopulate::start_sparse("),(compute,first,"")]
  let rel ← g[final-1]?
  let line ← (rel.splitOn "\n").getLast?
  let [test,_] := line.splitOn " = OutputKind::is_relocatable(" | none
  guard ((← g[final]?).startsWith ("switchInt(move " ++ test ++ ")"))
  for (point,pc,name) in sites.dropLast do
    let ok ← gate g pc name (if point == apply then some (post-3) else none)
    let actual ← frontier g ok pcs (some final)
    let expected := sites.filterMap fun (p,i,_) => if (next point).contains p then some i else none
    guard (actual == expected)

private def dispatchCheck (g : Graph) (first layout flag : Nat) : Option Unit := do
  let r := fun n => "_" ++ toString (layout + n)
  let f := "_" ++ toString flag
  let pc := fun n => "bb" ++ toString (first + n)
  let call := "<{closure@crates/bald-elf-finish/src/lib.rs:565:23: 565:38} as FnMut<(&Options<'_>, Option<PreLayout<'_>>)>>::call_mut"
  let start ← g[first]?
  let opts ← between start ("\n" ++ r 6 ++ " = &") ";"
  let closure ← between start ("\n" ++ r 4 ++ " = &mut ") ";"
  let pre ← between start ("\n" ++ r 7 ++ " = move ") ";"
  guard (g.any fun b => b.contains (pre ++ " = copy (") &&
    b.contains "as Continue).0: bald_elf_finish_resolution::resolution::ResolutionOutput" &&
    b.contains ".2: std::option::Option<bald_layout_bin_types::PreLayout")
  guard (start.contains (r 5 ++ " = (copy " ++ r 6 ++ ", move " ++ r 7 ++ ");"))
  guard (start.contains (r 3 ++ " = " ++ call ++ "(move " ++ r 4 ++ ", move " ++ r 5 ++ ") -> [return: " ++ pc 1 ++ ","))
  guard ((← g[first+1]?) == f ++ " = const true;\n" ++ r 8 ++ " = discriminant(" ++ r 3 ++
    ");\nswitchInt(move " ++ r 8 ++ ") -> [1: " ++ pc 3 ++ ", 0: " ++ pc 2 ++ ", otherwise: bb5];")
  guard ((← g[first+2]?) == f ++ " = const false;\n" ++ r 15 ++ " = move " ++ r 3 ++
    ";\n" ++ r 2 ++ " = move " ++ r 15 ++ ";\ngoto -> " ++ pc 6 ++ ";")
  guard ((← g[first+3]?).startsWith (r 10 ++ " = &mut " ++ opts ++ ";\n" ++ r 9 ++ " = drop_patch_room(copy " ++ r 10 ++
    ", copy _112) -> [return: " ++ pc 4 ++ ","))
  guard ((← g[first+4]?) == "switchInt(move " ++ r 9 ++ ") -> [0: " ++ pc 2 ++ ", otherwise: " ++ pc 5 ++ "];")
  let retry ← g[first+5]?
  guard (retry.startsWith (r 11 ++ " = &mut " ++ closure ++ ";\n" ++
    r 13 ++ " = &" ++ opts ++ ";\n" ++ r 14 ++ " = Option::<PreLayout<'_>>::None;\n" ++
    r 12 ++ " = (copy " ++ r 13 ++ ", move " ++ r 14 ++ ");\n" ++
    r 2 ++ " = " ++ call ++ "(move " ++ r 11 ++ ", move " ++ r 12 ++ ") -> [return: bb"))
  let [join] ← edges retry | none
  guard ((← g[join]?) == "goto -> " ++ pc 6 ++ ";")
  let good ← gate g (first+6) ("move " ++ r 15) (some (first+2))
  guard (good == first+8)
  let moved ← g[good]?
  guard (moved.startsWith (r 18 ++ " = move ((" ++ r 1 ++ " as Continue).0: bald_layout_types::Layout<'_>);") &&
    moved.contains (r 0 ++ " = move " ++ r 18 ++ ";\nswitchInt(copy " ++ f ++ ") -> [0: " ++ pc 11 ++ ","))
  guard ((← frontier g good [first+12]) == [first+12])
  let valid ← gate g (first+12) "validate_debug("
  guard ((← frontier g valid [first+22]) == [first+22])
  guard ((← g[first+20]?).contains (r 29 ++ " = RequiredSymbols::<'_>::finish("))
  let convert := "Result::<(), String>::map_err::<anyhow::Error, fn(String) -> anyhow::Error {resolution::<String>}>(move " ++
    r 29 ++ ", resolution::<String>)"
  let tail ← gate g (first+22) convert
  guard ((← g[tail]?).contains "Timer::phase(")

private def room (g : Graph) : Bool :=
  frontier g 0 [8] == some [8] &&
  g[8]? == some "_11 = copy _4;\nswitchInt(move _11) -> [0: bb12, otherwise: bb9];" &&
  g[9]? == some ("_13 = copy ((*_3).27: bald_layout_control::Incremental);\n" ++
    "_12 = Incremental::enabled(move _13) -> [return: bb10, unwind continue];") &&
  g[10]? == some "switchInt(move _12) -> [0: bb12, otherwise: bb11];" &&
  g[12]? == some "_0 = const false;\ngoto -> bb14;" && g[14]? == some "return;"

/-- Whole-function drift guards cover captures, skipped arms, and the
instructions omitted by the normal-edge projection. Check the mutations
against the structural test alone, independently of the fingerprints. -/
def main (args : List String) : IO Unit := do
  let [mode,file,header] := args | throw (IO.userError "expected MODE FINISH.mir HEADER.mir")
  unless mode == "true" || mode == "false" do throw (IO.userError "expected true or false")
  let mir ← IO.FS.readFile file
  let some s := body mir "finish_link_expanded" | throw (IO.userError "finish")
  let some c := body mir "finish_link_expanded::{closure#33}" | throw (IO.userError "compute")
  let some h := body (← IO.FS.readFile header) "drop_patch_room" | throw (IO.userError "room")
  let some g := graph s | throw (IO.userError "finish blocks")
  let some gh := graph h | throw (IO.userError "room blocks")
  let (pcs,final,first,layout,flag,expected) := if mode == "true" then
    ([349,354,379,389,431,438,471,522,550],479,550,954,1746,4671758136505844174)
  else
    ([344,349,374,384,426,433,466,516,543],474,543,942,1732,6651636269069428177)
  unless (incoming g pcs final).isSome do throw (IO.userError "incoming gates")
  unless (dispatchCheck g first layout flag).isSome do throw (IO.userError "layout dispatch")
  unless room gh do throw (IO.userError "disabled retry")
  unless c.contains "_0 = bald_elf_header_symbols::compute(" &&
      s.contains s!"debug layout => _{layout};" && hash s == expected &&
      hash c == 4998711223126039496 && hash h == 5252864041011650011 do
    throw (IO.userError s!"MIR drift {hash s} {hash c} {hash h}")
  let corrupt := fun (i : Nat) (needle : String) =>
    g.set! i (g[i]!.replace needle "wrong")
  if (incoming (corrupt (pcs[3]! + 3) "from_residual(copy") pcs final).isSome then
    throw (IO.userError "lost post-resolution residual")
  for (offset,needle) in [(0," = (copy "),(4,"0: bb"),(5,"::None"),(8,"as Continue"),(9,"as Break"),
      (15,"from_residual(copy"),(21,"map_err")] do
    if (dispatchCheck (corrupt (first+offset) needle) first layout flag).isSome then
      throw (IO.userError s!"missed mutation at bb{first+offset}")
  if room (gh.set! 12 "_0 = const true;\ngoto -> bb14;") then
    throw (IO.userError "accepted retry on disabled incremental")
  IO.println s!"layout exit ({mode}): 11 Try gates, dispatch, disabled retry and mutation controls passed"
