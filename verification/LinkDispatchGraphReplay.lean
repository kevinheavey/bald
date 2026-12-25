import LinkDispatchSites
import LinkTransactionSites

open LinkDispatch LinkDispatch.Graph

abbrev Result := Except String
abbrev Choices := List (Nat × String)

private def bb (s : String) : Result Nat := do
  unless s.startsWith "bb" do throw s
  let some n := (s.drop 2).toNat? | throw s
  return n

private def successors (term : String) : Result (List (String × Nat)) := do
  if term == "return;" || term == "unreachable;" then return []
  if term.startsWith "goto -> " && term.endsWith ";" then
    return [("", ← bb ((term.drop 8).dropEnd 1 |>.toString))]
  let [op, tail] := term.splitOn " -> [" | throw term
  unless tail.endsWith "];" do throw term
  let targets := (tail.dropEnd 2 |>.toString).splitOn ", "
  if op.startsWith "switchInt(" then
    targets.mapM fun arm => do
      let [key, dest] := arm.splitOn ": " | throw arm
      unless key == "otherwise" || key.toNat?.isSome do throw arm
      return (key, ← bb dest)
  else
    let [normal, unwind] := targets | throw term
    let [tag, dest] := normal.splitOn ": " | throw term
    unless (tag == "return" || tag == "success") &&
        (unwind == "unwind continue" || unwind == "unwind unreachable" || unwind.startsWith "unwind: bb") do throw term
    return [("", ← bb dest)]

private def parseRegion {E : Type} (mir name : String) (receiver : Option String)
    (sites : List (Nat × String × E)) (arms : List (Nat × String × E))
    (start : Nat) (stop : List Nat) (iteration : Bool) (forced : Choices) : Result (Code E) := do
  let bodies := (mir.splitOn "\nfn ").drop 1 |>.filter fun item =>
    let header := (item.splitOn "\n").head!
    match receiver with
    | none => header.startsWith (name ++ "(")
    | some arg => (header.splitOn (">::" ++ name ++ "(" ++ arg)).length == 2
  let [rest] := bodies | throw s!"function {name}"
  let body := (rest.splitOn "\n}").head!
  let mut code : Code E := []
  let mut choices : Choices := []
  let mut expected := 0
  for chunk in (body.splitOn "\n    bb").drop 1 do
    let header :: lines := chunk.splitOn "\n" | throw chunk
    let cleanup := header.endsWith " (cleanup): {"
    let some pc := (header.takeWhile Char.isDigit).toNat? | throw header
    unless pc == expected do throw s!"unexpected block {pc}"
    expected := expected + 1
    if cleanup then continue
    unless header == s!"{pc}: " ++ "{" do throw header
    let some term := (lines.takeWhile (· != "    }")).getLast? | throw header
    let mut events := []
    if let some (snippet, event) := sites.lookup pc then
      unless (chunk.splitOn snippet).length > 1 do throw s!"missing {name} block {pc}: {snippet}"
      events := [event]
    let mut edges := []
    for (arm, dest) in ← successors term.trimAscii.toString do
      choices := (pc, arm) :: choices
      if !stop.contains pc && (forced.lookup pc).getD arm == arm then
        let es := arms.filterMap fun (n, key, e) =>
          if n == pc && key == arm then some e else none
        -- Reserve 0 for entry and 1 for the iterator exit. An iterator region returns as soon as
        -- it would enter the same header a second time.
        let target := if iteration && dest == start then 1 else dest+2
        edges := (target, es) :: edges
    code := (pc+2, ⟨events, stop.contains pc || term.trimAscii.toString == "return;", edges⟩) :: code
  unless (code.lookup (start+2)).isSome && stop.all (fun n => (code.lookup (n+2)).isSome) &&
      sites.all (fun s => (code.lookup (s.1+2)).isSome) &&
      arms.all (fun (n, k, _) => choices.contains (n, k)) &&
      forced.all choices.contains &&
      code.all (fun b => b.2.edges.all (fun e => e.1 == 1 || (code.lookup e.1).isSome)) do
    throw s!"invalid labels or edges for {name}"
  return (0,⟨[],false,[(start+2,[])]⟩) :: (1,⟨[],true,[]⟩) :: code

private def parse (mir name : String) (labels : Labels) (forced : Choices) : Result (Code Event) :=
  parseRegion mir name none labels.sites labels.arms 0 [] false forced

private def transactions (dir : System.FilePath) : IO Unit := do
  let mut sources := []
  for r in LinkTransaction.regions do
    let mir ← match sources.lookup r.crate with
      | some src => pure src
      | none => IO.FS.readFile (dir / (r.crate ++ ".mir"))
    if (sources.lookup r.crate).isNone then sources := (r.crate, mir) :: sources
    let reader := parseRegion mir r.name r.receiver r.sites r.arms r.start r.stop r.iteration
    let gs ← IO.ofExcept (r.choices.mapM reader)
    unless check gs r.table do throw (IO.userError s!"inexact transaction table for {r.name}")
    if check gs r.table.tail || check gs ([.rollback, .rollback] :: r.table) then
      throw (IO.userError s!"accepted changed transaction table for {r.name}")
  IO.println s!"Lean checked {LinkTransaction.regions.length} transaction tables against rustc MIR."

private def audit (mir name : String) (labels : Labels) (table : List Trace)
    (variants : List Choices := [[]]) : IO Unit := do
  let gs ← IO.ofExcept (variants.mapM (parse mir name labels))
  unless check gs table do throw (IO.userError s!"inexact dispatch table for {name}")
  if check gs table.tail || check gs ([.classify, .classify] :: table) then
    throw (IO.userError s!"accepted a modified table for {name}")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected MIR directory")
  let dir := System.FilePath.mk path
  transactions dir
  let fast ← IO.FS.readFile (dir / "fast-relink.mir")
  let elf ← IO.FS.readFile (dir / "elf-relink.mir")
  let driver ← IO.FS.readFile (dir / "elf-driver.mir")
  -- is_err() and the later discriminant inspect the same patch Result.
  audit fast "complete_fast_relink_mode" modeLabels Mir.mode
    [[(24,"0"), (27,"0")], [(24,"otherwise"), (27,"1")]]
  audit fast "complete_fast_relink_mode::{closure#2}" publishLabels Mir.publish
  audit elf "complete" completeLabels Mir.complete
  audit elf "complete::{closure#0}" postLabels Mir.post
  audit driver "link" outerLabels Mir.outer
  audit driver "fast_relink" fastLabels Mir.fast
  audit driver "link_inner" innerLabels Mir.inner
  audit driver "link_full" fullLabels Mir.full
  for r in debugRegions do
    let read := fun src => parseRegion src r.name none r.sites r.arms r.start r.stop r.iteration []
    let g ← IO.ofExcept (read driver)
    unless check [g] r.table do
      throw (IO.userError s!"inexact debug table for {r.name} from {r.start}")
    if check [g] r.table.tail || check [g] ([.run, .run] :: r.table) then
      throw (IO.userError s!"accepted altered debug table for {r.name}")
    if r.table == Overlap.route then
      let changed := driver.replace "[0: bb34, otherwise: bb29]" "[0: bb29, otherwise: bb34]"
      let bad ← IO.ofExcept (read changed)
      if check [bad] r.table then throw (IO.userError "missed swapped debug error test")
  audit driver "link_expanded::{closure#2}" expandedLabels Mir.expanded
  -- Both pool tests inspect the same FastRelinkCheck.
  let staged := fun t v => audit driver "link_full_two_stage" stagedLabels t v
  staged Mir.precreated [[(16,"0"), (19,"otherwise"), (42,"otherwise"), (45,"0")]]
  staged Mir.bootstrap [[(16,"otherwise"), (19,"0"), (42,"1"), (45,"otherwise")]]
  staged Mir.completed [[(16,"otherwise"), (19,"0"), (42,"otherwise"), (45,"0")]]
  -- Keep the labels and table fixed. The independent reader must notice
  -- a new return path as well as fail closed on an unknown terminator.
  let changed := driver.replace "[1: bb35, 0: bb36," "[1: bb36, 0: bb35,"
  let graph ← IO.ofExcept (parse changed "link_inner" innerLabels [])
  if check [graph] Mir.inner then throw (IO.userError "missed swapped fast result")
  let malformed := driver.replace "switchInt(move _50) -> [1: bb35" "unknown() -> [1: bb35"
  if let .ok _ := parse malformed "link_inner" innerLabels [] then
    throw (IO.userError "accepted unsupported MIR terminator")
  IO.println "Lean checked all 19 dispatch tables against rustc MIR and rejected 38 altered tables and three MIR edits."
