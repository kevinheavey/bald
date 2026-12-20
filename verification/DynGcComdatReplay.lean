import DynGcComdat
open Relr Relr.Dynamic Relr.Dynamic.Gc Relr.Dynamic.Gc.Comdat

private def check (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def rows (file : String) : IO Snapshot := do
  let lines := (← IO.FS.readFile file).trimAscii.toString.splitOn "\n"
  let raw ← lines.mapM fun line => do
    let "GC"::fields := line.splitOn " " | throw (IO.userError "missing GC label")
    let some nums := fields.mapM String.toNat? | throw (IO.userError "bad GC field")
    return nums
  let vals := fun a b => raw.filterMap fun row =>
    match row with
    | [i,j,x] => if a == i && b == j then some x else none
    | _ => none
  let edges := fun a b => raw.filterMap fun row =>
    match row with
    | [i,j,x,y] => if a == i && b == j then some (x,y) else none
    | _ => none
  let s := Snapshot.mk ⟨vals 0 0,edges 0 1⟩ ⟨vals 1 0,edges 1 1⟩ (vals 0 2) (vals 1 2)
    (vals 4 0) (vals 2 0) (vals 2 1) (vals 3 0) (vals 3 1) (edges 2 2) (vals 3 2)
  check (raw.length == s.early.roots.length+s.early.edges.length+s.late.roots.length+
    s.late.edges.length+s.first.length+s.live.length+s.transitions.length+s.nodes.length+
    s.eligible.length+s.prior.length+s.swept.length+s.links.length+s.discarded.length)
    "unrecognized event"
  return s

private def replay (path : String) : IO (List Nat) := do
  let s ← rows (path ++ "/log")
  let some before := ((← IO.FS.readFile (path ++ "/prior")).trimAscii.toString.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid pre-GC mask")
  let mode::shared::labels := (← IO.FS.readFile (path ++ "/options")).trimAscii.toString.splitOn " "
    | throw (IO.userError "missing options")
  let p := Policy.mk (mode == "ld.lld") (shared == "1") [Flow.Input.string "_start"] false
  let os ← (List.range (labels.length+1)).mapM fun i => do
    IO.ofExcept (readUnit (← IO.FS.readBinFile s!"{path}/{i}.o") i true)
  let output ← IO.ofExcept (readUnit (← IO.FS.readBinFile (path ++ "/elf")) 0 false)
  let g := graph os p
  check (conforms os p before s output) s!"COMDAT disagreement {path} \
    initial {before} derived {prior os} captured {s.prior} \
    missing {g.edges.filter (!s.late.edges.contains ·)} extra {s.late.edges.filter (!g.edges.contains ·)} \
    roots {g.roots} got {s.early.roots ++ s.late.roots} \
    names {(names os).filter (fun n => inFile output n != expected os p n)}"
  let some first := labels.head? | throw (IO.userError path)
  let some (winner,off) := location output (Flow.Input.string ("leader_" ++ first))
    | throw (IO.userError "lost owner")
  check (winner > 0 && Elf.number output.b off 8 == (first.toList.headD ' ').toNat)
    "wrong owner's data"
  let main::a::b::rest := os | throw (IO.userError path)
  let x::xs := before | throw (IO.userError "no losers")
  check (!conforms os p xs s output) "missing pre-GC loser accepted"
  check (!conforms (main::b::a::rest) p before s output) "changed owner order accepted"
  check (!conforms os p before {s with prior := s.prior.erase x} output) "loss disappeared"
  check (!conforms os p before {s with discarded := s.discarded.erase x} output) "loss revived"
  let some h := b.headers.find? (fun sh => sh.kind == 17) | throw (IO.userError path)
  let edit := {b with b := b.b.set! h.off 0}
  check (!conforms (main::a::edit::rest) p before s output) "cleared group bit accepted"
  let mut words := 0
  if !p.exports then
    let anchor := Flow.Input.string "anchor"
    for n in labels do
      let key := Flow.Input.string n
      check (pointsTo output key anchor) "bad redirected static relocation"
      let some (_,atWord) := location output key | throw (IO.userError path)
      let bad := {output with b := output.b.set! atWord (output.b[atWord]! ^^^ 1)}
      check (!pointsTo bad key anchor) "wrong pointer accepted"
      words := words+1
  return [(claims os).length,before.length,(names os).length,words,words+5]

def main (args : List String) : IO Unit := do
  let mut sums := [0,0,0,0,0]
  for path in args do sums := List.zipWith Nat.add sums (← replay path)
  let [n,l,s,w,c] := sums | throw (IO.userError "invalid counters")
  IO.println s!"COMDAT: {args.length} links, {n} groups, {l} prior losses, {s} symbol checks, \
    {w} static pointers and {c} rejected changes"
