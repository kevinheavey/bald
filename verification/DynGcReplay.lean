import DynGcElf
open Relr Relr.Dynamic Relr.Dynamic.Gc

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

private def verify (path : String) : IO (List Nat) := do
  let s ← rows (path ++ "/log")
  check (!s.nodes.isEmpty && !s.live.isEmpty && !s.swept.isEmpty) s!"empty sample {path}"
  let some x := s.live.head? | throw (IO.userError path)
  let some y := s.swept.head? | throw (IO.userError path)
  let invalid := [{s with live := s.live.erase x},{s with transitions := x::s.transitions},
    {s with swept := s.swept.erase y},{s with discarded := s.discarded.erase y},
    {s with late := {s.late with roots := s.nodes ++ [2^64]}},{s with nodes := s.nodes.erase x}]
  for bad in invalid do check (!accept bad) "accepted invalid GC observation"
  let opts := (← IO.FS.readFile (path ++ "/policy")).trimAscii.toString.splitOn " "
  let lld := opts.contains "ld.lld"
  let named := (opts.zip (opts.drop 1)).filterMap fun (flag,n) =>
    if flag == "-e" || flag == "-u" then some n else none
  let rhs := opts.filterMap fun flag =>
    match flag.splitOn "=" with
    | ["--defsym",alias,target] => if lld || named.contains alias then some target else none
    | _ => none
  let roots := (named ++ rhs ++ ["_init","_fini"]).map Flow.Input.string
  let p := Policy.mk lld (opts.contains "-shared") roots (opts.contains "nostart-stop-gc")
  let os ← [0,1].mapM fun i => do
    IO.ofExcept (readUnit (← IO.FS.readBinFile s!"{path}/{i}.o") i true)
  let output ← IO.ofExcept (readUnit (← IO.FS.readBinFile (path ++ "/elf")) 0 false)
  let g := derive os p
  check (validate os p output s) s!"invalid GC at {path}, \
    accepted={accept s} inputs={matchesInput os p s} history={justified g s.transitions.reverse} \
    publication={publish os output s} \
    roots {g.roots} observed {s.early.roots ++ s.late.roots} \
    missing {g.edges.filter (!s.late.edges.contains ·)} extra {s.late.edges.filter (!g.edges.contains ·)} \
    prior {s.prior} missing sweep candidates {(entries os eligible).filter (!s.eligible.contains ·)}"
  let some child := s.live.find? (fun x => !g.roots.contains x) |
    throw (IO.userError "expected non-root mark")
  check (!justified g [child]) "accepted discovery with no source"
  let [a,b] := os | throw (IO.userError path)
  let pin ← IO.ofExcept (Flow.Input.find a.headers ".data.pin" 1)
  let rela ← IO.ofExcept (Flow.Input.find a.headers ".rela.data.boot" 4)
  let f := Elf.number a.b 40 8 + pin.idx * 64 + 10
  let changes := [a.b.set! f (a.b[f]! ^^^ 32),a.b.set! (rela.off+2*24+12) 0]
  for bytes in changes do
    let wrong ← IO.ofExcept (readUnit bytes 0 true)
    check (!matchesInput [wrong,b] p s) "accepted changed object root or edge"
  let some hit := (checkedDefs os).find? (fun d => inFile output d.sym.name) |
    throw (IO.userError "no surviving symbol")
  let tab ← IO.ofExcept (Flow.Input.find output.headers ".symtab" 2)
  let i := output.symbols.findIdx fun sym => sym.name == hit.sym.name
  let index := tab.off + i*24 + 6
  let bad ← IO.ofExcept (readUnit ((output.b.set! index 0).set! (index+1) 0) 0 false)
  check (!publish os bad s) "accepted missing symbol"
  check (!matchesInput os p {s with late := {s.late with edges := []}}) "accepted missing edges"
  check (!matchesInput os p {s with early := {s.early with roots := []}, late := {s.late with roots := []}})
    "accepted missing roots"
  check (!matchesInput os p {s with eligible := []}) "accepted missing sweep candidates"
  return [s.nodes.length,g.edges.length,s.live.length,(checkedDefs os).length,invalid.length+7]

def main (args : List String) : IO Unit := do
  let mut sums := [0,0,0,0,0]
  for path in args do sums := List.zipWith Nat.add sums (← verify path)
  let [n,e,l,d,c] := sums | throw (IO.userError "invalid counters")
  IO.println s!"GC checked {args.length} links, {n} sections, {e} edges, {l} successful marks, \
    {d} emitted or removed symbol decisions and {c} rejected changes"
