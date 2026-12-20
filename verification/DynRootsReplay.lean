import IndexedList
import DynRootsGc
open Relr Relr.Dynamic Relr.Dynamic.Gc Relr.Dynamic.Gc.Roots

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

open Relr.Dynamic.Flow.Input

private def patterns : List String → Option (List Pattern)
  | ["}",";"] => some []
  | t::"*"::";"::rest => do return ⟨string t,true⟩::(← patterns rest)
  | t::";"::rest => do return ⟨string t,false⟩::(← patterns rest)
  | _ => none

private def config (path : String) (flags : List String) : IO Config := do
  let "--flavor"::mode::"--gc-sections"::"-e"::entry::"-o"::"elf"::args := flags
    | throw (IO.userError "missing options")
  let mut cfg : Config := {policy := ⟨mode == "ld.lld",false,[string entry],false⟩}
  let mut prev := ""
  for arg in args do
    if prev == "-u" || arg.startsWith "--init=" || arg.startsWith "--fini=" then
      let n := if prev == "-u" then arg else (arg.drop 7).toString
      cfg := {cfg with policy := {cfg.policy with named := string n :: cfg.policy.named}}
    else if prev == "--defsym" then
      let [_,n] := arg.splitOn "=" | throw (IO.userError "invalid --defsym")
      cfg := {cfg with cliAliases := string n :: cfg.cliAliases}
    else if prev == "-T" then
      let some rs := parse (← IO.FS.readFile (path ++ "/" ++ arg))
        | throw (IO.userError "invalid GC script")
      cfg := {cfg with script := rs}
    else if arg == "-shared" then
      cfg := {cfg with executable := false,policy := {cfg.policy with exports := true}}
    else if arg.startsWith "--version-script=" then
      let src ← IO.FS.readFile (path ++ "/" ++ arg.drop "--version-script=".length)
      let some (_::"{"::"global"::":"::ts) := Script.tokens src | throw (IO.userError "invalid version")
      let some cut := Script.splitOn ts "local" | throw (IO.userError "missing local clause")
      check (cut.right == [":","*",";","}",";"]) "bad local clause"
      let some ps := patterns (cut.left ++ ["}",";"]) | throw (IO.userError "bad globals")
      cfg := {cfg with «public» := some ps}
    else if arg.endsWith ".so" then
      let ns ← IO.ofExcept (dsoNames (← IO.FS.readBinFile (path ++ "/" ++ arg)))
      cfg := {cfg with dsos := ns ++ cfg.dsos, hasDso := true}
    else if arg.startsWith "--export-dynamic-symbol=" then
      cfg := {cfg with exports := ⟨string (arg.drop "--export-dynamic-symbol=".length).toString,false⟩::cfg.exports}
    else if arg.startsWith "--dynamic-list=" then
      let src ← IO.FS.readFile (path ++ "/" ++ arg.drop "--dynamic-list=".length)
      let some ("{"::ts) := Script.tokens src | throw (IO.userError "missing dynamic list")
      let some ps := patterns ts | throw (IO.userError "bad dynamic list")
      cfg := {cfg with exports := ps ++ cfg.exports}
    else
      check (arg.endsWith ".o" || ["-u","-T","--defsym"].contains arg ||
        (!cfg.policy.lld && arg == "--dynamic-list-data")) s!"unhandled {arg}"
    prev := arg
  return cfg

private def replay (path : String) : IO (List Nat) := do
  let s ← rows (path ++ "/log")
  let mask := ((← IO.FS.readFile (path ++ "/prior")).trimAscii.toString.splitOn " ").filter (!·.isEmpty)
  let some before := mask.mapM String.toNat? | throw (IO.userError "invalid pre-GC mask")
  let opts := (← IO.FS.readFile (path ++ "/options")).trimAscii.toString.splitOn " "
  let p ← config path opts
  let os ← ((opts.filter (·.endsWith ".o")).indexed).mapM fun (i,name) => do
    IO.ofExcept (readUnit (← IO.FS.readBinFile (path ++ "/" ++ name)) i true)
  let out ← IO.ofExcept (readUnit (← IO.FS.readBinFile (path ++ "/elf")) 0 false)
  let g := (derive os p).graph
  let names := allNames os
  check (conforms os p before s out) s!"GC disagreement {path} accepted {accept s}     initial {before} derived {(derive os p).losses} captured {s.prior}     missing {g.edges.filter (!s.late.edges.contains ·)} extra {s.late.edges.filter (!g.edges.contains ·)}     roots {g.roots} got {s.early.roots ++ s.late.roots}     names {(names.filter (fun n => inFile out n != expected (survivors os p.policy.lld) (mark (dead os p)) n)).map ascii}"
  let mut rejects := 0
  for n in g.roots.eraseDups do
    let missing := {s with early := {s.early with roots := s.early.roots.filter (· != n)}
                           late := {s.late with roots := s.late.roots.filter (· != n)}}
    check (!conforms os p before missing out) "erased root accepted"
    rejects := rejects+1
  for n in before do
    check (!conforms os p (before.erase n) s out) "missing prior loss accepted"
    check (!conforms os p before {s with discarded := s.discarded.erase n} out) "revival accepted"
    rejects := rejects+2
  for e in g.edges.eraseDups do
    let missing := {s with late := {s.late with edges := s.late.edges.filter (· != e)}}
    check (!conforms os p before missing out) "erased edge accepted"
    rejects := rejects+1
  let item := string "item"
  let mut words := 0
  if let some d := lookup (survivors os p.policy.lld) item then
    let some o := os.find? (fun o => node o.id d.sym.shndx == d.target)
      | throw (IO.userError "winner missing")
    let some sh := o.headers[d.sym.shndx]? | throw (IO.userError "missing winner section")
    let some (_,v,_) := inputValue os d | throw (IO.userError "winner value missing")
    let some (_,off) := Comdat.location out item | throw (IO.userError "owner missing")
    check (v+8 ≤ sh.size && Elf.number o.b (sh.off+v) 8 == Elf.number out.b off 8)
      s!"wrong owner in {path}"
    let entry := string "_start"
    check (Comdat.pointsTo out entry item) "bad relocated pointer"
    let some (_,dest) := Comdat.location out entry | throw (IO.userError "missing entry")
    let bad := {out with b := out.b.set! dest (out.b[dest]! ^^^ 1)}
    check (!Comdat.pointsTo bad entry item) "wrong pointer accepted"
    rejects := rejects+1
    words := words+1
  return [before.length,g.roots.eraseDups.length,names.length,words,rejects]

def main (args : List String) : IO Unit := do
  let mut sums := [0,0,0,0,0]
  for path in args do sums := List.zipWith Nat.add sums (← replay path)
  let [losses,roots,names,words,rejected] := sums | throw (IO.userError "bad counters")
  IO.println s!"GC roots: {args.length} links, {losses} prior losses, {roots} root sections,     {names} symbol checks, {words} owner/pointer pairs, {rejected} rejected mutations"
