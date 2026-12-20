import DynMachineThreads
import DynMachineEager
open Relr Relr.Dynamic Relr.Dynamic.Machine Relr.Dynamic.Mixed

private def bytesOf (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def datum (o : Image) (name : String) : Except String Nat := do
  let [symbol] := o.raw.filter (fun s => s.name == bytesOf name)
    | throw "missing shared data"
  return o.src.bias + symbol.value

private def snapshot (m : Store.File) (p n : Nat) :=
  (List.range n).map (fun i => Elf.peek 8 m (p+8*i))

/-- Follow the exported branch to its cold PLT stub. Check the
RIP-relative GOT address, the pushed relocation index, and the two
loader-reserved addresses consumed by PLT0. -/
private def checkedSlot (root : Image) (d : Domain) (m : Store.File)
    (symbol : String) : Except String Nat := do
  let entry ← datum root symbol
  let some (ev,_) := step d (beginAt entry m) | throw "wrapper failed"
  let .branch .always plt := ev.ins.op | throw "missing PLT branch"
  let rip := fun pc => add (pc+6) (signed 32 (Elf.peek 4 m (pc+2)))
  let site := rip plt
  let stub := plt+6
  if !executable d m plt 6 || Elf.peek 2 m plt != 0x25ff ||
      !permits d 2 site 8 || Elf.peek 8 m site != stub then throw "bad indirect jump"
  if !executable d m stub 5 || m stub != 0x68 then throw "bad relocation push"
  let index := Elf.peek 4 m (stub+1)
  let jumps := (← Runtime.records root).filter (·.plt)
  let some r := jumps[index]? | throw "missing PLT relocation"
  if r.kind != 7 || site != root.src.bias+r.offset || (resolver d site).isNone then
    throw "wrong PLT dispatch"
  let some (jmp,_) := step d (beginAt (stub+5) m) | throw "PLT tail failed"
  let .branch .always head := jmp.ins.op | throw "missing PLT tail"
  let some offset := root.dir.ts.lookup 3 | throw "missing DT_PLTGOT"
  let got := root.src.bias+offset
  if !executable d m head 6 || Elf.peek 2 m head != 0x35ff || rip head != got+8 ||
      !executable d m (head+6) 6 || Elf.peek 2 m (head+6) != 0x25ff ||
      rip (head+6) != got+16 then throw "invalid PLT0"
  return site

open Machine.Threads in
private def untilReturn (d : Domain) (cache : Bool) (i : Nat) :
    Nat → Pool → Option (Log × Pool)
  | 0, _ => none
  | fuel+1, p => do
    let task ← p.tasks i
    if task.pc.isNone then return ← turn d cache p i .finish
    let (_,t) ← turn d cache p i .tick
    untilReturn d cache i fuel t

open Machine.Threads in
private def overlap (d : Domain) (s : Session) (cache : Bool) (fuel first p : Nat)
    (lib : Image) (calls : String) : Except String (List Nat × Session) := do
  let sample := fun m => snapshot m first 2 ++ snapshot m p 4
  let mut pool := fresh s
  let mut trace := []
  for i in List.range 3 do
    let site := first+i/2*8
    let cmds := (i,Command.demand site) :: List.replicate 15 (i,Command.tick)
    let some (events,t) := Threads.run d cache pool cmds | throw "resolver failed to enter loop"
    let some (.instruction e) := events.getLast? | throw "missing branch"
    let some q := t.tasks i | throw "lost worker"
    -- One complete spin on the currently closed gate. Compare just
    -- the effects of that spin, independently of host scheduling.
    if q.pc != some (e.pc-8) then throw "open gate"
    if (turn d cache t i .finish).isSome then throw "premature publication"
    if (turn d cache t i (.demand site)).isSome then throw "busy caller reused"
    pool := t
    trace := trace ++ sample pool.shared.mem
  for c in calls.toList.tail do
    let i := c.toNat-'0'.toNat
    let [sym] := lib.raw.filter (fun sym => sym.name == bytesOf s!"release{i}")
      | throw "missing release hook"
    let some (_,a) := turn d cache pool 3 (.hook (lib.src.bias+sym.value))
      | throw "busy gate controller"
    let some (.completed,b) := untilReturn d cache 3 fuel a | throw "release failed"
    let some (.resolved _ _,q) := untilReturn d cache i fuel b | throw "no publication"
    let some (.returned v,t) := untilReturn d cache i fuel q | throw "no implementation"
    pool := t
    trace := trace ++ [v] ++ sample pool.shared.mem
  return (trace,pool.shared)

private def observe (client provider : ByteArray) (a b : Nat)
    (mode calls : String) (fuel : Nat) : Except String (List Nat) := do
  let root ← image ⟨client,a,none⟩
  let lib ← image ⟨provider,b,none⟩
  -- Stage delayed slots. Their answers are computed by execution,
  -- including the two pre-init resolutions when NOW is requested.
  let cfg : Runtime.Config := ⟨.lazy,false,fun _ _ => 0,0,fun _ => none,0⟩
  let g ← Runtime.check cfg root [lib]
  let d := domain g
  let p ← datum lib "machine_data"
  let race := calls.startsWith "r"
  let cache := mode != "uncached"
  let some (answers,relocated) := Eager.check g fuel | throw "eager relocation failed"
  let first ← checkedSlot root d relocated "invokeA"
  let second ← checkedSlot root d relocated "invokeB"
  let sites := [first,second]
  if second != first+8 || g.batches.flatten.length != (if race then 7 else 11) ||
      lib.dir.needed != [] || !(← Runtime.records lib).isEmpty then throw "unexpected groups"
  if answers.length != (if race then 0 else 3) then throw "missing immediate jobs"
  let mut s := cold relocated
  if mode == "now" then
    for site in sites do
      let some (_,t) := Machine.bind d fuel true s site | throw "eager IFUNC failed"
      s := t
    let all ← Runtime.check {cfg with policy := .now} root [lib]
    let some (eager,early) := Eager.check all fuel | throw "NOW execution failed"
    if eager.length != 5 || snapshot early p 4 != snapshot s.mem p 4 ||
        snapshot early first 2 != snapshot s.mem first 2 then throw "NOW staging mismatch"
  let some initialized := runHooks g [] false false fuel s.mem | throw "init failed"
  s := {s with mem := initialized}
  let sample := fun m => snapshot m first 2 ++ snapshot m p 4
  let mut out := [p,first] ++ sample s.mem
  if !race then
    let x ← datum root "machine_now"
    let [relative] := (← Runtime.records root).filter (fun r => r.kind == 37)
      | throw "missing IRELATIVE"
    let slot := a+relative.offset
    out := out ++ [x] ++ snapshot s.mem x 4 ++ [slot,Elf.peek 8 s.mem slot]
  if race then
    let (events,t) ← overlap d s cache fuel first p lib calls
    out := out ++ events
    s := t
  let probes := if race then "01" else calls
  for c in probes.toList do
    let some site := sites[c.toNat-'0'.toNat]? | throw "invalid call"
    let some (v,t) := invoke d fuel cache s site | throw "dispatch failed"
    out := out ++ [v] ++ sample t.mem
    s := t
  let some finalized := runHooks g [] false true fuel s.mem | throw "fini failed"
  return out ++ snapshot finalized p 4

private def checkFile (dir : String) (line : String) : IO Unit := do
  let key :: mode :: calls :: values := line.splitOn " " | throw (IO.userError "empty trace")
  let some (a::b::observed) := values.mapM String.toNat? | throw (IO.userError "invalid trace")
  let client ← IO.FS.readBinFile s!"{dir}/{key}/client.so"
  let provider ← IO.FS.readBinFile s!"{dir}/{key}/machine.so"
  let expected ← IO.ofExcept (observe client provider a b mode calls 500)
  if expected != observed then throw (IO.userError s!"{key}/{mode}: {expected} != {observed}")
  let wrong := if mode == "lazy" then "uncached" else "lazy"
  if (observe client provider a b wrong calls 500).toOption == some observed then
    throw (IO.userError "cache mode confused")
  if (observe client provider a b mode calls 4).toOption.isSome then
    throw (IO.userError "truncated call accepted")
  let lib ← IO.ofExcept (image ⟨provider,b,none⟩)
  let [sym] := lib.raw.filter (fun s => s.name == bytesOf "choose")
    | throw (IO.userError "missing resolver symbol")
  let some off := Mapping.mapRange lib.dir.ss provider.size sym.value 1
    | throw (IO.userError "missing text")
  -- Mutations are interpreted only by Lean and never sent to dlopen.
  for bad in [provider.set! off 0xc3,provider.set! off 0x06] do
    if (observe client bad a b mode calls 500).toOption.isSome then
      throw (IO.userError "unsupported op or missing result accepted")

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected machine directory")
  let cases := (← IO.FS.readFile s!"{dir}/cases").trimAscii.toString.splitOn "\n"
  if cases.length != 24 then throw (IO.userError "missing mode")
  for line in cases do checkFile dir line
  IO.println "Matched x86-64 instruction execution on 24 loads, 12 three-worker races, 96 init/fini callbacks, 120 calls and 96 controls"
