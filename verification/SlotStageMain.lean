import SlotStage
import SystemLinkMeaningFind
import LinkReferenceDriver
import LinkReferenceUnfold

/-! Read the slots of finished files, without following their code, and check that they are `Enough` for the command. Then leave
out one slot at a time: the relocations that use it have to miss it, unless there is another way. -/
namespace SystemLink.Stages
open Std LinkReference LinkReference.Command Meaning

/-- The words of the GOT and the PLT entries, by the names of their sections. -/
def Slots.ofFile (c : Case) (rows : List LinkFinish.Row) : Slots := Id.run do
  let p := c.program
  let within := fun (names : List String) (step : Nat) => (rows.filter fun r => names.any fun n => r.name == n.toUTF8).flatMap fun r =>
    (List.range (r.size/step)).map (r.addr+step*·)
  let got := within [".got",".got.plt",".igot",".igot.plt"] 8
  let sites := ((within [".plt",".plt.sec",".plt.got",".iplt"] 8).filterMap fun a => c.entry a false).eraseDups
  let mut s : Slots := {}
  let mut seen : HashSet Key := {}
  for a in p.atoms do
    let some base := c.places.base[(a.file,a.data.index)]? | continue
    for r in (Slots.source p a).relocs do
      if c.view.sites.contains (base+r.offset) then s := {s with filled := s.filled.insert ((a.file,a.data.index),r.offset)}
      let k := p.link.key a.file r.symbol
      if seen.contains k then continue
      seen := seen.insert k
      for w in got do
        if c.points w k 0 then s := {s with words := s.words.insert (.address,k)}
        if c.initial w k 0 then s := {s with words := s.words.insert (.threadOffset,k)}
        if c.general w k then s := {s with words := s.words.insert (.general,k)}
        if (c.view.sites[w]?).any fun e => c.view.machine.request e.code == some .descriptor &&
            (if e.row != 0 then c.finds k e.row else c.label k == Case.moduleBase || c.owns k (c.block.1+e.addend) 0) then
          s := {s with words := s.words.insert (.descriptor,k)}
      if sites.any (c.bound · k) then s := {s with calls := s.calls.insert k}
      if let .inside g n off := c.place k then
        if c.indirect k && (c.places.spot[((g,n),off)]?).any (c.calls · k false) then s := {s with stub := s.stub.insert ((g,n),off) k}
      if let .shared l i := c.place k then
        if (c.places.row[k]?).any (fun row => (c.view.symbol c.bytes row).any fun y => y.value != 0 && c.publishes k y.value) ||
            c.view.entries.any (fun e => c.copied l i e.site) then s := {s with fixed := s.fixed.insert k}
  for w in got do
    if c.self w && c.view.word c.bytes (w+8) == some (.fixed 0) then s := {s with words := s.words.insert (.module,0)}
  return s

/-- The instructions that a file has in another form. -/
def changed (c : Case) : Section → Nat → Bool := fun s n => (do
  let a ← c.program.atoms.find? fun (a : Atom) => (a.file,a.data.index) == s
  let d := Slots.source c.program a
  let r ← d.relocs[n]?
  let base ← c.places.base[s]?
  guard (d.code && r.offset ≥ 2 && !c.has (base+r.offset-2) ((List.range 2).map fun j => Relr.Elf.bytes d.data (r.offset-2+j)))).isSome

private def show_ (p : Selection) (x : Atom × Nat) : String :=
  let r := (Slots.source p x.1).relocs[x.2]!
  s!"{p.link.source.files[x.1.file]!.path}:{x.1.data.name}+{r.offset} type {r.code} to {p.link.name (p.link.key x.1.file r.symbol)}"

/-- The addresses of the sections by the linker's map: lines with a file, the name of a section and an address, in the order of the map. The search only finds
the sections that the program can reach, and this also gives the others. If a file has several sections with one name, the map has to list all of them. -/
private def mapped (p : Selection) (text : String) : HashMap Section Nat := Id.run do
  let mut parts : HashMap (String × String) (List Nat) := {}
  for line in text.splitOn "\n" do
    if let [file,name,at_] := line.splitOn "\t" then parts := parts.insert (file,name) (at_.toNat! :: parts.getD (file,name) [])
  let mut sections : HashMap (String × String) (List Section) := {}
  for a in p.atoms do
    let k := (p.link.source.files[a.file]!.path,a.data.name)
    sections := sections.insert k ((a.file,a.data.index) :: sections.getD k [])
  let mut out := {}
  for (k,here) in sections do
    let at_ := parts.getD k []
    let here := here.eraseDups.mergeSort fun a b => a.2 ≥ b.2
    if at_.length == here.length then for (s,a) in here.zip at_ do out := out.insert s a
  return out

/-- How many slots are there, how many are needed, and what lacks one. -/
private def judge (x : SystemLink.Image) (p : Selection) (b : ByteArray) (map : String) : SystemLink.Result (Nat × Nat × Nat × List String) := do
  let a ← Compare.run (Compare.unloaded x b) b ⟨none,false⟩
  let w := found a p
  let extra := (mapped p map).filter fun s _ => !w.base.contains s
  let w := {w with base := extra.fold (init := w.base) fun all s a => all.insert s a}
  let f ← File.open b w.startup
  let c : Case := ⟨p,w,f⟩
  let rows := match LinkFinish.Image.read b with | .ok i => i.rows.toList | .error _ => []
  let s := Slots.ofFile c rows
  let kept := w.base.contains
  let known := p.atoms.foldl (init := ({} : HashSet (Section × Nat))) fun all a => let s := (a.file,a.data.index)
    (List.range (Slots.source p a).relocs.size).foldl (init := all) fun all n => if changed c s n then all.insert (s,n) else all
  let changes := fun s n => known.contains (s,n)
  let poorer := s.words.toList.map (fun k => {s with words := s.words.erase k}) ++ s.calls.toList.map (fun k => {s with calls := s.calls.erase k}) ++
    s.fixed.toList.map (fun k => {s with fixed := s.fixed.erase k}) ++ s.stub.toList.map (fun k => {s with stub := s.stub.erase k.1}) ++ (s.filled.toList.take 40).map fun k => {s with filled := s.filled.erase k}
  return (extra.size,poorer.length,(poorer.filter fun t => !(Slots.lacking p t changes kept).isEmpty).length,(Slots.lacking p s changes kept).map (show_ p))

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let (inv,raw) := LinkReference.Invocation.checker (rest.drop 1)
  let state ← inv.interpret raw
  let (x,_,notes) ← LinkReference.System.plan state.job.unfolded
  let p := Selection.ofPlan x.plan notes.named
  let mut bad := 0
  for path in files do
    match judge x p (← IO.FS.readBinFile path) (← IO.FS.readFile s!"{path}.parts") with
    | .ok (extra,all,used,[]) => IO.println s!"enough {path}: {all} slots, {used} needed, {extra} unreached"
    | .ok (_,_,_,missing) => IO.println s!"lacks {path}: {missing.length}, first {", ".intercalate (missing.take 4)}"; bad := 1
    | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
  return bad

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
