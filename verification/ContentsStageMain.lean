import ContentsStage
import SystemLinkMeaningFind
import LinkReferenceDriver
import LinkReferenceUnfold

/-! Look at each word of the GOT and each PLT entry of a finished file. Some name of the program has to explain it,
and each symbol that a relocation names. -/
namespace SystemLink.Stages
open Std LinkReference LinkReference.Command Meaning

private def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- The symbols of the file that the program defines in a section without a known place. The search for places follows the code from the
entry point, but a link without `--gc-sections` keeps the other sections, too. -/
def unplaced (c : Case) (keys : List Key) : HashSet Nat := Id.run do
  let mut names : HashSet (List Nat) := {}
  for k in keys do
    if let .inside g n _ := c.place k then
      if !c.places.base.contains (g,n) then names := names.insert ((c.link.name k).toUTF8.data.toList.map (·.toNat))
  let .ok f := Relr.Elf.Objects.readInfoAs 8 (Relr.Elf.number c.bytes 16 2) c.bytes | return {}
  return f.symbols.foldl (init := {}) fun all s => if s.sect != 0 && names.contains s.name then all.insert s.value else all

/-- The words and entries that nothing explains, how many there are, and how many words only the symbol table explains. -/
def unexplained (c : Case) (rows : List LinkFinish.Row) : Nat × Nat × List String := Id.run do
  let within := fun (names : List String) (step : Nat) => (rows.filter fun r => names.any fun n => r.name == n.toUTF8).flatMap fun r =>
    (List.range (r.size/step)).map (r.addr+step*·)
  let link := c.link
  let keys := (List.range link.source.globals.size) ++ (List.range link.source.files.size).flatMap fun f =>
    (List.range link.source.files[f]!.symbols.size).filterMap fun j => let k := link.key f j; if link.isGlobal k then none else some k
  let hidden := unplaced c keys
  let mut unseen := 0
  let mut bad := []
  let mut skip := false
  -- The first three words of this section belong to the loader.
  let first := ((rows.find? fun r => r.name == ".got.plt".toUTF8).map (·.addr)).getD 0
  let words := (within [".got",".igot",".got.plt",".igot.plt"] 8).filter fun a => !(first != 0 && first ≤ a && a < first+24)
  for a in words do
    if skip then
      skip := false
      continue
    if Spots.holds c .module 0 a || keys.any (Spots.holds c .general · a) then
      skip := true
      continue
    if (c.view.sites[a]?).any fun e => c.view.machine.request e.code == some .descriptor then
      skip := true
      unless keys.any (Spots.holds c .descriptor · a) do bad := s!"descriptor at {hex a}" :: bad
      continue
    -- A PLT entry can have a word that no code reads itself.
    if keys.any fun k => c.bound a k || Spots.holds c .address k a || Spots.holds c .threadOffset k a then continue
    if (match c.view.word c.bytes a with | some (.moved n) | some (.fixed n) => hidden.contains (n % 2^64) | _ => false) then unseen := unseen+1
    else bad := s!"word at {hex a}" :: bad
  let sites := (within [".plt",".plt.sec",".plt.got",".iplt"] 8).filterMap fun a => (c.entry a false).map (a,·)
  for (a,site) in sites do
    unless keys.any (c.bound site) do bad := s!"entry at {hex a}" :: bad
  for row in (c.view.entries.map (·.row)).eraseDups do
    unless row == 0 || keys.any (c.finds · row) do bad := s!"relocations by symbol {row}" :: bad
  return (words.length+sites.length,unseen,bad.reverse)

private def judge (x : SystemLink.Image) (p : Selection) (b : ByteArray) : SystemLink.Result (Nat × Nat × List String) := do
  let a ← Compare.run (Compare.unloaded x b) b ⟨none,false⟩
  let w := found a p
  let f ← File.open b w.startup
  let rows := match LinkFinish.Image.read b with | .ok i => i.rows.toList | .error _ => []
  return unexplained ⟨p,w,f⟩ rows

def check (args : List String) : IO UInt32 := do
  let (files,rest) := args.span (· != "--")
  let (inv,raw) := LinkReference.Invocation.checker (rest.drop 1)
  let state ← inv.interpret raw
  let (x,_,notes) ← LinkReference.System.plan state.job.unfolded
  let p := Selection.ofPlan x.plan notes.named
  let mut bad := 0
  for path in files do
    match judge x p (← IO.FS.readBinFile path) with
    | .ok (all,unseen,[]) => IO.println s!"explains {path}: {all} slots, {unseen} by the symbol table"
    | .ok (all,_,odd) => IO.println s!"odd {path}: {odd.length} of {all}, first {", ".intercalate (odd.take 4)}"; bad := 1
    | .error e => IO.println s!"unknown {path}: {e.replace "\n" " "}"; bad := 1
  return bad

end SystemLink.Stages

def main (args : List String) : IO UInt32 := do
  try SystemLink.Stages.check args
  catch e => IO.eprintln s!"link-reference: {e}"; return 2
