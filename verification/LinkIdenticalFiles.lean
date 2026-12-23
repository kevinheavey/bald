import LinkIdentical
import LinkFinishStage

/-! `--icf` for a command. The selected inputs are folded before layout, and
the link then continues with the edited objects. -/
namespace LinkIdentical
open LinkObjects (ResultOf)
open LinkEdit LinkFinish

/-- Names that another module can define or compare: visible symbols of a dynamic output. -/
def exported (os : Array Object) : Std.HashSet Name := Id.run do
  let mut hidden : Std.HashSet Name := {}
  let mut seen : Std.HashSet Name := {}
  for o in os do
    for s in o.symbols do
      if s.isLocal then continue
      seen := seen.insert s.name
      if s.other%4 == 1 || s.other%4 == 2 then hidden := hidden.insert s.name
  return seen.filter (!hidden.contains ·)

def report (names : Array String) (os : Array Object) (pairs : Array (Key × Key)) : String := Id.run do
  let show' := fun (k : Key) =>
    let s := ((os.getD k.1 ⟨0,0,0,#[],#[],{},false⟩).sections.getD k.2 default).name
    s!"{names.getD k.1 "input"}:({(String.fromUTF8? s).getD "?"})"
  let mut copies : Std.HashMap Key (Array Key) := {}
  let mut order := #[]
  for (k,g) in pairs do
    if !copies.contains g then order := order.push g
    copies := copies.insert g ((copies.getD g #[]).push k)
  let mut out := ""
  for g in order do
    out := out ++ s!"selected section {show' g}\n"
    for k in copies.getD g #[] do out := out ++ s!"  removing identical section {show' k}\n"
  return out

/-- Fold the files of a link, whose names come from `known`. The result
has a distinct name for each file, and the text for `--print-icf-sections`. -/
def link (o : Options) (all dynamic : Bool) (fixed : List Name) (known : ByteArray → String) (files : List ByteArray) :
    ResultOf (Array (String × ByteArray) × String) := do
  let mut used : Std.HashSet String := {}
  let mut names := #[]
  for (b,i) in files.zipIdx do
    let name := known b
    let name := if used.contains name then s!"{name}#{i}" else name
    used := used.insert name
    names := names.push name
  let os ← (files.toArray.zip names).mapM fun (b,name) => (LinkEdit.decode b).mapError fun e => s!"{name}: {e}"
  Relr.Elf.need (os.all (·.format == {})) "--icf supports little-endian ELF64 only"
  let os ← selectGroups os
  let visible := if dynamic then exported os else {}
  let q : Request := ⟨all,o.keepUnique,fun n => fixed.contains n || visible.contains n⟩
  let x ← fold q os (files.toArray.map addressTable)
  let text := if o.printFolds then report names os x.pairs else ""
  if x.pairs.isEmpty then return (names.zip files.toArray,text)
  return (← (names.zip x.objects).mapM fun (name,o) => return (name,← LinkEdit.encode o),text)

/-- Options for the link of the folded files, whose symbols are already edited. -/
def remaining (o : Options) : Options := {o with wrap := [], excludeLibs := [], icf := none}

end LinkIdentical
