import LinkStaticSpellings
import LinkStaticRelocations
import LinkReferenceScriptOrigins
import LinkTlsLower

/-! Preserve the original order and origins of the files selected by
archive search. Normalize relocation tables, TLS accesses and versioned
names only after index validation and lazy member selection. -/
namespace LinkReference.StaticInputs
open StaticVersion LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

private def inputNames : Sequence.Stage → List Whole.Input
  | .required xs => xs
  | .group as => as.map Whole.Input.archive
  | .mixed xs => Sequence.inputs xs

private def roots (vs : List Alias) (n : SymbolName) : ResultOf SymbolName := do
  let xs := canonical vs n.bytes
  if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then return ⟨xs,h.1,h.2.1,h.2.2⟩
  throw "invalid versioned symbol name"

/-- Definitions in the order in which archive search supplied them. -/
def definitions (files : List FileInfo) : List Row :=
  files.zipIdx.flatMap fun (f,i) => f.symbols.toList.filterMap fun s =>
    if s.binding == 0 || s.sect == 0 then none else
      some ⟨i,s.name,if s.sect == inputCommon || s.sect == inputLargeCommon then .tentative
        else if s.binding == 2 then .weak else .strong⟩

/-- An undefined symbol is a request. So is a relocation against a
definition, which can still reach a different input. -/
def requests (b : ByteArray) (f : FileInfo) : List Name :=
  let missing := f.symbols.toList.filter fun s => s.sect == 0
  let used := f.sections.toList.flatMap fun t =>
    if t.kind != 4 then [] else (List.range (t.size/24)).filterMap fun i =>
      f.symbols[number b (t.start+24*i+12) 4]?
  ((missing ++ used).filter fun s => s.binding != 0 && s.name.length > 0).map (·.name)

def project (opt : LinkOptions) (paths : List String) (stages : List Sequence.Stage)
    (selected : Option Sequence.Profile) :
    ResultOf (LinkOptions × Option (List ByteArray)) := do
  let some p := selected | return (opt,none)
  let inputs ← p.files.mapM fun (b,_) => do return (b, ← readInfoAs 8 1 b)
  let vs := inputs.flatMap fun (_,f) => collect f
  if vs.isEmpty && !inputs.any (fun (b,f) =>
      f.sections.any StaticRelocations.encoded || TlsLower.needed b f) then
    return (opt,none)
  need (vs.all fun v => vs.all fun u => u.base != v.base || u.tag == v.tag)
    "conflicting default versions for the same symbol"
  let inputs ← inputs.mapM fun (b,f) => do
    let (b,f) ← StaticRelocations.expand b f
    TlsLower.lower b f opt.moduleGap
  let vs := vs.foldr (fun v rest => if rest.any (·.base == v.base) then rest else v :: rest) []
  let wanted := if opt.flavor.isSome || vs.isEmpty then [] else
    ((opt.start :: opt.forced).map SymbolName.bytes ++ inputs.flatMap fun (b,f) => requests b f).filter
      fun n => vs.any (·.spells n)
  let as ← bindings opt.flavor vs (definitions (inputs.map Prod.snd)) wanted.eraseDups
  let files ← inputs.mapM fun (b,f) => if as.isEmpty then pure b else rewrite as b f
  let origins ← if ← ScriptOrigins.needed opt paths then do
    let labels := (← ScriptOrigins.origins paths (stages.flatMap inputNames)).toArray
    let names ← p.files.mapM fun (_,i) => do
      let some origin := labels[i]? | throw "missing selected input origin"
      pure (some origin)
    pure names.toArray
  else pure opt.origins
  let start ← roots as opt.start
  let forced ← opt.forced.mapM (roots as)
  let definitions ← opt.definitions.mapM fun a => do return {a with name := ← roots as a.name}
  return ({opt with start,forced,definitions,origins},some files)

end LinkReference.StaticInputs
