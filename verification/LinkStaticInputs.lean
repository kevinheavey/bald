import LinkStaticSpellings
import LinkStaticRelocations
import LinkReferenceScriptOrigins

/-! Preserve the original order and origins of the files selected by
archive search. Normalize relocation tables and versioned names only
after index validation and lazy member selection. -/
namespace LinkReference.StaticInputs
open StaticVersion LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

private def inputNames : Sequence.Stage → List Whole.Input
  | .required xs => xs
  | .group as => as.map Whole.Input.archive
  | .mixed xs => xs.map Sequence.Item.input

private def roots (vs : List Default) (n : SymbolName) : ResultOf SymbolName := do
  let xs := canonical vs n.bytes
  if h : xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 then return ⟨xs,h.1,h.2.1,h.2.2⟩
  throw "invalid versioned symbol name"

def project (opt : LinkOptions) (paths : List String) (stages : List Sequence.Stage)
    (selected : Option Sequence.Profile) :
    ResultOf (LinkOptions × Option (List ByteArray)) := do
  let some p := selected | return (opt,none)
  let inputs ← p.files.mapM fun (b,_) => do return (b, ← readInfoAs 8 1 b)
  let vs := inputs.flatMap fun (_,f) => collect f
  if vs.isEmpty && !inputs.any (fun (_,f) => f.sections.any StaticRelocations.encoded) then
    return (opt,none)
  need (vs.all fun v => vs.all fun u => u.base != v.base || u.tag == v.tag)
    "conflicting default versions for the same symbol"
  let files ← inputs.mapM fun (b,f) => do
    let (b,f) ← StaticRelocations.expand b f
    if vs.isEmpty then return b
    rewrite vs b f
  let origins ← if ← ScriptOrigins.needed opt paths then do
    let labels := (← ScriptOrigins.origins paths (stages.flatMap inputNames)).toArray
    let names ← p.files.mapM fun (_,i) => do
      let some origin := labels[i]? | throw "missing selected input origin"
      pure (some origin)
    pure names.toArray
  else pure opt.origins
  let start ← roots vs opt.start
  let forced ← opt.forced.mapM (roots vs)
  let definitions ← opt.definitions.mapM fun a => do return {a with name := ← roots vs a.name}
  return ({opt with start,forced,definitions,origins},some files)

end LinkReference.StaticInputs
