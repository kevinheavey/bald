import LinkPic
import LinkReferenceScriptData

/-! Script assignments and linker-generated data must see the GOT and
PIE tables that will actually be emitted. A range retry can change both. -/
namespace LinkReference.Pic
open LinkObjects Relr.Elf

private def observe (opts : Options) (j : Job) : ResultOf Job := do
  if !opts.pie then return withGot j opts.relax
  return extend j opts.relax (← placement j opts.relax opts.pack)

structure ScriptView where
  read : Request → ResultOf Job
  place : Options → Job → ResultOf Job
  build : Options → Request → ResultOf Plan

/-- The first binding of a section-relative script symbol can add the
first moving pointer, and hence an entire bootstrap and relocation
table. Repeat placement with the observed ownership. Reuse the same
archive-selection and value stability checks as the fixed linker. -/
private def bindPie (opt : LinkOptions) (build : LinkOptions → ResultOf Request)
    (observe : Request → ResultOf Job) (ds : List ScriptSymbols.Declaration) :
    Nat → Job → ResultOf Request
  | 0,_ => throw "unstable PIE script symbol resolution"
  | fuel+1,first => do
    let xs ← ScriptSymbols.measure first ds none
    let r ← build (ScriptSymbols.supply opt xs)
    let last ← observe r
    if ScriptSymbols.stable first last ds xs none then return r
    bindPie opt build observe ds fuel last

private def resolve (v : ScriptView) (opt : LinkOptions) (external : Option Nat)
    (lower : LinkOptions → ResultOf Request) (opts : Options) : ResultOf Request := do
  let view := fun r => do v.place opts (← v.read r)
  let survey := fun r => do v.place opts (ScriptData.sizing (← v.read r))
  let initial := fun r => do return withGot (← v.read r) opts.relax
  let build := fun opt => do
    let r ← lower opt
    ScriptData.materialize 62 0 r.options external r (ScriptData.append r) view survey initial
  if opts.pie && external.isNone then
    let ds ← ScriptSymbols.declarations opt
    if ds.isEmpty then return ← build opt
    let first ← view (← build (ScriptSymbols.supply opt (ds.map ScriptSymbols.placeholder)))
    return ← bindPie opt build view ds 16 first
  ScriptSymbols.resolve opt external build view

/-- Re-evaluate dot, the assigned symbols and every data directive
when a direct displacement would overflow. External audits always
use the relaxation mode requested for the candidate. -/
def scriptedWith (v : ScriptView) (opt : LinkOptions) (external : Option Nat)
    (lower : LinkOptions → ResultOf Request) (opts : Options) : ResultOf (Request × Options) := do
  if opt.script.isNone then return (← lower opt,opts)
  let r ← resolve v opt external lower opts
  if opts.relax && external.isNone then
    let p ← v.build opts r
    if !p.fields.all (fun f => f.fits p.dir.size) then
      let retry := {opts with relax := false}
      return (← resolve v opt external lower retry,retry)
  return (r,opts)

def scripted := scriptedWith ⟨input,observe,fun opts r => do
  return (← produce (← input r) opts).plan⟩

end LinkReference.Pic
