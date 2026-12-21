import LinkPic
import LinkReferenceScriptData

/-! Script assignments and linker-generated data must see the GOT that
will actually be emitted. A range retry can change its size. -/
namespace LinkReference.Pic
open LinkObjects Relr.Elf

private def observe (relax : Bool) (r : Request) : ResultOf Job := do
  return withGot (← input r) relax

private def resolve (opt : LinkOptions) (external : Option Nat)
    (lower : LinkOptions → ResultOf Request) (relax : Bool) : ResultOf Request := do
  let build := fun opt => do
    let r ← lower opt
    ScriptData.materialize 62 0 opt external r
      (fun b => pure {r with regular := r.regular ++ [b]}) (observe relax)
  ScriptSymbols.resolve opt external build (observe relax)

/-- Re-evaluate dot, the assigned symbols and every data directive
when a direct displacement would overflow. External audits always
use the relaxation mode requested for the candidate. -/
def scripted (opt : LinkOptions) (external : Option Nat)
    (lower : LinkOptions → ResultOf Request) (opts : Options) : ResultOf (Request × Options) := do
  if opt.script.isNone then return (← lower opt,opts)
  need (!opts.pie) "static PIE with scripts is unsupported"
  let r ← resolve opt external lower opts.relax
  if opts.relax && external.isNone then
    let p ← staticPlan (← input r) true
    if !p.fields.all (fun f => f.fits p.dir.size) then
      return (← resolve opt external lower false,{opts with relax := false})
  return (r,opts)

end LinkReference.Pic
