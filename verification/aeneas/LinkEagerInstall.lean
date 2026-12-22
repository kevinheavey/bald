import LinkEagerValues

/-! Reuse the global array of the SIZE reader for the eager address
loop. Reject a length mismatch before zipping, including an otherwise
unused suffix. No selector or initial global is supplied here. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3900000

def fromResolution (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    (ps : List NamePart) (fs : Slice InputFile) (res : NativeTable)
    (b : Slots.Base) (place : Placements) : Result FileSymbolContext := do
  let names ← readNames ps
  if names.length ≠ res.globals.slice.val.length then fail .panic
  else
    let gs ← bindings res.globals.slice
    let targets := names.zipWith (byGlobal mode r j l) res.globals.slice.val
    let vs ← asSlice (targets.map address)
    ok (install b place fs res gs vs)

variable {r : Request} {j : Job} {l : Layout} {strict : Bool} {addr : NameAddress}
    {ps : List NamePart} {fs : Slice InputFile} {res : NativeTable} {total : Std.U32}

theorem mismatch (mode : GlobalValue.Mode) (r : Request) (j : Job) (l : Layout)
    {names : List Binding.Bytes} (read : readNames ps = ok names)
    (wrong : names.length ≠ res.globals.slice.val.length) (b : Slots.Base) (place : Placements) :
    fromResolution mode r j l ps fs res b place = fail .panic := by
  simp [fromResolution,read,wrong]

theorem reuse (mode : GlobalValue.Mode) (l : Layout)
    (resolved : Resolved strict r j addr ps total res.globals.slice)
    (names : readNames ps = ok (joinedNames ps))
    (read : readTargets ps (selector strict mode r) r j l addr =
      ok (nameTargets ps (selector strict mode r) r j l addr))
    (len : (nameTargets ps (selector strict mode r) r j l addr).length = total.val)
    (b : Slots.Base) (place : Placements) :
    fromResolution mode r j l ps fs res b place =
      setup b place fs res ps (selector strict mode r) r j l addr := by
  have size : (joinedNames ps).length = res.globals.slice.val.length := by
    simpa only [nameTargets,List.length_map] using len.trans resolved.count.symm
  have same := by_globals mode l resolved
  simp only [fromResolution,names,bind_ok,size,ne_eq,not_true_eq_false,ite_false,setup,read,same]

end LinkReference.Eager
