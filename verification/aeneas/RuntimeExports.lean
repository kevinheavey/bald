import RuntimeAccess
import CliText

/-! Constructor ownership depends on explicit requests. Required exports,
optional exports and `-u` names are searched in sequence, up to the first match. -/
open Aeneas Aeneas.Std Result kind kind.policy_input runtime
open core.iter.traits.iterator alloc.vec
namespace Wasm.Runtime

abbrev ctor := toStr "__wasm_call_ctors"

def explicitCtor (x : String) :=
  decide (alloc.string.String.bytes x = CliText.bytes ctor)

def mentions (v : Vec String) :=
  decide (CliText.bytes ctor ∈ v.val.map alloc.string.String.bytes)

def requested (o : Options) :=
  mentions o.exports || mentions o.export_if_defined || mentions o.undefined

theorem explicitList (v : Vec String) : v.val.any explicitCtor = mentions v := by
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true,explicitCtor,mentions]

open runtime.Options.command_dtors.closure.Insts in
theorem search (a b c : Vec String) :
    ∃ t, Iterator.any.default
      (IteratorChain (IteratorChain (IteratorSliceIter String) (IteratorSliceIter String))
        (IteratorSliceIter String))
      CoreOpsFunctionFnMutTupleShared1StringBool
      ⟨some ⟨some ⟨a.deref,0⟩,⟨b.deref,0⟩⟩,⟨c.deref,0⟩⟩ () =
        ok (mentions a || mentions b || mentions c,t) := by
  let fn := CoreOpsFunctionFnMutTupleShared1StringBool
  have h := ((Iterator.Yields.ofSlice a.deref 0).chain (Iterator.Yields.ofSlice b.deref 0)).chain
    (Iterator.Yields.ofSlice c.deref 0)
  obtain ⟨t,run,_⟩ := h.any fn () explicitCtor (by
    intro x _
    simp [fn,CoreOpsFunctionFnMutTupleShared1StringBool.call_mut,explicitCtor,
      alloc.string.String.Insts.CoreCmpPartialEqStr.eq,ctor,CliText.bytes])
  refine ⟨t,?_⟩
  rw [← explicitList,← explicitList,← explicitList,← List.any_append,← List.any_append]
  simpa [alloc.vec.Vec.deref] using run

#print axioms explicitList
#print axioms search
end Wasm.Runtime
