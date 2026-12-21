import Kind

/-! The error stream is the list of present messages in a fixed
order. No failed check masks a later one. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
open core.iter.adapters.flatten
namespace Wasm.Kind

def notice (b : Bool) (s : Str) : Option Str := if b then some s else none

def warnings (e : InterfaceConflicts) : List (Option Str) :=
  let c := e.table.getD ⟨false,false,false⟩
  [notice c.pic_export (toStr "-shared/-pie is incompatible with --export-table"),
   notice c.reloc_export (toStr "--relocatable is incompatible with --export-table"),
   notice c.reloc_growth (toStr "--relocatable is incompatible with --growable-table"),
   notice e.memory_export (toStr "--export-memory is incompatible with --shared"),
   notice e.threading (toStr "--cooperative-threading is incompatible with --shared-memory")]

theorem stream (e : InterfaceConflicts) :
    InterfaceConflicts.messages e = ok (Flatten.start (n := 5#usize) (warnings e)) := by
  obtain ⟨t,m,f⟩ := e
  cases t <;> simp [InterfaceConflicts.messages,core.option.Option.map_or,
    P.Insts.CoreOpsFunctionFnOnceTupleConflictsArrayOptionSharedStaticStr3.call_once,
    table.Conflicts.messages,core.bool.Bool.then_some,warnings,notice,
    Array.index_usize,Array.getElem?_Usize_eq,core.array.iter.IntoIter.into_iter,
    core.iter.traits.iterator.Iterator.flatten.default,Flatten.start]

def reports (e : InterfaceConflicts) := (warnings e).filterMap id

theorem reportAll (e : InterfaceConflicts) :
    ∃ xs, explain e = ok xs ∧ xs.val = reports e ∧ xs.val.length ≤ 5 := by
  obtain ⟨v,run,contents⟩ := Flatten.collect (T := Str)
    (Array.make 5#usize (warnings e) (by simp [warnings]))
  rw [Array.make_val] at run contents
  refine ⟨v,?_,contents,?_⟩
  · simp only [explain,stream,bind_ok]
    exact run
  · rw [contents]
    exact (List.length_filterMap_le id _).trans (by simp [warnings])

#print axioms stream
#print axioms reportAll
end Wasm.Kind
