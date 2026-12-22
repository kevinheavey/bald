import LinkEagerArrays

/-! Expose exactly the initialized slices. The merge reader can
fetch each completed slot without inspecting a section map. -/
open Aeneas Aeneas.Std Result
open LinkReference.Batch LinkReference.Dispatch.Values
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

abbrev MergeFile := bald_output_apply_merge.bald_input_types.ObjectFile

def table (wide : Bool) (c : FileSymbolContext) (pos : Std.U32) (s : Symbols) (x : LocalValue.Input) :=
  Slots.expose (populate wide c pos s x)

variable {wide : Bool} {c : FileSymbolContext} {pos n : Std.U32} {s : Symbols}
    {x : LocalValue.Input} {o : Option Destination}

theorem Complete.entry (h : Complete wide c pos s x) (first : Bool) (file : MergeFile)
    (hit : s.rows[n.val]? = some o) :
    let t := table wide c pos s x first file
    t.values.val[n.val]? = some (address o) ∧
      ∃ flag, t.flags.val[n.val]? = some flag ∧ Slots.DirectFlag flag := by
  obtain ⟨vs,fs,run,_,_,all⟩ := h
  obtain ⟨v,flag,f,clear⟩ := all _ (List.getElem?_eq_some_iff.mp hit).choose
  simp only [Slots.targetAt,hit,Option.join_some] at v
  intro t
  refine ⟨?_,flag,?_,clear⟩
  · simpa [t,table,Slots.expose,run,address] using v
  · simp [t,table,Slots.expose,run,f]

def Complete.input (h : Complete wide c pos s x) (first : Bool) (file : MergeFile)
    (hit : s.rows[n.val]? = some o) : Input n (address o) :=
  ⟨table wide c pos s x first file,(h.entry first file hit).1,(h.entry first file hit).2⟩

theorem Complete.fetched (h : Complete wide c pos s x) (first : Bool) (file : MergeFile)
    (hit : s.rows[n.val]? = some o) :
    fetch (table wide c pos s x first file) n = ok (some (address o)) :=
  fetch_eq (h.input first file hit)

end LinkReference.Eager
