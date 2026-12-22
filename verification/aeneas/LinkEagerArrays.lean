import LinkEagerRows
import LinkLocalPrefix
import LinkSlotInput

/-! Initialize the per-file output arrays with the local prefix
and then the translated nonlocal loop. Both use the original
absolute ELF symbol numbers. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4300000

def populate (wide : Bool) (c : FileSymbolContext) (pos : Std.U32) (s : Symbols)
    (x : LocalValue.Input) :
    Result (Slice SymbolValue × Slice Std.U8) := do
  let obj ← c.files.index_usize (Slots.index pos)
  let (values,bytes) ← x.assign wide s
  assign_globals wide false (BuiltinFn _ _) c (Slots.index pos,obj)
    obj.first_global values bytes (fun _ => ok ())

def Complete (wide : Bool) (c : FileSymbolContext) (pos : Std.U32) (s : Symbols)
    (x : LocalValue.Input) :=
  ∃ vs fs, populate wide c pos s x = ok (vs,fs) ∧
    vs.val.length = s.rows.length ∧ fs.val.length = s.rows.length ∧
    ∀ i, i < s.rows.length → vs.val[i]? = some (Slots.targetAt s i).address ∧
      ∃ flag, fs.val[i]? = some flag ∧ Slots.DirectFlag flag

variable {r : Request} {j : Job} {l : Layout} {fs : Slice InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {choose : SelectorFn} {b : Slots.Base} {place : Placements} {c : FileSymbolContext}
    {s : Symbols} {pos : Std.U32} {obj : ObjectFile}

theorem Tables.complete (h : Tables b place fs res ps choose r j l addr c)
    (source : Source c pos obj s) (values : Values ps choose r j l addr s)
    {x : LocalValue.Input} (prefixRows : x.Filled b.wide s) :
    Complete b.wide c pos s x := by
  obtain ⟨localFlags,assigned,length,localRows⟩ := prefixRows
  obtain ⟨flags,rows,clear⟩ := h.rows source values
  obtain ⟨vs,bytes,run,written,stored⟩ := Slots.fill rows
    (by rw [source.length,source.boundary]; exact source.shape.boundary)
    (Slots.addresses s) localFlags (by simp [source.length]) (length.trans source.length.symm)
  rw [source.boundary] at written stored
  refine ⟨vs,bytes,?_,written.length.trans (Slots.address_length _),
    stored.length.trans length,?_⟩
  · simp [populate,Slice.index_usize,source.loaded,assigned,run,Slots.index]
  intro i inside
  by_cases localRow : i < s.firstGlobal.val
  · rw [written.kept i localRow,stored.kept i localRow]
    exact ⟨by simp [Slots.addresses,Slots.valuesAt,Slots.staged,inside,localRow],localRows i localRow⟩
  have gl := Nat.le_of_not_lt localRow
  exact ⟨written.set i gl (by simpa using inside),flags i,
    stored.set i gl (by rw [length]; exact inside),clear i gl inside⟩

end LinkReference.Eager
