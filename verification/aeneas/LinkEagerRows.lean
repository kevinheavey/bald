import LinkEagerFile

/-! Every nonlocal symbol supplies an ID, a value and a usable
flag. Let Rust compute the flag, including the discard and import
bits on a zero, without predicting it from the address alone. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4300000

variable {r : Request} {j : Job} {l : Layout} {fs : Slice InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {choose : SelectorFn} {b : Slots.Base} {place : Placements} {c : FileSymbolContext}
    {s : Symbols} {pos : Std.U32} {obj : ObjectFile}

def Slot (wide : Bool) (c : FileSymbolContext) (pos : Std.U32) (obj : ObjectFile)
    (s : Symbols) (i : Std.Usize) (flag : Std.U8) :=
  ∃ a id, obj.symbols.val[i.val]? = some a ∧
    s.row.val[i.val - obj.first_global.val]? = some id ∧ a.st_info &&& 15#u8 ≠ 3#u8 ∧
    global_slot wide false c (Slots.index pos,obj) i id (a.st_info &&& 15#u8,false) =
      ok ((Slots.targetAt s i.val).address,flag)

theorem Tables.slot (h : Tables b place fs res ps choose r j l addr c)
    (source : Source c pos obj s) (values : Values ps choose r j l addr s)
    (i : Std.Usize) (gl : s.firstGlobal.val ≤ i.val) (hi : i.val < s.rows.length) :
    ∃ flag, Slots.DirectFlag flag ∧ Slot b.wide c pos obj s i flag := by
  obtain ⟨inspect,a,read,ordinary,ty⟩ := source.entry i gl hi
  have eq := Keys.narrow_val (hi.trans_le source.shape.count)
  have hit : s.rows[(Keys.narrow i.val).val]? = some s.rows[i.val] := by
    rw [eq]; exact List.getElem?_eq_getElem hi
  have lower : s.firstGlobal.val ≤ (Keys.narrow i.val).val := by rw [eq]; exact gl
  obtain ⟨g,live,defined⟩ := h.live values hit lower
  obtain ⟨flag,run,clear⟩ := Slots.static_slot b.wide live ty inspect defined
  refine ⟨flag,clear,a,s.redirect (Keys.narrow i.val),read,?_,ordinary,?_⟩
  · rw [source.boundary]
    simpa only [eq] using Symbols.globalId hit lower
  · simpa only [Slots.targetAt,List.getElem?_eq_getElem hi,Option.join_some,address] using run

theorem Tables.rows (h : Tables b place fs res ps choose r j l addr c)
    (source : Source c pos obj s) (values : Values ps choose r j l addr s) :
    ∃ flags : Nat → Std.U8,
      Slots.Rows b.wide c (Slots.index pos) obj s.row
        (fun i => ((Slots.targetAt s i).address,flags i)) ∧
      ∀ i, s.firstGlobal.val ≤ i → i < s.rows.length → Slots.DirectFlag (flags i) := by
  have each (i : Nat) : ∃ flag, s.firstGlobal.val ≤ i → i < s.rows.length →
      Slots.DirectFlag flag ∧ Slot b.wide c pos obj s (Keys.hostIndex i) flag := by
    by_cases inside : s.firstGlobal.val ≤ i ∧ i < s.rows.length
    · have eq := Keys.host_index (inside.2.le.trans s.fits)
      obtain ⟨flag,slot⟩ := h.slot source values (Keys.hostIndex i)
        (by rw [eq]; exact inside.1) (by rw [eq]; exact inside.2)
      exact ⟨flag,fun _ _ => slot⟩
    exact ⟨0#u8,fun lo hi => False.elim (inside ⟨lo,hi⟩)⟩
  obtain ⟨flags,atSlot⟩ := Classical.axiomOfChoice each
  refine ⟨flags,⟨?_,?_⟩,fun i lo hi => (atSlot i lo hi).1⟩
  · rw [Keys.wide]; exact source.ids
  intro i lo hi
  rw [source.boundary] at lo
  rw [source.length] at hi
  have eq : Keys.hostIndex i.val = i :=
    UScalar.eq_of_val_eq (Keys.host_index (hi.le.trans s.fits))
  have slot := (atSlot i.val lo hi).2
  rw [eq] at slot
  exact slot

end LinkReference.Eager
