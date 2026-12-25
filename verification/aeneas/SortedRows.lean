import LaidOut
import OffsetAssign
import TableRows

/-! After a sort, `lay_out` and `lay_out_reordered` store the slot of each input of the output section. This is what
`ArrangeClaims.Ran.rows` asks for. -/
open Aeneas Aeneas.Std Result
open BinDelivers
open BaldStage (Sections Match cargo)
open bald_par (each)
namespace SortedRows
open StoredOffsets (Id)
open StoredRows (Table offset)

/-- The two translations of `offsets::assign` are one function. -/
theorem same_assign : bald_layout_bin_order.bald_arithmetic.offsets.assign = bald_layout_bin_serial.bald_arithmetic.offsets.assign := rfl

private theorem reads {read : Id → Result OffsetAssign.Row} {owner : StoreInput.Place → Id} {room : StoreInput.Place → RunPacking.Item} :
    ∀ {mine : List StoreInput.Place} {ys : List OffsetAssign.Row}, (∀ a ∈ mine, ∃ x, read (owner a) = ok x ∧ OffsetAssign.item x = room a) →
      each read (mine.map owner) = ok ys → ys.map OffsetAssign.item = mine.map room
  | [], ys, _, run => by
    simp only [List.map_nil,each,ok.injEq] at run
    simp [← run]
  | a :: mine, ys, rooms, run => by
    obtain ⟨x,gave,is⟩ := rooms a (by simp)
    simp only [List.map_cons,each,gave,bind_ok] at run
    obtain ⟨zs,more,run⟩ := LaidOut.first run
    cases (by simpa using run : _ = ys)
    simp [is,reads (fun a m => rooms a (by simp [m])) more]

/-- `owner` is the number of an input, and `read` is how far it advances the section and its alignment. `later` says that the rest of the
link keeps the offsets. -/
theorem rows_sorted {σ : Type} [bald_layout_bin_order.Foreign σ] {s : Sections} {m : Match} {k : Nat} {meant : StoreInput.Place → Part}
    {mine : List StoreInput.Place} {owner : StoreInput.Place → Id} {read : Id → Result OffsetAssign.Row} {rows new : Table}
    {old out : bald_layout_bin_order.bald_layout_merge_types.OutputSection} (placed : LaidOut.Placed read rows new old out (mine.map owner))
    (rooms : ∀ a ∈ mine, ∃ x, read (owner a) = ok x ∧ OffsetAssign.item x = (cargo (meant a)).2)
    (later : ∀ a ∈ mine, ∀ x, offset new (owner a) = some x → TableRows.Row s m (meant a) k x.val) :
    ∀ e ∈ mine.zip (TableRows.slots meant mine), TableRows.Row s m (meant e.1) k e.2 := by
  obtain ⟨geometry,offsets,size,gave,packs,_,has,_⟩ := placed.packs
  have items := reads rooms gave
  rw [same_assign] at packs
  obtain ⟨r,offsets',run,done_⟩ := OffsetAssign.assign_exact geometry
  have e := packs.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  by_cases good : (∀ x ∈ geometry.val, AlignUp.Power x.2) ∧ RunPacking.Fits 0 (geometry.val.map OffsetAssign.item)
  swap
  · obtain ⟨_,no⟩ := done_.fails good; cases no
  obtain ⟨_,_,pack,_⟩ := done_.fits good.1 good.2
  have slots : offsets.val.map (·.1.val) = TableRows.slots meant mine := by
    have := congrArg Prod.fst pack
    rw [items] at this
    exact this
  have long : offsets.val.length = mine.length := by
    have := congrArg List.length slots
    simpa [TableRows.slots,RunPacking.pack_length] using this
  rintro ⟨a,n⟩ me
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp me
  obtain ⟨here,there⟩ := List.getElem?_zip_eq_some.mp at_
  rw [← slots,List.getElem?_map] at there
  obtain ⟨x,offs,rfl⟩ := Option.map_eq_some_iff.mp there
  exact later a (List.mem_of_getElem? here) x.1 (has (by simp [long]) i (owner a) x (by rw [List.getElem?_map,here]; rfl) offs)

#print axioms rows_sorted
end SortedRows
