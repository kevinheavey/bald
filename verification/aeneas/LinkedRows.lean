import LinkedOrder
import LinkedSort
import OffsetAssign

/-! `Packed` of `LinkedOrder` from the functions that `apply_link_order` calls for one output section: `sort_linked`, then
`offsets::assign`, then `store`. -/
open Aeneas Aeneas.Std Result
namespace LinkedRows
open BaldStage LinkReference LinkObjects LinkedOrder
open bald_layout_bin_order (Linked sort_linked)
open StoredOffsets (Id)

variable {g : Plan} {t : Target}

/-- What the inputs of the sort say about the records in output section `k`. `lld` is the mode, `owner` names the input of a
part, and `room` is how far an input advances the output section. -/
structure Rows (g : Plan) (t : Target) (rank : Nat → Nat) (k : Nat) (lld : Bool) (owner : Part → Id) (room : Id → Nat) (rows : List Linked) : Prop where
  each : ∀ p ∈ (g.cut t).parts, 0 < p.size → (g.place p.block.id).1 = k → ∀ o ∈ p.block.linkOrder, ∃ r ∈ rows, r.input = owner p ∧
    r.last ≠ lld ∧ r.rank.val = rank (g.place o).1 ∧ r.offset.val = (g.place o).2
  fits : ∀ p ∈ (g.cut t).parts, 0 < p.size → (g.place p.block.id).1 = k → p.block.linkOrder.isSome → p.size ≤ room (owner p)

/-- One line for `Packed`. -/
def line (lld : Bool) (r : Linked) (x : OffsetAssign.Row) : Row := ⟨r.last != lld,r.rank.val,r.offset.val,OffsetAssign.item x⟩

/-- **The records are in the order of what they describe, and packed.** `offset` is the table of offsets after `store`. -/
theorem packed {rank : Nat → Nat} {k : Nat} {lld : Bool} {owner : Part → Id} {room : Id → Nat} {par : bald_par.Par} {rows out : Slice Linked}
    (given : Rows g t rank k lld owner room rows.val) (sort : sort_linked par rows = ok out)
    {geometry new : Slice OffsetAssign.Row} {size : Std.U64} (length : geometry.val.length = out.val.length)
    (rooms : ∀ (i : Nat) r x, out.val[i]? = some r → geometry.val[i]? = some x → x.1.val = room r.input)
    (assign : bald_layout_bin_serial.bald_arithmetic.offsets.assign geometry = ok (.Ok size,new))
    {offset : Id → Option Std.U64} (stored : ∀ (i : Nat) r x, out.val[i]? = some r → new.val[i]? = some x → offset r.input = some x.1)
    (places : ∀ p ∈ (g.cut t).parts, (g.place p.block.id).1 = k → (offset (owner p)).map (·.val) = some (g.place p.block.id).2) :
    Packed g t rank k ((out.val.zip geometry.val).map fun e => line lld e.1 e.2) := by
  obtain ⟨out',run,same,sorted⟩ := LinkedSort.sort_exact par rows
  obtain rfl : out = out' := by simpa using sort.symm.trans run
  obtain ⟨r,new',run',done_⟩ := OffsetAssign.assign_exact geometry
  have e := assign.symm.trans run'
  simp only [ok.injEq,Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  have items : ((out.val.zip geometry.val).map fun e => line lld e.1 e.2).map Row.item = geometry.val.map OffsetAssign.item := by
    rw [List.map_map]
    show (out.val.zip geometry.val).map (OffsetAssign.item ∘ Prod.snd) = _
    rw [← List.map_map,List.map_snd_zip (by omega)]
  by_cases good : (∀ x ∈ geometry.val, AlignUp.Power x.2) ∧ RunPacking.Fits 0 (geometry.val.map OffsetAssign.item)
  swap
  · obtain ⟨_,no⟩ := done_.fails good; cases no
  obtain ⟨_,-,pack,-⟩ := done_.fits good.1 good.2
  have offsets := congrArg Prod.fst pack
  simp only at offsets
  refine ⟨?_,?_,fun p mem live at_ o eo => ?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt a b
    simp only [List.length_map,List.length_zip] at hi hj
    simp only [List.getElem_map,List.getElem_zip,line,bne_iff_ne,ne_eq] at a b ⊢
    refine LinkedSort.less (List.pairwise_iff_getElem.mp sorted i j (by omega) (by omega) lt) ?_
    revert a b
    cases lld <;> cases (out.val[i]'(by omega)).last <;> cases (out.val[j]'(by omega)).last <;> simp
  · rw [items]
    intro x m
    obtain ⟨y,there,rfl⟩ := List.mem_map.mp m
    exact (good.1 y there).pos
  · obtain ⟨r,mr,own,described,rk,of⟩ := given.each p mem live at_ o eo
    obtain ⟨i,f⟩ := List.mem_iff_getElem?.mp (same.mem_iff.mpr mr)
    have lt := (List.getElem?_eq_some_iff.mp f).1
    have h := List.getElem?_eq_getElem (l := geometry.val) (i := i) (by omega)
    generalize geometry.val[i]'(by omega) = x at h
    have count : new.val.length = geometry.val.length := by
      have := congrArg List.length offsets
      simpa [RunPacking.pack_length] using this
    have q := List.getElem?_eq_getElem (l := new.val) (i := i) (by omega)
    generalize new.val[i]'(by omega) = y at q
    have put := places p mem at_
    rw [← own,stored i r y f q] at put
    refine ⟨i,line lld r x,?_,by simpa [line] using described,rk,of,?_,?_⟩
    · rw [List.getElem?_map,show (out.val.zip geometry.val)[i]? = some (r,x) from List.getElem?_zip_eq_some.mpr ⟨f,h⟩]; rfl
    · have := given.fits p mem live at_ (by rw [eo]; rfl)
      rw [← own,← rooms i r x f h] at this
      exact this
    · rw [items,← offsets,List.getElem?_map,q]
      exact put

#print axioms packed
end LinkedRows
