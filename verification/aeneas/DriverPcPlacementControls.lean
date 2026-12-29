import DriverPcPlacementValue

/-! Perturb the association or assigned storage while keeping the
serial producer intact. The hole test exercises the provider lookup. -/
open Aeneas Aeneas.Std Result
open DriverPcBinReturn (Stage Bin)
open DriverPcToPlaced (read)
open DriverPlacedWord (Host)
namespace DriverPcPlacement.Controls

variable {σ β : Type} [bald_output_header_layout.Foreign σ] [bald_output_content_validate.Foreign β]
  {x : HeaderHandover.Layout (σ := σ)} {seed a : BaldStage.Addresses} {initial : BaldStage.Sections}
  {links : Nat → Nat → Bool} {v : Stage} {b : Bin} {feed : DriverPcRetention.Feed}
  {text : Host} {job : DriverAppliedWord.CopySite β}

/-- Reading the other file's text row would still find a valid host,
but it would move the first contribution eight bytes forward. -/
theorem swapped (h : Bound v b x seed feed initial links a text job) :
    ¬ Fits v {b with placements := b.placements.reverse} a 0 1 (DriverPcHosts.text 8#u64) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,tables⟩ := h.placed.1
  have swap : read {b with placements := b.placements.reverse} 0 1 = read b 1 1 := by
    simp only [DriverPcToPlaced.read,tables]
    rfl
  obtain ⟨_,_,_,orig,first,_⟩ := h.rows 0 1 (DriverPcHosts.text 8#u64)
    (by rw [DriverClassifiedFeeds.order]; exact List.mem_cons_self)
  rintro ⟨i,off,_,wrong,second,_⟩
  rw [orig] at wrong
  have same := Prod.mk.inj (Option.some.inj wrong)
  rw [swap,(DriverPcToPlaced.six h.placed.2.1).2.2.2.1] at second
  rw [(DriverPcToPlaced.six h.placed.2.1).1] at first
  have zero := (Prod.mk.inj (Option.some.inj first)).2
  have eight := (Prod.mk.inj (Option.some.inj second)).2
  omega

/-- Applying the traversal filter to storage would lose a delivered
row even though no bytes of that row need to be copied. -/
theorem truncated (h : Bound v b x seed feed initial links a text job) :
    ¬ Fits v b {a with outputs := a.outputs.take 2} 1 3 DriverPcHosts.bss := by
  rintro ⟨i,_,_,_,rd,found,_⟩
  rw [(DriverPcToPlaced.six h.placed.2.1).2.2.2.2.2] at rd
  simp only [Option.some.injEq,Prod.mk.injEq,ok.injEq] at rd
  obtain ⟨rfl,_⟩ := rd
  have lt : 2 < (a.outputs.take 2).length := (List.getElem?_eq_some_iff.mp found).1
  rw [List.length_take] at lt
  omega

theorem missing {ρ : Type} [bald_layout_assign_symbols.Foreign ρ]
    (h : Bound v b x seed feed initial links a text job) (blank : ValueOutput (ρ := ρ))
    (src : DriverProductionApplyValue.Site ρ) :
    load {initial with placements := fun _ _ => none} a h.small blank src = none := rfl

#print axioms swapped
#print axioms truncated
#print axioms missing
end DriverPcPlacement.Controls
