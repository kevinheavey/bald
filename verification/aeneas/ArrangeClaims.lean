import TableRows

/-! Stage 83 for GNU mode. `Supplied` lists what is still assumed about Bald's `arrange`: it runs the proved binners,
the proved sort of constructors and the proved packing of COMMON symbols, and stores their results in its tables.
`whole` proves the first part of `ArrangeClaim` from it. -/
open LinkReference
namespace ArrangeClaims
open StoreInput BinDelivers BaldStage DeliverSteps
open LinkResolve hiding Demand
variable {σ : Type} [bald_output_apply_types.Foreign σ]

/-- One run of `arrange`. -/
structure Ran (d : BaldStage.Demand) (sizes : List Nat) (s : Sections) (m : BaldStage.Match) (b : BaldStage.Binding σ) (t : Target) where
  out : Nat → Nat
  last : bald_layout_bin_serial.bald_layout_script_types.OutSecs
  all : List Place
  meant : Place → BinDelivers.Part
  mine : Nat → List Place
  tail : Nat → List Tail
  /-- The file and the number of an input. -/
  spot : BinDelivers.Part → Nat × Nat
  kept : Kept d sizes s m b t out last all meant mine tail
  once : ∀ k, ((mine k).map meant).Nodup
  /-- Each input has a row with its slot. Without a sort it is the row of the binner (`PlacedClasses.class_placed`).
  After one, `StoredOffsets.store_exact` stored the offset that `OffsetAssign.assign_exact` gave. -/
  rows : ∀ k, ((∀ a ∈ mine k, mine k = all.filter (·.2.1 == a.2.1)) ∧ ∀ a ∈ mine k, TableRows.Row s m (meant a) k a.2.2) ∨
    ∀ e ∈ (mine k).zip (TableRows.slots meant (mine k)), TableRows.Row s m (meant e.1) k e.2
  /-- Output sections have small numbers. -/
  small : ∀ p, Copied s m t p → out p.block.id < 2^32 - 3
  /-- The tables have the slots of COMMON symbols and of the note, too. -/
  rest : ∀ p, Copied s m t p → ∀ q n, .part q ∈ tail (out p.block.id) →
    (BaldStage.cargo q,n) ∈ BaldStage.slotted (pieces meant (mine (out p.block.id)) (tail (out p.block.id))) →
      ∀ es, BaldStage.Spot s m b t.job.source.input es q.block.id (out p.block.id,n)
  /-- Bald merges no section without bytes. -/
  zeros : ∀ p ∈ t.job.parts, p.zeroFill = true → Copied s m t p
  /-- The order of the command line is the order of these numbers. -/
  spots : ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, Order.before d.named p q → ConstructorOrder.earlier (spot p) (spot q)
  /-- Constructors are inputs of the binners, and `ConstructorSort.sort_exact` sorted them. -/
  held : ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome → ∃ a ∈ mine (out p.block.id), meant a = p
  sorted : (∀ p ∈ t.job.parts, Order.numbered p.name = true) → ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome →
    ((mine (out p.block.id)).map fun a => ArrayRows.entry spot (meant a)).Pairwise fun x y => ¬ConstructorOrder.Below y x
  /-- Nothing sorts `.init` and `.fini`, and only pieces of the routine have bytes there (`Separate.routines`). -/
  routine : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, ∃ k,
    (∀ p ∈ t.job.parts, LinkObjects.startup p.name p.flags = true → p.name = n → out p.block.id = k ∧ ∃ a ∈ mine k, meant a = p) ∧
    (∀ a ∈ mine k, 0 < (meant a).size → meant a ∈ t.job.parts ∧ LinkObjects.startup (meant a).name (meant a).flags = true ∧ (meant a).name = n) ∧
    (mine k).Pairwise fun a c => ¬Order.before d.named (meant c) (meant a)

/-- Everything that the proof of stage 83 assumes. -/
def Supplied (s : Stages σ) : Prop :=
  ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t → Nonempty (Ran d sizes o m p.binding t)

variable {d : BaldStage.Demand} {sizes : List Nat} {s : Sections} {m : BaldStage.Match} {b : BaldStage.Binding σ} {t : Target}

theorem Ran.delivered (R : Ran d sizes s m b t) (scanned : Scanned t) :
    Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail where
  toKept := R.kept
  tables := TableRows.tables R.small (fun k => (R.rows k).elim (fun h => TableRows.rows_binned R.kept h.1 h.2) id) R.rest
  arrays := fun numbers p mp some_ q mq same first =>
    .inr (.inr (arrays_delivered R.kept.meets R.held (R.sorted numbers) R.spots p mp some_ q mq same first))
  routines n mn := by
    obtain ⟨k,home,filled,order⟩ := R.routine n mn
    have unique := unique_parts scanned
    rw [List.map_append] at unique
    exact routines_delivered (List.nodup_append.mp unique).1 R.once k home filled order

/-- **Stage 83.** -/
theorem whole {s : Stages σ} (supplied : Supplied s) : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t →
      ∃ (stored joined : List Nat) (place : Nat → Nat × Nat), Mixes t stored ∧ ∀ g : Plan, g.stored = stored →
        (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) → Merged o m p.binding t g →
          Arranged d sizes o m p.binding t g := by
  refine whole_of_bins fun files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned => ?_
  obtain ⟨R⟩ := supplied files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned
  exact ⟨_,_,binned_of_rows (rows_of_delivered (R.delivered scanned)),R.zeros⟩

#print axioms whole
end ArrangeClaims
