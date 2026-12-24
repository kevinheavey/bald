import TableRows
import CommonRows
import NumberedRows
import TlsParts
import ThreadSections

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
  /-- An output section has thread-local inputs only, or none
  (`ThreadSections.alike` for the serial binner, `RunKinds.gnu_alike` for the parallel one). -/
  kinds : ∀ a ∈ all, ∀ c ∈ all, c.2.1 = a.2.1 → ThreadSections.tls c.1.flags = ThreadSections.tls a.1.flags
  /-- Merged sections and COMMON symbols do not go to one with thread-local data. -/
  others : ∀ a ∈ all, Loaded a → meant a ∈ t.tls → ∀ p ∈ t.job.parts, (∀ c ∈ all, Loaded c → meant c ≠ p) →
    out p.block.id ≠ out (meant a).block.id
  /-- Output sections have small numbers. -/
  small : ∀ p, Copied s m t p → out p.block.id < 2^32 - 3
  /-- What a step appends to a section: pieces, a block of COMMON symbols, and pieces. The table of COMMON symbols has the
  offsets of the block, which `CommonPack.pack_exact` packs from the end of the section on. -/
  blocks : ∀ k, ∃ (before : List Tail) (cs : List BinDelivers.Part) (after : List Tail), tail k = before ++ (cs.map .part ++ after) ∧
    (∀ e ∈ cs.zip (RunPacking.pack (RunPacking.pack 0 ((pieces meant (mine k) before).map Prod.snd)).2 (cs.map fun p => (BaldStage.cargo p).2)).1,
      CommonRows.Row s b t.job.source.input e.1 k e.2) ∧
    /- The other part is the note for a build ID. -/
    ∀ q n, .part q ∈ before ++ after → (BaldStage.cargo q,n) ∈ BaldStage.slotted (pieces meant (mine k) (tail k)) →
      ∀ es, BaldStage.Spot s m b t.job.source.input es q.block.id (k,n)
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

/-- What later steps append has the places of the tables, too. -/
theorem Ran.rest (R : Ran d sizes s m b t) (k : Nat) (q : BinDelivers.Part) (n : Nat) (mq : .part q ∈ R.tail k)
    (me : (BaldStage.cargo q,n) ∈ BaldStage.slotted (pieces R.meant (R.mine k) (R.tail k))) (es) :
    BaldStage.Spot s m b t.job.source.input es q.block.id (k,n) := by
  obtain ⟨before_,cs,after,shape,rows,others⟩ := R.blocks k
  have split : pieces R.meant (R.mine k) (R.tail k) = pieces R.meant (R.mine k) before_ ++ (cs.map BaldStage.cargo ++ after.map Tail.cargo) := by
    have same : (cs.map Tail.part).map Tail.cargo = cs.map BaldStage.cargo := by rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    simp only [pieces,shape,List.map_append,same,List.append_assoc]
  by_cases common : q ∈ cs
  · have once := R.kept.once k
    rw [split] at once me
    exact CommonRows.block_spots once (Eq.refl _) rows q common n me
  · refine others q n ?_ me es
    rw [shape] at mq
    simp only [List.mem_append,List.mem_map] at mq ⊢
    rcases mq with h | ⟨_,h,e⟩ | h
    · exact .inl h
    · cases e; exact absurd h common
    · exact .inr h

/-- Thread-local data has output sections of its own. -/
theorem Ran.alone (R : Ran d sizes s m b t) (chosen : Selects d t) : ∀ a ∈ R.all, Loaded a → R.meant a ∈ t.tls →
    ∀ p ∈ t.job.parts, R.out p.block.id ≠ R.out (R.meant a).block.id := by
  intro a ma la mt p mp near
  by_cases stored : ∃ c ∈ R.all, Loaded c ∧ R.meant c = p
  · obtain ⟨c,mc,lc,rfl⟩ := stored
    have same := R.kinds a ma c mc ((R.kept.numbers c mc a ma lc la).mp near)
    have bits (x : Place) (mx : x ∈ R.all) (lx : Loaded x) : LinkObjects.isTls (R.meant x).flags = decide (ThreadSections.tls x.1.flags ≠ 0#64) := by
      rw [← (R.kept.means x mx lx).flags,LinkObjects.isTls,Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,not_iff_not,← BitVec.toNat_inj]
      rfl
    have yes := chosen.kinds.1 _ mt
    have no := chosen.kinds.2 (List.ne_nil_of_mem mt) _ mp
    rw [bits a ma la] at yes
    rw [bits c mc lc,same,yes] at no
    cases no
  · exact R.others a ma la mt p mp (fun c mc lc eq => stored ⟨c,mc,lc,eq⟩) near

theorem Ran.delivered (R : Ran d sizes s m b t) (chosen : Selects d t) (scanned : Scanned t) :
    Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail where
  toKept := R.kept
  alone := R.alone chosen
  threads := chosen.kinds.1
  tables := TableRows.tables R.small (fun k => (R.rows k).elim (fun h => TableRows.rows_binned R.kept h.1 h.2) id) fun p _ q n mq me es => R.rest _ q n mq me es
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
  exact ⟨_,_,binned_of_rows (rows_of_delivered (R.delivered knows.selects scanned)),R.zeros⟩

/-- Bald's tables have rows for sections with contents and for COMMON symbols only. -/
def Tidy (s : Stages σ) : Prop :=
  ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ opt i ps, Offers d p.binding.Own opt → Decoded d opt i ps → Rowed o m p.binding p.files raw i ps

/-- **No two rows are about one section.** Stage 85 asks for this. -/
theorem numbered {s : Stages σ} (tidy : Tidy s) {files args d xs raw m p n sizes o t} (u : Understood s files args d xs raw m p)
    (linked : Linked files args) (scan : s.scan p = some n) (unwind : s.unwind p = some sizes) (arrange : s.arrange p n sizes = some o)
    (knows : Knows p.settings d raw p.files m p.binding p.live t) : Numbered o m p.binding t.job.source.input := by
  obtain ⟨opt,i,ps,offers,decoded,same,files_,_⟩ := knows.world
  subst same
  exact numbered_of_rows files_ decoded (tidy files args d xs raw m p n sizes o u linked scan unwind arrange opt _ ps offers decoded)

#print axioms whole
#print axioms numbered
end ArrangeClaims
