import ArrangeClaims
import RowOrigin

/-! Count the inputs of an ordinary GNU output section in delivery order. Only the passage to
offsets needs to know whether the omitted inputs or the tail can change the packed size. -/
open LinkObjects LinkReference BaldStage RowFollows
open BinDelivers (Tail pieces)
namespace ArrangeClaims
variable {σ : Type} [bald_output_apply_types.Foreign σ]
  {d : Demand} {raw : List ByteArray} {sizes : List Nat} {s : Sections} {m : BaldStage.Match}
  {b : BaldStage.Binding σ} {t : Target} (R : Ran d raw sizes s m b t)

/-- Keep the sort chosen by the binner, including zero-sized reference parts. -/
def Ran.counted (k : Nat) : List Part :=
  ((R.mine k).map R.meant).filter fun p => (t.job.parts.map (·.block.id)).contains p.block.id

theorem Ran.counted_once (k : Nat) : (R.counted k).Nodup :=
  (R.once k).filter _

/-- An ID from the program identifies the entire part, not just its size or name. -/
theorem Ran.counted_iff {k : Nat} {p : Part} :
    p ∈ R.counted k ↔ p ∈ t.job.parts ∧ ∃ a ∈ R.mine k, R.meant a = p := by
  simp only [Ran.counted,List.mem_filter,List.mem_map,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨a,ma,rfl⟩,q,mq,eq⟩
    obtain ⟨here,loaded,_⟩ := R.kept.members k a ma
    rw [R.own a here loaded q (List.mem_append_left _ mq) eq]
    exact ⟨mq,a,ma,R.own a here loaded q (List.mem_append_left _ mq) eq⟩
  · rintro ⟨mp,held⟩
    exact ⟨held,p,mp,rfl⟩

theorem Ran.home {k : Nat} {p : Part} (mp : p ∈ R.counted k) : R.out p.block.id = k := by
  obtain ⟨_,a,ma,rfl⟩ := (R.counted_iff).mp mp
  exact (R.kept.members k a ma).2.2

/-- Arrays are always binned. For other named inputs, exclude merging and later additions
such as COMMON symbols. Sorting the bin preserves membership. -/
theorem Ran.counted_exact {k : Nat}
    (plain : ∀ p ∈ t.job.parts, R.out p.block.id = k → LinkArrays.family p.name = none →
      Copied s m t p ∧ Tail.part p ∉ R.tail k) :
    ∀ p, p ∈ R.counted k ↔ p ∈ t.job.parts ∧ R.out p.block.id = k := by
  intro p
  refine ⟨fun h => ⟨(R.counted_iff.mp h).1,R.home h⟩,fun ⟨mp,home⟩ => R.counted_iff.mpr ⟨mp,?_⟩⟩
  cases family : LinkArrays.family p.name with
  | some f =>
    rw [← home]
    exact R.held p mp (.inl (by simp [family]))
  | none =>
    obtain ⟨copied,early⟩ := plain p mp home family
    rcases R.kept.whole_ p copied with ⟨a,ma,la,rfl⟩ | later
    · obtain ⟨_,_,made⟩ := R.kept.made a ma la
      rw [← home]
      exact ⟨a,made.sorted.mem_iff.mpr (List.mem_filter.mpr ⟨ma,by simp⟩),rfl⟩
    · exact absurd (home ▸ later) early

/-- **The permutation in Named.Spans.** Pick the section of the first named part, since
different GNU classes can have the same output name. -/
theorem Ran.leading (scanned : Scanned t)
    (delivered : BinDelivers.Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail)
    {e : SectionBounds.Edge} {p : Part}
    (first : (t.job.parts.filter fun q => e.ids.contains q.block.id).head? = some p)
    (called : ∀ q ∈ t.job.parts, e.ids.contains q.block.id = true ↔ Named.outputName q.name = e.secName)
    (plain : ∀ q ∈ t.job.parts, R.out q.block.id = R.out p.block.id → LinkArrays.family q.name = none →
      Copied s m t q ∧ Tail.part q ∉ R.tail (R.out p.block.id)) :
    (R.counted (R.out p.block.id)).Perm (Named.leading (t.job.parts.filter fun q => e.ids.contains q.block.id)) := by
  have unique := unique_parts scanned
  rw [List.map_append] at unique
  refine row_leads (BinDelivers.rows_of_delivered delivered) (List.nodup_append.mp unique).1 called ?_ ?_
    (R.counted_once _) (R.counted_exact plain)
  · intro q h
    cases Option.some.inj (first.symm.trans h)
    rfl
  · intro h
    rw [h] at first
    cases first

private theorem thin_filter (keep : Part → Bool) (ps : List Part) (xs : List Cargo)
    (skip : ∀ p ∈ ps, keep p = false → p.size = 0 ∧ p.alignment ≤ 1)
    (empty : ∀ x ∈ xs, x.2.room = 0 ∧ x.2.align = 1) :
    Thin (ps.filter keep) (ps.map cargo ++ xs) := by
  induction ps with
  | nil =>
    simp only [List.filter_nil,List.map_nil,List.nil_append]
    clear skip
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨zero,one⟩ := empty x List.mem_cons_self
      exact .skip zero one (ih fun y my => empty y (List.mem_cons_of_mem _ my))
  | cons p ps ih =>
    have rest := ih fun q mq => skip q (List.mem_cons_of_mem _ mq)
    simp only [List.map_cons,List.cons_append,List.filter_cons]
    cases h : keep p with
    | true => exact .part rest
    | false =>
      obtain ⟨zero,one⟩ := skip p List.mem_cons_self h
      exact .skip zero (Nat.max_eq_left one) rest

/-- An empty input with strict alignment can move the next input, so it cannot be
discarded merely because it has no bytes. -/
theorem Ran.thin {k : Nat}
    (omitted : ∀ a ∈ R.mine k, R.meant a ∉ t.job.parts → (R.meant a).size = 0 ∧ (R.meant a).alignment ≤ 1)
    (empty : ∀ x ∈ R.tail k, x.cargo.2.room = 0 ∧ x.cargo.2.align = 1) :
    Thin (R.counted k) (pieces R.meant (R.mine k) (R.tail k)) := by
  unfold pieces
  rw [show (R.mine k).map (fun a => cargo (R.meant a)) = ((R.mine k).map R.meant).map cargo by rw [List.map_map]; rfl]
  refine thin_filter _ _ _ ?_ ?_
  · intro p mp missing
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mp
    exact omitted a ma fun h => by
      have present := List.contains_iff_mem.mpr (List.mem_map_of_mem (f := fun p : Part => p.block.id) h)
      exact Bool.false_ne_true (missing.symm.trans present)
  · intro x mx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    exact empty y my

/-- Use the same counted list for the permutation and the packing proof. No separate
ordering hypothesis or choice of witness is needed. -/
theorem Ran.follows
    (delivered : BinDelivers.Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail)
    {g : Plan} {k size : Nat}
    (omitted : ∀ a ∈ R.mine k, R.meant a ∉ t.job.parts → (R.meant a).size = 0 ∧ (R.meant a).alignment ≤ 1)
    (empty : ∀ x ∈ R.tail k, x.cargo.2.room = 0 ∧ x.cargo.2.align = 1)
    (place : ∀ p ∈ t.job.parts, R.out p.block.id = k →
      g.place p.block.id = seatOf R.out (fun i => pieces R.meant (R.mine i) (R.tail i)) p.block.id)
    (full : size = (RunPacking.pack 0 ((pieces R.meant (R.mine k) (R.tail k)).map Prod.snd)).2) :
    NamedBounds.Follows g 0 (R.counted k) size ∧ ∀ p ∈ R.counted k, (g.place p.block.id).1 = k :=
  follows_row (BinDelivers.rows_of_delivered delivered) (R.thin omitted empty) (fun _ h => R.home h)
    (fun p h => place p (R.counted_iff.mp h).1 (R.home h)) full

/-- **Ordinary GNU links.** The very same list witnesses the GNU alternative of
`NamedBounds.spans` on the original job and follows the delivered offsets. No layout
or header facts enter the permutation. -/
theorem Ran.ordinary (scanned : Scanned t)
    (delivered : BinDelivers.Delivered d sizes s m b t R.out R.last R.all R.meant R.mine R.tail)
    {j : Job} (ordinary : t.job = Named.unframed j)
    {r : Request} {c : Named.Choice} (resolved : Named.Resolves r c j) (script : r.options.script = none)
    {x : SectionBounds.Binding} (bound : x ∈ c.bounds)
    (small : x.edge.secName ≠ LinkReserved.ascii "LARGE_COMMON")
    (numbers : ∀ p ∈ t.job.parts, Order.numbered p.name = true)
    {p : Part} (first : (j.parts.filter fun q => x.edge.ids.contains q.block.id).head? = some p)
    {k : Nat} (home : R.out p.block.id = k)
    (plain : ∀ q ∈ t.job.parts, R.out q.block.id = k → LinkArrays.family q.name = none →
      Copied s m t q ∧ Tail.part q ∉ R.tail k)
    {g : Plan} {size : Nat}
    (omitted : ∀ a ∈ R.mine k, R.meant a ∉ t.job.parts → (R.meant a).size = 0 ∧ (R.meant a).alignment ≤ 1)
    (empty : ∀ x ∈ R.tail k, x.cargo.2.room = 0 ∧ x.cargo.2.align = 1)
    (place : ∀ q ∈ t.job.parts, R.out q.block.id = k →
      g.place q.block.id = seatOf R.out (fun l => pieces R.meant (R.mine l) (R.tail l)) q.block.id)
    (full : size = (RunPacking.pack 0 ((pieces R.meant (R.mine k) (R.tail k)).map Prod.snd)).2) :
    (R.counted k).Perm (Named.leading (j.parts.filter fun q => x.edge.ids.contains q.block.id)) ∧
      NamedBounds.Follows g 0 (R.counted k) size ∧ ∀ q ∈ R.counted k, (g.place q.block.id).1 = k := by
  refine ⟨?_,R.follows delivered omitted empty place full⟩
  rw [ordinary] at numbers
  obtain ⟨called,same⟩ := bound_ids resolved script bound small numbers
  rw [← ordinary] at called same
  rw [← same] at first ⊢
  subst k
  exact R.leading scanned delivered first called plain

#print axioms Ran.counted_once
#print axioms Ran.counted_iff
#print axioms Ran.counted_exact
#print axioms Ran.leading
#print axioms Ran.thin
#print axioms Ran.follows
#print axioms Ran.ordinary
end ArrangeClaims
