import BaldStageEntries
import BaldJoinLayout
import BaldStages

/-! From packed output sections to stage 83. `Binned` says that each output section is a row of slots
that do not overlap, one for each input and one for each range of merged entries. Then the plan that
puts each input at its slot is as `Arranged` asks, however stage 84 divides the merged sections. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference LinkResolve
variable {σ : Type} [Foreign σ]

/-- What takes up room in an output section. -/
inductive Holder where
  | input (id : Nat)
  /-- A range for merged entries. -/
  | pool

structure Slot where
  holder : Holder
  start : Nat
  size : Nat

/-- The part is copied as a whole. -/
def Copied (s : Sections) (m : Match) (t : Target) (p : Part) : Prop :=
  p ∈ t.job.parts ++ t.tls ∧ ∀ file sec pl n, file < m.slots.length → s.placements file sec = some pl →
    pl.checked_merge_map = .ok (some n) → p.block.id ≠ m.section file sec

/-- The output section of an input suits it. -/
structure Suits (s : Sections) (t : Target) (p : Part) (x : Nat × Nat) (o : bald_layout_merge_types.OutputSection) : Prop where
  inside : x.2 + p.size ≤ o.size.val
  aligned : x.2 % max 1 p.alignment = 0
  align : max 1 p.alignment ∣ max 1 o.align.val
  shown : 0 < p.size → Shown t.job.parts p o.flags.val
  /-- Only zeros can go to a section that the file does not store. -/
  zero : o.sh_type.val = 8 → 0 < p.size → p.zeroFill = true
  mixes : p.zeroFill = true → o.sh_type.val ≠ 8 → Named.mixed p.name = true
  lane : p ∈ t.tls → 0 < p.size → isTls o.flags.val = true
  lodges : Lodges o p

/-- One part lies before the other in an output section. -/
def Before (seat : Nat → Nat × Nat) (p q : Part) : Prop :=
  (seat p.block.id).1 = (seat q.block.id).1 ∧ (seat p.block.id).2 + p.size ≤ (seat q.block.id).2

/-- Stage 84 leaves a part with these flags alone. -/
def Lone (p : Part) : Prop := ¬(p.flags &&& 16 ≠ 0 ∧ p.flags &&& 3 = 2 ∧ p.flags &&& 0x480 = 0)

/-- What the binning passes have to deliver. -/
structure Binned (d : Demand) (sizes : List Nat) (s : Sections) (m : Match) (b : Binding σ) (t : Target) (seat : Nat → Nat × Nat)
    (row : Nat → List Slot) : Prop where
  packed : ∀ k, (row k).Pairwise fun x y => x.start + x.size ≤ y.start
  seated : ∀ p, Copied s m t p → ⟨.input p.block.id,(seat p.block.id).2,p.size⟩ ∈ row (seat p.block.id).1
  pools : ∀ k, ∀ r ∈ s.pools k, ⟨.pool,r.1,r.2⟩ ∈ row k
  /-- The tables give each input its seat. -/
  spots : ∀ p, Copied s m t p → ∀ es, Spot s m b t.job.source.input es p.block.id (seat p.block.id)
  suits : ∀ p, Copied s m t p → ∃ o, s.outputs[(seat p.block.id).1]? = some o ∧ Suits s t p (seat p.block.id) o
  generated : ∀ p, Copied s m t p → 0 < p.size →
    (seat p.block.id).1 ∉ s.frames ∧ (seat p.block.id).1 ∉ s.metadata ∧
      (s.note = some (seat p.block.id).1 → ∃ n, m.note = some n ∧ p.block.id = 1 + LinkIndex.stride * n)
  /-- Merged entries go to output sections that no other stage writes. -/
  merging : ∀ k, s.pools k ≠ [] → k ∉ s.frames ∧ k ∉ s.metadata ∧ s.note ≠ some k
  notes : ∀ k ∈ s.frames, s.note ≠ some k ∧ k ∉ s.metadata
  rooms : List.Forall₂ (fun k n => ∃ o, s.outputs[k]? = some o ∧ o.size.val = n) s.frames sizes
  threads : ∀ p ∈ t.tls, isTls p.flags = true
  /-- Constructors and routines are not merged. -/
  whole : ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome ∨ startup p.name p.flags = true → Lone p
  arrays : (∀ p ∈ t.job.parts, Order.numbered p.name = true) → ∀ p ∈ t.job.parts, (LinkArrays.family p.name).isSome →
    ∀ q ∈ t.job.parts, LinkArrays.family q.name = LinkArrays.family p.name → Order.first d.named p q →
      p.size = 0 ∨ q.size = 0 ∨ Before seat p q
  /-- The pieces of a routine fill their output section, up to padding. -/
  routines : ∀ n ∈ [".init",".fini"].map LinkReserved.ascii, ∃ qs : List Part,
    qs.Perm ((t.job.parts.filter fun p => startup p.name p.flags && p.name == n).filter (0 < ·.size)) ∧
    qs.Pairwise (fun p q => ¬Order.before d.named q p) ∧ ∀ x ∈ qs.zip qs.tail,
      Before seat x.1 x.2 ∧
        ∀ z ∈ row (seat x.1.block.id).1, 0 < z.size → z.start + z.size ≤ (seat x.1.block.id).2 + x.1.size ∨ (seat x.2.block.id).2 ≤ z.start

/-! ## The parts after stage 84 -/

/-- What stage 84 makes of a part: the same part with other fields, or entries. -/
structure Piecewise (g : Plan) (p : Part) (qs : List Part) : Prop where
  some_ : qs ≠ []
  alike : ∀ q ∈ qs, Alike q (Named.stored g.stored p)
  kind : (∃ q, qs = [q] ∧ SameShape (Named.stored g.stored p) q) ∨ ∃ e ∈ g.entries, e.owner = p.block.id
  owned : ∀ e ∈ g.entries, e.owner = p.block.id → ∃ q ∈ qs, q.block.id = e.id
  /-- A piece that is no entry is the whole part. -/
  rest : ∀ q ∈ qs, g.divided q.block.id ∨ SameShape (Named.stored g.stored p) q

theorem piecewise (g : Plan) (r : Resolve) (p : Part) : Piecewise g p (Entities.parts r g.entries (Named.stored g.stored p)) := by
  have shape := pieces_shape r g.entries (Named.stored g.stored p)
  have own (e : Entities.Entry) (me : e ∈ g.entries) (eq : e.owner = p.block.id) :
      e ∈ g.entries.filter (·.owner == (Named.stored g.stored p).block.id) :=
    List.mem_filter.mpr ⟨me,beq_iff_eq.mpr (eq.trans (stored_id ..).symm)⟩
  refine ⟨shape.1,shape.2,?_,?_,?_⟩ <;> unfold Entities.parts <;> dsimp only <;> split
  · exact .inl ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rename_i some_
    obtain ⟨e,there⟩ := List.exists_mem_of_ne_nil (g.entries.filter (·.owner == (Named.stored g.stored p).block.id))
      fun none_ => some_ (by rw [none_]; rfl)
    obtain ⟨me,own⟩ := List.mem_filter.mp there
    exact .inr ⟨e,me,(beq_iff_eq.mp own).trans (stored_id ..)⟩
  · rename_i none_
    intro e me eq
    have := own e me eq
    rw [List.isEmpty_iff.mp none_] at this
    cases this
  · exact fun e me eq => ⟨_,List.mem_map_of_mem (own e me eq),rfl⟩
  · intro q mq
    rw [List.mem_singleton.mp mq]
    exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro q mq
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp mq
    exact .inl ⟨e,(List.mem_filter.mp me).1,rfl⟩

theorem unsplit {g : Plan} (none_ : g.entries = []) (p : Part) : Piecewise g p [Named.stored g.stored p] where
  some_ := by simp
  alike q mq := by rw [List.mem_singleton.mp mq]; exact ⟨rfl,rfl,rfl,.inl rfl⟩
  kind := .inl ⟨_,rfl,SameShape.refl _⟩
  owned e me := by rw [none_] at me; cases me
  rest q mq := by rw [List.mem_singleton.mp mq]; exact .inr (SameShape.refl _)

/-- Every part of the program with its pieces. -/
structure Cutting (g : Plan) (t : Target) (c l : List (Part × List Part)) : Prop where
  code : c.map Prod.fst = t.job.parts
  data : l.map Prod.fst = t.tls
  cut : (g.cut t).parts = c.flatMap Prod.snd
  tls : g.tls t = l.flatMap Prod.snd
  each : ∀ x ∈ c ++ l, Piecewise g x.1 x.2

private theorem paired {ps : List Part} (f : Part → List Part) :
    (ps.map fun p => (p,f p)).map Prod.fst = ps ∧ (ps.map fun p => (p,f p)).flatMap Prod.snd = ps.flatMap f := by
  constructor
  · rw [List.map_map]; exact List.map_id _
  · rw [List.flatMap_map]

theorem cutting (g : Plan) (t : Target) : ∃ c l, Cutting g t c l := by
  have code : ∃ f : Part → List Part, (g.cut t).parts = t.job.parts.flatMap f ∧ ∀ p, Piecewise g p (f p) := by
    unfold Plan.cut Frames.Audit.cut
    split
    · rename_i none_
      refine ⟨fun p => [Named.stored g.stored p],?_,unsplit (List.isEmpty_iff.mp none_)⟩
      rw [store_parts,List.map_eq_flatMap]
    · refine ⟨_,?_,piecewise g (oracle (Named.store t.job g.stored).source.input)⟩
      show (Named.store t.job g.stored).parts.flatMap _ = _
      rw [store_parts,List.flatMap_map]
  have data : ∃ f : Part → List Part, g.tls t = t.tls.flatMap f ∧ ∀ p, Piecewise g p (f p) := by
    unfold Plan.tls Target.tls
    cases t.runtime with
    | none => exact ⟨_,rfl,piecewise g fun _ => none⟩
    | some x =>
      have first : Frames.Audit.initial x g.stored = x.tls.map (Named.stored g.stored) := by
        unfold Frames.Audit.initial
        split
        · rename_i none_
          rw [List.isEmpty_iff.mp none_]
          exact ((List.map_congr_left fun p _ => by simp [Named.stored]).trans (List.map_id _)).symm
        · rfl
      simp only [Option.map_some,Option.getD_some]
      unfold Frames.Audit.moved
      rw [first]
      split
      · rename_i none_
        refine ⟨fun p => [Named.stored g.stored p],?_,unsplit (List.isEmpty_iff.mp none_)⟩
        rw [List.map_eq_flatMap]
      · exact ⟨_,by rw [List.flatMap_map],piecewise g (oracle x.job.source.input)⟩
  obtain ⟨f,cut,one⟩ := code
  obtain ⟨h,tls,two⟩ := data
  refine ⟨t.job.parts.map fun p => (p,f p),t.tls.map fun p => (p,h p),(paired f).1,(paired h).1,cut.trans (paired f).2.symm,
    tls.trans (paired h).2.symm,fun x mx => ?_⟩
  rcases List.mem_append.mp mx with mx | mx <;> obtain ⟨p,_,rfl⟩ := List.mem_map.mp mx
  · exact one p
  · exact two p

theorem either {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {a b : α} (ma : a ∈ xs) (mb : b ∈ xs) (ne : a ≠ b) :
    R a b ∨ R b a := by
  induction h with
  | nil => cases ma
  | cons first _ ih =>
    rcases List.mem_cons.mp ma with rfl | ha <;> rcases List.mem_cons.mp mb with rfl | hb
    · exact absurd rfl ne
    · exact .inl (first _ hb)
    · exact .inr (first _ ha)
    · exact ih ha hb

/-- Parts with one number are one part. -/
theorem one_part {ps : List Part} (h : (ps.map (·.block.id)).Nodup) {p q : Part} (mp : p ∈ ps) (mq : q ∈ ps)
    (same : p.block.id = q.block.id) : p = q := by
  apply Classical.byContradiction
  intro ne
  rcases either (List.pairwise_map.mp h) mp mq ne with h | h
  · exact h same
  · exact h same.symm

theorem matched {α : Type} {R : α → α → Prop} {xs ys : List α} (h : List.Forall₂ R xs ys) : ∀ y ∈ ys, ∃ x ∈ xs, R x y := by
  induction h with
  | nil => intro _ m; cases m
  | cons first _ ih =>
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,first⟩
    · obtain ⟨x,mx,r⟩ := ih y m
      exact ⟨x,List.mem_cons_of_mem _ mx,r⟩

section Transport
variable {s : Sections} {m : Match} {b : Binding σ} {t : Target} {g : Plan} {c l : List (Part × List Part)}

theorem Cutting.all (h : Cutting g t c l) : (c ++ l).map Prod.fst = t.job.parts ++ t.tls ∧ g.parts t = (c ++ l).flatMap Prod.snd := by
  constructor
  · rw [List.map_append,h.code,h.data]
  · unfold Plan.parts
    rw [h.cut,h.tls,List.flatMap_append]

/-- A piece that is no entry comes from a part that has no table. -/
theorem Cutting.origin (h : Cutting g t c l) (merged : Merged s m b t g) {x : Part × List Part} (mx : x ∈ c ++ l) {q : Part}
    (mq : q ∈ x.2) (plain : ¬g.divided q.block.id) : Copied s m t x.1 ∧ SameShape (Named.stored g.stored x.1) q := by
  have shape := ((h.each x mx).rest q mq).resolve_left plain
  have id : q.block.id = x.1.block.id := shape.id.trans (stored_id ..)
  refine ⟨⟨h.all.1 ▸ List.mem_map_of_mem mx,fun file sec pl n lt placed table eq => plain ?_⟩,shape⟩
  exact merged.tabled file sec pl n lt placed table q (h.all.2 ▸ List.mem_flatMap.mpr ⟨x,mx,mq⟩) (id.trans eq)

/-- Stage 84 leaves such a part alone. -/
theorem Cutting.lone (h : Cutting g t c l) (merged : Merged s m b t g) (unique : ((t.job.parts ++ t.tls).map (·.block.id)).Nodup)
    {x : Part × List Part} (mx : x ∈ c ++ l) (lone : Lone x.1) :
    ∃ q, x.2 = [q] ∧ SameShape (Named.stored g.stored x.1) q ∧ ¬g.divided q.block.id := by
  -- No entry belongs to the part.
  have mine : ∀ e ∈ g.entries, e.owner ≠ x.1.block.id := by
    intro e me eq
    have divides := merged.divides.resolve_left fun none_ => by rw [none_] at me; cases me
    obtain ⟨-,_,there,owner,unit⟩ := divides.2.1 e me
    rw [store_parts] at there
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp there
    have there : x.1 ∈ t.job.parts ++ t.tls := h.all.1 ▸ List.mem_map_of_mem mx
    obtain rfl := one_part unique (List.mem_append_left _ mp) there ((stored_id ..).symm.trans (owner.symm.trans eq))
    have able := unit.1
    have flags : (Named.stored g.stored x.1).flags = x.1.flags := by unfold Named.stored; split <;> rfl
    simp only [Sharing.eligible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,flags] at able
    exact lone ⟨able.1.1.1.1.1.1.1.1.1,able.1.1.1.1.1.1.1.1.2,able.1.2⟩
  obtain ⟨q,one,shape⟩ := (h.each x mx).kind.resolve_right fun ⟨e,me,eq⟩ => mine e me eq
  refine ⟨q,one,shape,fun ⟨e,me,eq⟩ => ?_⟩
  -- An entry with the number of the part has a piece in another part.
  have divides := merged.divides.resolve_left fun none_ => by rw [none_] at me; cases me
  obtain ⟨-,_,there,owner,-⟩ := divides.2.1 e me
  rw [store_parts] at there
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp there
  have all := List.mem_append_left t.tls mp
  rw [← h.all.1] at all
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp all
  obtain ⟨r,mr,id⟩ := (h.each y my).owned e me (owner.trans (stored_id ..))
  have ne : x ≠ y := fun same => mine e me (by rw [same]; exact owner.trans (stored_id ..))
  have nodup := (List.nodup_append.mp merged.distinct).1
  rw [h.all.2,List.map_flatMap] at nodup
  have apart := (List.nodup_flatMap.mp nodup).2
  have here : q.block.id ∈ x.2.map (·.block.id) := by rw [one]; simp
  have there : q.block.id ∈ y.2.map (·.block.id) := List.mem_map.mpr ⟨r,mr,id.trans eq⟩
  rcases either apart mx my ne with bad | bad
  · exact bad here there
  · exact bad there here
end Transport

/-! ## The plan -/

section Plan
variable {d : Demand} {sizes : List Nat} {s : Sections} {m : Match} {b : Binding σ} {t : Target}
open Classical

/-- The zero-filled inputs of output sections that the file stores. -/
noncomputable def storedOf (s : Sections) (t : Target) (seat : Nat → Nat × Nat) : List Nat :=
  ((t.job.parts ++ t.tls).filter fun p => decide (∃ o, s.outputs[(seat p.block.id).1]? = some o ∧ o.sh_type.val ≠ 8)).map (·.block.id)

/-- The inputs whose output section has more permissions. -/
noncomputable def joinedOf (s : Sections) (t : Target) (seat : Nat → Nat × Nat) : List Nat :=
  ((t.job.parts ++ t.tls).filter fun p => decide (∃ o, s.outputs[(seat p.block.id).1]? = some o ∧
    partPermissions p ≠ access o.flags.val)).map (·.block.id)

theorem picked {ps : List Part} (unique : (ps.map (·.block.id)).Nodup) {f : Part → Prop} {p : Part} (mp : p ∈ ps) :
    p.block.id ∈ (ps.filter fun p => decide (f p)).map (·.block.id) ↔ f p := by
  constructor
  · intro h
    obtain ⟨q,mq,same⟩ := List.mem_map.mp h
    obtain ⟨mq,yes⟩ := List.mem_filter.mp mq
    obtain rfl := one_part unique mq mp same
    exact of_decide_eq_true yes
  · exact fun h => List.mem_map_of_mem (List.mem_filter.mpr ⟨mp,decide_eq_true h⟩)

theorem perm {p q : Part} (h : p.flags = q.flags) : partPermissions p = partPermissions q := by unfold partPermissions; rw [h]

variable {seat : Nat → Nat × Nat} {row : Nat → List Slot}

theorem unique_parts (scanned : Scanned t) : ((t.job.parts ++ t.tls).map (·.block.id)).Nodup :=
  (List.nodup_append.mp (all_unique scanned.covered)).1

/-- Every part has a seat, or it is merged. -/
theorem Binned.mixes (B : Binned d sizes s m b t seat row) (scanned : Scanned t)
    (tables : ∀ p ∈ t.job.parts, p.zeroFill = true → Copied s m t p) : Mixes t (storedOf s t seat) := by
  intro p mp here zero
  obtain ⟨o,at_,kind⟩ := (picked (unique_parts scanned) (List.mem_append_left _ mp)).mp here
  obtain ⟨o',at',suits⟩ := B.suits p (tables p mp zero)
  rw [at_] at at'
  cases at'
  exact suits.mixes zero kind

variable {g : Plan}

/-- What the plan of a target says about one of its inputs. -/
structure Seating (s : Sections) (m : Match) (t : Target) (g : Plan) (seat : Nat → Nat × Nat) (p q : Part) : Prop where
  copied : Copied s m t p
  shape : SameShape (Named.stored g.stored p) q
  id : q.block.id = p.block.id
  size : q.size = p.size
  place : g.place q.block.id = seat p.block.id

/-- **Stage 83 from packed sections.** -/
theorem arranged_of_binned (B : Binned d sizes s m b t seat row) (scanned : Scanned t)
    (mixes : Mixes t (storedOf s t seat)) (store : g.stored = storedOf s t seat)
    (same : ∀ id, ¬g.divided id → g.place id = seat id ∧ (id ∈ g.joined ↔ id ∈ joinedOf s t seat))
    (merged : Merged s m b t g) : Arranged d sizes s m b t g := by
  obtain ⟨c,l,k⟩ := cutting g t
  have unique := unique_parts scanned
  have stored_size (p : Part) : (Named.stored g.stored p).size = p.size := by unfold Named.stored; split <;> rfl
  have stored_align (p : Part) : (Named.stored g.stored p).alignment = p.alignment := by unfold Named.stored; split <;> rfl
  have stored_flags (p : Part) : (Named.stored g.stored p).flags = p.flags := by unfold Named.stored; split <;> rfl
  have there {x : Part × List Part} (mx : x ∈ c ++ l) : x.1 ∈ t.job.parts ++ t.tls := k.all.1 ▸ List.mem_map_of_mem mx
  have put {x : Part × List Part} (mx : x ∈ c ++ l) {q : Part} (mq : q ∈ x.2) (plain : ¬g.divided q.block.id) : Seating s m t g seat x.1 q := by
    obtain ⟨copied,shape⟩ := k.origin merged mx mq plain
    have id := shape.id.trans (stored_id ..)
    exact ⟨copied,shape,id,shape.size.trans (stored_size _),by rw [(same _ plain).1,id]⟩
  have code {q : Part} (mq : q ∈ (g.cut t).parts) : ∃ x ∈ c ++ l, x ∈ c ∧ q ∈ x.2 := by
    rw [k.cut] at mq
    obtain ⟨x,mx,mq⟩ := List.mem_flatMap.mp mq
    exact ⟨x,List.mem_append_left _ mx,mx,mq⟩
  have data {q : Part} (mq : q ∈ g.tls t) : ∃ x ∈ c ++ l, x ∈ l ∧ q ∈ x.2 := by
    rw [k.tls] at mq
    obtain ⟨x,mx,mq⟩ := List.mem_flatMap.mp mq
    exact ⟨x,List.mem_append_right _ mx,mx,mq⟩
  have any {q : Part} (mq : q ∈ g.parts t) : ∃ x ∈ c ++ l, q ∈ x.2 := by
    rw [k.all.2] at mq
    exact List.mem_flatMap.mp mq
  have own {x : Part × List Part} (mx : x ∈ c) : x.1 ∈ t.job.parts := k.code ▸ List.mem_map_of_mem mx
  have tls {x : Part × List Part} (mx : x ∈ l) : x.1 ∈ t.tls := k.data ▸ List.mem_map_of_mem mx
  have thread {x : Part × List Part} (mx : x ∈ l) {q : Part} (mq : q ∈ x.2) : isTls q.flags = true ∧ ¬g.divided q.block.id := by
    have flag := B.threads _ (tls mx)
    have lone : Lone x.1 := by
      rintro ⟨-,-,no⟩
      have low : (x.1.flags &&& 0x480) &&& 0x400 = x.1.flags &&& 0x400 := by rw [Nat.and_assoc]; congr 1
      rw [no] at low
      simp only [isTls,bne_iff_ne] at flag
      exact flag (by simpa using low.symm)
    obtain ⟨q',one,shape,plain⟩ := k.lone merged unique (List.mem_append_right _ mx) lone
    rw [one] at mq
    obtain rfl := List.mem_singleton.mp mq
    exact ⟨by rw [shape.flags,stored_flags]; exact flag,plain⟩
  -- Two inputs have different slots.
  have clear {x y : Part × List Part} {p q : Part} (hp : Seating s m t g seat x.1 p) (hq : Seating s m t g seat y.1 q)
      (ne : p.block.id ≠ q.block.id) : Clear (g.place p.block.id) p.size (g.place q.block.id) q.size := by
    rw [hp.place,hq.place,hp.size,hq.size]
    intro row_
    have one := B.seated _ hp.copied
    have two := B.seated _ hq.copied
    rw [← row_] at two
    refine either (B.packed _) one two fun eq => ne ?_
    rw [hp.id,hq.id]
    exact Holder.input.inj (congrArg Slot.holder eq)
  have ahead {p q p' q' : Part} (hp : Seating s m t g seat p p') (hq : Seating s m t g seat q q') : Before seat p q → Ahead g p' q' := by
    unfold Before Ahead
    rw [hp.place,hq.place,hp.size]
    exact id
  refine {
    spots := fun q mq plain => ?_
    fits := fun q mq plain => ?_
    apart := fun p mp q mq ne pp pq => ?_
    pools := fun p mp plain j r mr => ?_
    generated := fun q mq some_ => ?_
    notes := B.notes
    rooms := B.rooms
    threads := fun q mq => ?_
    lanes := ⟨fun q mq some_ o here => ?_,?_⟩
    arrays := fun numbers p mp fam q mq fam' first => ?_
    routines := fun n mn => ?_ }
  · obtain ⟨x,mx,mq⟩ := any mq
    have h := put mx mq plain
    rw [h.place,h.id]
    exact B.spots _ h.copied _
  · obtain ⟨x,mx,mq⟩ := any mq
    have h := put mx mq plain
    obtain ⟨o,here,suits⟩ := B.suits _ h.copied
    refine ⟨⟨o,by rw [h.place]; exact here,by rw [h.place,h.size]; exact suits.inside,?_,?_,fun live => ?_⟩,fun o' here' => ?_⟩
    rotate_right
    · rw [h.place,here] at here'
      cases here'
      exact ⟨suits.lodges.1,suits.lodges.2.trans (by rw [h.shape.flags,stored_flags])⟩
    · rw [h.place,h.shape.alignment,stored_align]; exact suits.aligned
    · rw [h.shape.alignment,stored_align]; exact suits.align
    rw [h.size] at live
    have mem : x.1.block.id ∈ g.stored ↔ o.sh_type.val ≠ 8 := by
      rw [store]
      refine (picked unique (there mx)).trans ⟨fun ⟨o',at',ne⟩ => ?_,fun ne => ⟨o,here,ne⟩⟩
      rw [here] at at'
      cases at'
      exact ne
    constructor
    · have inn : q.block.id ∈ g.joined ↔ partPermissions x.1 ≠ access o.flags.val := by
        rw [(same _ plain).2,h.id]
        refine (picked unique (there mx)).trans ⟨fun ⟨o',at',ne⟩ => ?_,fun ne => ⟨o,here,ne⟩⟩
        rw [here] at at'
        cases at'
        exact ne
      have flags : q.flags = x.1.flags := h.shape.flags.trans (stored_flags _)
      by_cases eq : partPermissions x.1 = access o.flags.val
      · have out : q.block.id ∉ g.joined := fun bad => inn.mp bad eq
        have : Named.joined (g.cut t).parts g.joined q = q := by
          unfold Named.joined
          rw [ite_eq_right (by simpa using out)]
        rw [this,perm flags]
        exact eq
      · rw [← (suits.shown live).resolve_left eq]
        apply perm
        refine joined_same (by simp) (inn.mpr eq) ⟨flags,?_,?_,?_⟩ (fun z mz => ?_) fun y my => ?_
        · rw [h.shape.called]; unfold Named.stored; split <;> rfl
        · rw [h.shape.noted]; unfold Named.stored; split <;> rfl
        · rw [h.shape.zero]
          unfold Named.stored
          by_cases kind : o.sh_type.val = 8
          · have out : x.1.block.id ∉ g.stored := fun bad => mem.mp bad kind
            exact .inl (by simp [out])
          · cases zero : x.1.zeroFill
            · exact .inl (by simp [zero])
            · exact .inr (suits.mixes zero kind)
        · obtain ⟨y,my,rfl⟩ := List.mem_map.mp (k.code ▸ mz)
          have each := k.each y (List.mem_append_left _ my)
          obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil _ each.some_
          exact ⟨r,by rw [k.cut]; exact List.mem_flatMap.mpr ⟨y,my,mr⟩,(each.alike r mr).trans (store ▸ stored_alike mixes mz)⟩
        · obtain ⟨z,mz,mc,my⟩ := code my
          exact ⟨z.1,own mc,((k.each z mz).alike y my).trans (store ▸ stored_alike mixes (own mc))⟩
    · rw [h.shape.zero]
      unfold Named.stored
      by_cases kind : o.sh_type.val = 8
      · have zero := suits.zero kind live
        have out : x.1.block.id ∉ g.stored := fun bad => mem.mp bad kind
        simp [zero,kind,out]
      · have inn := mem.mpr kind
        cases zero : x.1.zeroFill <;> simp [zero,kind,inn]
  · obtain ⟨x,mx,-,mp⟩ := code mp
    obtain ⟨y,my,-,mq⟩ := code mq
    exact clear (put mx mp pp) (put my mq pq) ne
  · obtain ⟨x,mx,-,mp⟩ := code mp
    have h := put mx mp plain
    rw [h.place,h.size]
    intro row_
    have two := B.pools j r mr
    rw [← show (seat x.1.block.id).1 = j from row_] at two
    exact either (B.packed _) (B.seated _ h.copied) two fun eq => by cases congrArg Slot.holder eq
  · by_cases plain : g.divided q.block.id
    · rcases List.mem_append.mp mq with mq | mq
      · obtain ⟨r,mr,-⟩ := merged.pooled q mq plain
        obtain ⟨one,two,three⟩ := B.merging _ (List.ne_nil_of_mem mr)
        exact ⟨one,two,fun bad => absurd bad three⟩
      · obtain ⟨x,_,ml,mq⟩ := data mq
        exact absurd plain (thread ml mq).2
    · obtain ⟨x,mx,mq⟩ := any mq
      have h := put mx mq plain
      rw [h.place,h.id]
      exact B.generated _ h.copied (by rwa [← h.size])
  · obtain ⟨x,_,ml,mq⟩ := data mq
    exact (thread ml mq).1
  · obtain ⟨x,mx,ml,mq⟩ := data mq
    have h := put mx mq (thread ml mq).2
    obtain ⟨o',here',suits⟩ := B.suits _ h.copied
    rw [h.place,here'] at here
    cases here
    exact suits.lane (tls ml) (by rwa [← h.size])
  · have nodup := (List.nodup_append.mp merged.distinct).1
    unfold Plan.parts at nodup
    rw [List.map_append] at nodup
    refine (List.pairwise_map.mp (List.nodup_append.mp nodup).2.1).imp_of_mem fun mp mq ne _ _ => ?_
    obtain ⟨x,mx,lx,mp⟩ := data mp
    obtain ⟨y,my,ly,mq⟩ := data mq
    exact clear (put mx mp (thread lx mp).2) (put my mq (thread ly mq).2) ne
  · obtain ⟨x,mx,cx,mp⟩ := code mp
    obtain ⟨y,my,cy,mq⟩ := code mq
    have called {x : Part × List Part} (mx : x ∈ c ++ l) (cx : x ∈ c) {q : Part} (mq : q ∈ x.2) : q.name = x.1.name :=
      (((k.each x mx).alike q mq).trans (store ▸ stored_alike mixes (own cx))).called
    have lone {x : Part × List Part} (mx : x ∈ c ++ l) (cx : x ∈ c) {q : Part} (mq : q ∈ x.2) (fam : (LinkArrays.family x.1.name).isSome) :
        Seating s m t g seat x.1 q := by
      obtain ⟨q',one,_,plain⟩ := k.lone merged unique mx (B.whole _ (own cx) (.inl fam))
      have mq' := mq
      rw [one] at mq'
      obtain rfl := List.mem_singleton.mp mq'
      exact put mx mq plain
    rw [called mx cx mp] at fam fam'
    rw [called my cy mq] at fam'
    have hp := lone mx cx mp fam
    have hq := lone my cy mq (by rw [fam']; exact fam)
    have first' : Order.first d.named x.1 y.1 := by
      unfold Order.first Order.before at first ⊢
      rwa [called mx cx mp,called my cy mq,hp.id,hq.id] at first
    refine (B.arrays (fun z mz => ?_) x.1 (own cx) fam y.1 (own cy) fam' first').imp (hp.size.trans ·) (Or.imp (hq.size.trans ·) (ahead hp hq))
    obtain ⟨z,mz',rfl⟩ := List.mem_map.mp (k.code ▸ mz)
    have all := List.mem_append_left l mz'
    obtain ⟨r,mr⟩ := List.exists_mem_of_ne_nil _ (k.each z all).some_
    rw [← called all mz' mr]
    exact numbers r (by rw [k.cut]; exact List.mem_flatMap.mpr ⟨z,mz',mr⟩)
  · obtain ⟨ps,perm_,order,next⟩ := B.routines n mn
    -- The fragments after stage 84 correspond to those before it.
    let R (p q : Part) : Prop := Seating s m t g seat p q
    have pairs : ∀ c' : List (Part × List Part), (∀ x ∈ c', x ∈ c) → List.Forall₂ R
        (((c'.map Prod.fst).filter fun p => startup p.name p.flags && p.name == n).filter (0 < ·.size))
        (((c'.flatMap Prod.snd).filter fun p => startup p.name p.flags && p.name == n).filter (0 < ·.size)) := by
      intro c'
      induction c' with
      | nil => exact fun _ => .nil
      | cons x c' ih =>
        intro sub
        have cx := sub x List.mem_cons_self
        have mx := List.mem_append_left l cx
        have rest := ih fun y my => sub y (List.mem_cons_of_mem _ my)
        have alike (q : Part) (mq : q ∈ x.2) : Alike q x.1 := ((k.each x mx).alike q mq).trans (store ▸ stored_alike mixes (own cx))
        rw [List.map_cons,List.flatMap_cons,List.filter_append,List.filter_append]
        by_cases yes : (startup x.1.name x.1.flags && x.1.name == n) = true
        · obtain ⟨q,one,shape,plain⟩ := k.lone merged unique mx (B.whole _ (own cx) (.inr (Bool.and_eq_true _ _ ▸ yes).1))
          have h := put mx (by rw [one]; exact List.mem_cons_self) plain
          have a := alike q (by rw [one]; exact List.mem_cons_self)
          have yes' : (startup q.name q.flags && q.name == n) = true := by rw [a.called,a.flags]; exact yes
          rw [one,List.filter_cons_of_pos (p := fun p : Part => startup p.name p.flags && p.name == n) yes,List.filter_cons_of_pos (p := fun p : Part => startup p.name p.flags && p.name == n) yes',List.filter_nil]
          by_cases live : 0 < x.1.size
          · rw [List.filter_cons_of_pos (by simpa using live),List.filter_cons_of_pos (by simpa [h.size] using live)]
            exact .cons h rest
          · rw [List.filter_cons_of_neg (by simpa using live),List.filter_cons_of_neg (by simpa [h.size] using live)]
            exact rest
        · rw [List.filter_cons_of_neg (p := fun p : Part => startup p.name p.flags && p.name == n) yes]
          have none_ : x.2.filter (fun p => startup p.name p.flags && p.name == n) = [] := by
            refine List.filter_eq_nil_iff.mpr fun q mq => ?_
            rw [(alike q mq).called,(alike q mq).flags]
            exact yes
          rw [none_]
          exact rest
    have both := pairs c fun _ h => h
    rw [k.code,← k.cut] at both
    obtain ⟨qs,match_,perm'⟩ := List.perm_comp_forall₂ perm_ both
    refine ⟨qs,perm',?_,?_⟩
    · clear next perm_ perm'
      induction match_ with
      | nil => exact .nil
      | @cons p q ps qs h rest ih =>
        cases order with
        | cons first order =>
          refine .cons (fun z mz => ?_) (ih order)
          obtain ⟨y,my,hy⟩ := matched rest z mz
          have := first y my
          unfold Order.before at this ⊢
          rwa [hy.id,h.id]
    · intro x mx
      have zipped : ∀ {ps qs ps' qs' : List Part}, List.Forall₂ R ps qs → List.Forall₂ R ps' qs' → ∀ x ∈ qs.zip qs', ∃ y ∈ ps.zip ps',
          R y.1 x.1 ∧ R y.2 x.2 := by
        intro ps qs ps' qs' one
        induction one generalizing ps' qs' with
        | nil => intro _ x mx; cases mx
        | cons h _ ih =>
          intro two x mx
          cases two with
          | nil => cases mx
          | cons h' two =>
            rcases List.mem_cons.mp mx with rfl | mx
            · exact ⟨_,List.mem_cons_self,h,h'⟩
            · obtain ⟨y,my,r⟩ := ih two x mx
              exact ⟨y,List.mem_cons_of_mem _ my,r⟩
      have tails : List.Forall₂ R ps.tail qs.tail := by
        cases match_ with
        | nil => exact .nil
        | cons _ rest => exact rest
      obtain ⟨y,my,one,two⟩ := zipped match_ tails x mx
      obtain ⟨before_,free⟩ := next y my
      refine ⟨ahead one two before_,fun r mr live ⟨left,right⟩ => ?_⟩
      unfold Ahead at left right
      rw [one.place,one.size] at left
      rw [two.place] at right
      -- The slot that holds the part between the two.
      obtain ⟨z,mz,low,high⟩ : ∃ z ∈ row (seat y.1.block.id).1, z.start ≤ (g.place r.block.id).2 ∧ (g.place r.block.id).2 + r.size ≤ z.start + z.size := by
        by_cases plain : g.divided r.block.id
        · obtain ⟨w,mw,low,high⟩ := merged.pooled r mr plain
          exact ⟨_,left.1 ▸ B.pools _ w mw,low,high⟩
        · obtain ⟨w,mw,-,mr⟩ := code mr
          have h := put mw mr plain
          have slot := B.seated _ h.copied
          rw [← h.place,← left.1] at slot
          exact ⟨_,slot,Nat.le_refl _,by rw [h.size]⟩
      have := free z mz (by omega)
      have := left.2
      have := right.2
      omega
end Plan

/-- Bald's binning gives every target such rows. -/
def Bins (s : Stages σ) : Prop :=
  ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t →
      ∃ seat row, Binned d sizes o m p.binding t seat row ∧ ∀ q ∈ t.job.parts, q.zeroFill = true → Copied o m t q

/-- The first part of `ArrangeClaim`. -/
theorem whole_of_bins {s : Stages σ} (bins : Bins s) : ∀ files args d xs raw m p n sizes o, Understood s files args d xs raw m p →
    Linked files args → s.scan p = some n → s.unwind p = some sizes → s.arrange p n sizes = some o →
    ∀ t, Knows p.settings d raw p.files m p.binding p.live t → Scanned t →
      ∃ (stored joined : List Nat) (place : Nat → Nat × Nat), Mixes t stored ∧ ∀ g : Plan, g.stored = stored →
        (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) → Merged o m p.binding t g →
          Arranged d sizes o m p.binding t g := by
  intro files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned
  obtain ⟨seat,row,binned,zeros⟩ := bins files args d xs raw m p n sizes o u linked scan unwind arrange t knows scanned
  have mixes := binned.mixes scanned zeros
  exact ⟨_,joinedOf o t seat,seat,mixes,fun g store same merged => arranged_of_binned binned scanned mixes store same merged⟩

#print axioms arranged_of_binned
#print axioms whole_of_bins
end BaldStage
