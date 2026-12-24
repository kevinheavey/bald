import LinkReferencePartSites
import BaldStages
import LinkReferenceEntityCuts

/-! Stage 84 from the tables of merged sections. MergeTables says what the merge
passes of Bald compute: each mergeable section has a table that cuts it into
entries, and equal places hold equal bytes. This is enough for a plan that
divides exactly those sections. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Tls.Audit (Template)
variable {σ : Type} [Foreign σ]

abbrev Row := bald_layout_merge_types.MergeFrag

/-- What a row of a table covers in its section. -/
def rowSpan (f : Row) : Entities.Span := ⟨f.in_off.val,f.in_off.val + f.len.val⟩

/-- The bytes of a section in one span. -/
def content (p : Part) (s : Entities.Span) : List Int := ((p.block.sites.drop s.start).take s.length).map Site.addend

/-- Bald reads the place of this part from a table. -/
def HasTable (s : Sections) (m : Match) (id : Nat) (fr : Fragments) : Prop :=
  ∃ file sec p n, file < m.slots.length ∧ id = m.section file sec ∧ s.placements file sec = some p ∧
    p.checked_merge_map = .ok (some n) ∧ s.merges[n.val]? = some fr

/-- The table of a part cuts it into its strings or constants. -/
structure MergeTable (s : Sections) (m : Match) (p : Part) (fr : Fragments) : Prop where
  here : HasTable s m p.block.id fr
  some_ : fr.entries ≠ []
  tiles : Entities.Tiles 0 (fr.entries.map rowSpan) p.size
  units : ∀ f ∈ fr.entries, Entities.UnitSpan p (rowSpan f)

/-- The output section has the permissions of this part, or of all that share it:
strings next to writable data become writable. -/
def Shown (ps : List Part) (p : Part) (flags : Nat) : Prop :=
  partPermissions p = access flags ∨ partPermissions (Named.joined ps [p.block.id] p) = access flags

/-- One entry has room in its output section, in a range for merged entries. -/
structure MergeRoom (s : Sections) (ps : List Part) (p : Part) (fr : Fragments) (f : Row) : Prop where
  inside : ∃ o, s.outputs[fr.output.val]? = some o ∧ f.out_off.val + f.len.val ≤ o.size.val ∧
    max 1 p.alignment ∣ max 1 o.align.val ∧ Shown ps p o.flags.val ∧ o.sh_type.val ≠ 8
  aligned : f.out_off.val % max 1 p.alignment = 0
  pooled : ∃ r ∈ s.pools fr.output.val, r.1 ≤ f.out_off.val ∧ f.out_off.val + f.len.val ≤ r.1 + r.2

/-- The tables of all merged sections. -/
structure MergeTables (s : Sections) (m : Match) (t : Target) : Prop where
  /-- Bald does not merge thread-local sections. -/
  known : ∀ p ∈ t.job.parts ++ t.tls, ∀ file sec pl n, file < m.slots.length → p.block.id = m.section file sec →
    s.placements file sec = some pl → pl.checked_merge_map = .ok (some n) → p ∈ t.job.parts ∧ ∃ fr, MergeTable s m p fr
  rooms : ∀ p ∈ t.job.parts, ∀ fr, MergeTable s m p fr → ∀ f ∈ fr.entries, MergeRoom s t.job.parts p fr f
  /-- Two entries at one place have the same bytes, and others do not overlap. -/
  apart : ∀ p ∈ t.job.parts, ∀ q ∈ t.job.parts, ∀ fr fr', MergeTable s m p fr → MergeTable s m q fr' →
    fr.output.val = fr'.output.val → ∀ f ∈ fr.entries, ∀ f' ∈ fr'.entries,
      f.out_off.val + f.len.val ≤ f'.out_off.val ∨ f'.out_off.val + f'.len.val ≤ f.out_off.val ∨
        (f.out_off.val = f'.out_off.val ∧ content p (rowSpan f) = content q (rowSpan f'))
  /-- No address points past the end of a merged section. -/
  inside : ∀ q ∈ t.job.parts ++ t.tls, ∀ a ∈ q.block.sites, ∀ d, a.key.bind (oracle t.job.source.input) = some d →
    a.kind.isSize = false → ∀ p ∈ t.job.parts, p.block.id = d.sectionId → (∃ fr, MergeTable s m p fr) →
      ∃ n ≤ p.size, Entities.offset a d = some n

/-- What the reference guarantees about the parts that it selects. -/
structure Sited (t : Target) : Prop where
  runtime : ∀ x, t.runtime = some x → x.job = t.job
  blocks : t.job.source.blocks = t.job.parts.map Part.block
  gc : t.job.source.gc = false
  chosen : ∀ p ∈ t.job.parts ++ t.tls, belongs t.job.source p.block = true
  owners : ∀ p ∈ t.job.parts ++ t.tls, ∀ a ∈ p.block.sites, a.owner = p.block.id
  weakly : ∀ p ∈ t.job.parts ++ t.tls, ∀ a ∈ p.block.sites, Weakly a
  bytes : ∀ p ∈ t.job.parts, Sharing.eligible p = true → p.block.sites.map Site.offset = List.range p.size

theorem kept_all {s : Source} {r : Resolve} (gc : s.gc = false) (all : ∀ b ∈ s.blocks, belongs s b = true) :
    kept s r = s.blocks := by
  unfold kept selected
  rw [List.filter_eq_self.mpr all]
  exact List.filter_eq_self.mpr fun b _ => by simp [reachable,gc]

theorem all_sites {t : Target} (sited : Sited t) (r : Resolve) :
    sites t.all.source r = (t.job.parts ++ t.tls).flatMap (·.block.sites) := by
  have go (s : Source) (blocks : s.blocks = (t.job.parts ++ t.tls).map Part.block) (gc : s.gc = false)
      (input : s.input = t.job.source.input) (ex : s.excluded = t.job.source.excluded) :
      sites s r = (t.job.parts ++ t.tls).flatMap (·.block.sites) := by
    unfold sites
    rw [kept_all gc]
    · rw [blocks,List.flatMap_map]
    · intro b mb
      rw [blocks] at mb
      obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mb
      have := sited.chosen p mp
      unfold belongs at this ⊢
      rwa [input,ex]
  unfold Target.all
  split
  · rename_i none_
    exact go _ (by simp [Target.tls,none_,sited.blocks]) sited.gc rfl rfl
  · rename_i x some_
    exact go _ (by simp [Target.tls,some_]) rfl rfl rfl

/-- The facts about names that covers checks for one field. -/
def Meant (i : Input) (ids : List Nat) (a : Site) : Prop :=
  match a.key with
  | none => a.weakUndef = false
  | some k => a.kind ≠ .literal ∧ match oracle i k with
    | some d => d.sectionId ∈ ids
    | none => a.weakUndef = true ∧ weakOnly i k = true

theorem covers_iff {s : Source} {l : Layout} {i : Input} (input : s.input = i) :
    covers s l (oracle i) = true ↔ (l.map Base.id).Nodup ∧
      ∀ a ∈ sites s (oracle i), a.owner ∈ l.map Base.id ∧ Meant i (l.map Base.id) a := by
  subst input
  unfold covers
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem]
  refine and_congr Iff.rfl (forall₂_congr fun a _ => and_congr Iff.rfl ?_)
  unfold Meant
  cases a.key with
  | none => simp
  | some k =>
    simp only [Bool.and_eq_true,bne_iff_ne]
    cases oracle s.input k <;> simp

/-! ## Storing zero-filled parts -/

theorem store_parts (j : LinkObjects.Job) (ids : List Nat) : (Named.store j ids).parts = j.parts.map (Named.stored ids) := by
  unfold Named.store
  split
  · rename_i empty
    obtain rfl := List.isEmpty_iff.mp empty
    exact ((List.map_congr_left fun p _ => by simp [Named.stored]).trans (List.map_id _)).symm
  · rfl

theorem stored_id (ids : List Nat) (p : Part) : (Named.stored ids p).block.id = p.block.id := by
  unfold Named.stored; split <;> rfl

theorem stored_object (ids : List Nat) (p : Part) : (Named.stored ids p).block.object = p.block.object := by
  unfold Named.stored; split <;> rfl

theorem stored_plain (ids : List Nat) {p : Part} (data : p.zeroFill = false) : Named.stored ids p = p := by
  simp [Named.stored,data]

theorem stored_sites (ids : List Nat) (p : Part) : (Named.stored ids p).block.sites = p.block.sites ∨
    ∀ a ∈ (Named.stored ids p).block.sites, a.owner = p.block.id ∧ a.key = none ∧ a.weakUndef = false := by
  unfold Named.stored
  split
  · refine .inr fun a ma => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ma
    exact ⟨rfl,rfl,rfl⟩
  · exact .inl rfl

theorem find_part {ps : List Part} (ids : (ps.map (·.block.id)).Nodup) {p : Part} (m : p ∈ ps) :
    (ps.map Part.block).find? (·.id == p.block.id) = some p.block := by
  induction ps with
  | nil => cases m
  | cons q ps ih =>
    obtain ⟨no,ids⟩ := List.nodup_cons.mp ids
    rcases List.mem_cons.mp m with rfl | m
    · simp
    · have ne : q.block.id ≠ p.block.id := fun eq => no (List.mem_map.mpr ⟨p,m,eq.symm⟩)
      rw [List.map_cons,List.find?_cons,show (q.block.id == p.block.id) = false by simpa using ne]
      exact ih ids m

theorem map_ids (ids : List Nat) (ps : List Part) :
    (ps.map (Named.stored ids)).map (·.block.id) = ps.map (·.block.id) := by
  rw [List.map_map]
  exact List.map_congr_left fun p _ => stored_id ids p

theorem store_source {t : Target} (sited : Sited t) (nodup : (t.job.parts.map (·.block.id)).Nodup) (ids : List Nat) :
    let j := Named.store t.job ids
    j.source.blocks = j.parts.map Part.block ∧ j.source.gc = false ∧ j.source.input = t.job.source.input ∧
      j.source.excluded = t.job.source.excluded := by
  dsimp only
  rw [store_parts]
  unfold Named.store
  split
  · rename_i empty
    obtain rfl := List.isEmpty_iff.mp empty
    refine ⟨?_,sited.gc,rfl,rfl⟩
    rw [sited.blocks]
    exact congrArg _ ((List.map_congr_left fun p _ => by simp [Named.stored]).trans (List.map_id _)).symm
  · refine ⟨?_,sited.gc,rfl,rfl⟩
    dsimp only
    rw [sited.blocks,List.map_map,List.map_map]
    apply List.map_congr_left
    intro p mp
    have found := find_part (ps := t.job.parts.map (Named.stored ids)) (by rwa [map_ids]) (List.mem_map_of_mem mp)
    rw [stored_id,List.map_map] at found
    simp only [Function.comp_apply]
    rw [found]
    rfl

section Build
variable {s : Sections} {m : Match} {t : Target} {ids : List Nat}

theorem store_whole (sited : Sited t) (nodup : (t.job.parts.map (·.block.id) ++ t.job.absoluteIds).Nodup) :
    Entities.Whole (Named.store t.job ids) := by
  obtain ⟨blocks,gc,input,excluded⟩ := store_source sited (List.nodup_append.mp nodup).1 ids
  refine ⟨?_,?_,?_⟩
  · rw [kept_all gc,blocks]
    intro b mb
    rw [blocks,store_parts] at mb
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mb
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    have := sited.chosen p (List.mem_append_left _ mp)
    unfold belongs at this ⊢
    rwa [input,excluded,stored_id,stored_object]
  · have absolute : (Named.store t.job ids).absoluteIds = t.job.absoluteIds := by
      unfold Named.store; split <;> rfl
    rw [store_parts,map_ids,absolute]
    exact nodup
  · rw [store_parts]
    intro q mq a ma
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    rw [stored_id]
    rcases stored_sites ids p with eq | zero
    · exact sited.owners p (List.mem_append_left _ mp) a (eq ▸ ma)
    · exact (zero a ma).1

/-- The spans of the table of a part. -/
noncomputable def cutOf (s : Sections) (m : Match) (p : Part) : List Entities.Span :=
  open Classical in if h : ∃ fr, MergeTable s m p fr then h.choose.entries.map rowSpan else []

theorem cut_some {p : Part} (some_ : cutOf s m p ≠ []) : ∃ fr, MergeTable s m p fr ∧ cutOf s m p = fr.entries.map rowSpan := by
  unfold cutOf at some_ ⊢
  split
  · rename_i h
    exact ⟨h.choose,h.choose_spec,rfl⟩
  · rename_i h
    simp [h] at some_

theorem table_eligible {p : Part} {fr : Fragments} (h : MergeTable s m p fr) (pos : 0 < p.size) : Sharing.eligible p = true := by
  have tiles := h.tiles
  cases e : fr.entries with
  | nil =>
    rw [e] at tiles
    exact absurd tiles (Nat.ne_of_lt pos)
  | cons f fs => exact (h.units f (by simp [e])).1

theorem table_real (tables : MergeTables s m t) {p : Part} (mp : p ∈ t.job.parts ++ t.tls) {fr : Fragments}
    (h : MergeTable s m (Named.stored ids p) fr) : p ∈ t.job.parts ∧ ∃ fr, MergeTable s m p fr := by
  obtain ⟨file,sec,pl,n,lt,id,place,map_,_⟩ := h.here
  exact tables.known p mp file sec pl n lt (stored_id ids p ▸ id) place map_

/-- A part with entries is stored in the file anyway. -/
theorem table_same (tables : MergeTables s m t) {p : Part} (mp : p ∈ t.job.parts ++ t.tls) (some_ : cutOf s m (Named.stored ids p) ≠ []) :
    Named.stored ids p = p ∧ p ∈ t.job.parts ∧ Sharing.eligible p = true := by
  obtain ⟨fr,h,eq⟩ := cut_some some_
  obtain ⟨real,fr',h'⟩ := table_real tables mp h
  have size : (Named.stored ids p).size = p.size := by unfold Named.stored; split <;> rfl
  have pos : 0 < p.size := by
    have tiles := h.tiles
    cases e : fr.entries with
    | nil => rw [eq,e] at some_; exact absurd rfl some_
    | cons f fs =>
      rw [e,size] at tiles
      have := tiles.mem _ (List.mem_cons_self ..)
      omega
  have able := table_eligible h' pos
  have data : p.zeroFill = false := by
    simp only [Sharing.eligible,Bool.and_eq_true,Bool.not_eq_true'] at able
    exact able.1.1.1.1.1.1.1.2
  exact ⟨stored_plain ids data,real,able⟩

theorem store_sites (sited : Sited t) (nodup : (t.job.parts.map (·.block.id) ++ t.job.absoluteIds).Nodup) (r : Resolve) :
    sites (Named.store t.job ids).source r = (t.job.parts.map (Named.stored ids)).flatMap (·.block.sites) := by
  obtain ⟨blocks,gc,_⟩ := store_source sited (List.nodup_append.mp nodup).1 ids
  have whole := store_whole (ids := ids) sited nodup
  unfold sites
  have : kept (Named.store t.job ids).source r = kept (Named.store t.job ids).source
      (oracle (Named.store t.job ids).source.input) := by
    unfold kept
    exact List.filter_congr fun b _ => by simp [reachable,gc]
  rw [this,← whole.blocks,store_parts,List.flatMap_map]

theorem cuts_ok (sited : Sited t) (nodup : (t.job.parts.map (·.block.id) ++ t.job.absoluteIds).Nodup)
    (tables : MergeTables s m t) : Entities.Cuts (Named.store t.job ids) (cutOf s m) := by
  have each {q : Part} (mq : q ∈ (Named.store t.job ids).parts) (some_ : cutOf s m q ≠ []) :
      q ∈ t.job.parts ∧ Sharing.eligible q = true := by
    rw [store_parts] at mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    obtain ⟨same,real,able⟩ := table_same tables (List.mem_append_left _ mp) some_
    exact ⟨same.symm ▸ real,same.symm ▸ able⟩
  constructor
  · intro q _ some_
    obtain ⟨fr,h,eq⟩ := cut_some some_
    exact eq ▸ h.tiles
  · intro q _ sp msp
    obtain ⟨fr,h,eq⟩ := cut_some (List.ne_nil_of_mem msp)
    rw [eq] at msp
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp msp
    exact h.units f mf
  · exact fun q mq some_ => sited.bytes q (each mq some_).1 (each mq some_).2
  · intro a ma d use size p mp same some_
    have input := (store_source sited (List.nodup_append.mp nodup).1 ids).2.2.1
    rw [input] at use ma
    rw [store_sites sited nodup] at ma
    obtain ⟨q,mq,ma⟩ := List.mem_flatMap.mp ma
    obtain ⟨q,here,rfl⟩ := List.mem_map.mp mq
    obtain ⟨fr,h,_⟩ := cut_some some_
    rcases stored_sites ids q with eq | zero
    · exact tables.inside q (List.mem_append_left _ here) a (eq ▸ ma) d use size p (each mp some_).1 same ⟨fr,h⟩
    · rw [(zero a ma).2.1] at use
      cases use

/-- Entries for a layout that stores these zero-filled parts. -/
noncomputable def entriesOf (s : Sections) (m : Match) (t : Target) (ids : List Nat) (n : Nat) : List Entities.Entry :=
  Entities.number n (Entities.cuts (Named.store t.job ids) (cutOf s m))

/-- Everything that the proof of stage 84 starts from. -/
structure Start (s : Sections) (m : Match) (t : Target) (ids : List Nat) (n : Nat) : Prop where
  sited : Sited t
  tables : MergeTables s m t
  scanned : covers t.all.source (blank t.job (t.job.parts ++ t.tls)) (oracle t.job.source.input) = true
  fresh : Entities.Fresh (Named.store t.job ids) n
  small : ∀ p ∈ t.job.parts ++ t.tls, p.block.id < n
  keys : ∀ p ∈ t.job.parts ++ t.tls, ∀ a ∈ p.block.sites, ∀ k, a.key = some k → k < n

variable {n : Nat}

theorem below (xs : List Nat) : ∃ n, ∀ x ∈ xs, x < n := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (x+1),fun y m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · omega
    · have := h y m
      omega

theorem blank_id (j : LinkObjects.Job) (ps : List Part) :
    (blank j ps).map Base.id = ps.map (·.block.id) ++ j.absoluteIds := by
  simp only [blank,List.map_append,List.map_map,Job.absoluteBases]
  congr 1
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

theorem all_unique (scanned : covers t.all.source (blank t.job (t.job.parts ++ t.tls)) (oracle t.job.source.input) = true) :
    ((t.job.parts ++ t.tls).map (·.block.id) ++ t.job.absoluteIds).Nodup := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at scanned
  exact blank_id .. ▸ scanned.1

theorem job_unique (h : ((t.job.parts ++ t.tls).map (·.block.id) ++ t.job.absoluteIds).Nodup) :
    (t.job.parts.map (·.block.id) ++ t.job.absoluteIds).Nodup := by
  rw [List.map_append,List.append_assoc] at h
  exact h.sublist (List.Sublist.append_left (List.sublist_append_right _ _) _)

theorem start_exists (k : Nat) (sited : Sited t) (tables : MergeTables s m t)
    (scanned : covers t.all.source (blank t.job (t.job.parts ++ t.tls)) (oracle t.job.source.input) = true) :
    ∃ n, k < n ∧ Start s m t ids n := by
  have nodup := job_unique (all_unique scanned)
  obtain ⟨n,big⟩ := below (k :: ((t.job.parts ++ t.tls).map (·.block.id) ++ (Named.store t.job ids).absoluteIds ++
    discarded (Named.store t.job ids).source.input ++
    ((select (Named.store t.job ids).source.input).flatMap Object.defs).map Defn.key ++
    ((t.job.parts ++ t.tls).flatMap (·.block.sites)).filterMap Site.key))
  obtain ⟨past,big⟩ := List.forall_mem_cons.mp big
  simp only [List.mem_append,or_imp,forall_and] at big
  obtain ⟨⟨⟨⟨low,absolute⟩,gone⟩,defs⟩,keys⟩ := big
  have small : ∀ p ∈ t.job.parts ++ t.tls, p.block.id < n := by
    intro p mp
    have here := List.mem_map_of_mem (f := fun p : Part => p.block.id) mp
    exact low _ here
  have key_ : ∀ p ∈ t.job.parts ++ t.tls, ∀ a ∈ p.block.sites, ∀ k, a.key = some k → k < n :=
    fun p mp a ma k eq => keys k (List.mem_filterMap.mpr ⟨a,List.mem_flatMap.mpr ⟨p,mp,ma⟩,eq⟩)
  refine ⟨n,past,sited,tables,scanned,⟨?_,absolute,gone,fun d md => defs _ (List.mem_map_of_mem md),?_⟩,small,key_⟩
  · rw [store_parts]
    intro q mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    exact stored_id ids p ▸ small p (List.mem_append_left _ mp)
  · rw [store_sites sited nodup]
    intro a ma k eq
    obtain ⟨q,mq,ma⟩ := List.mem_flatMap.mp ma
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
    rcases stored_sites ids p with same | zero
    · exact key_ p (List.mem_append_left _ mp) a (same ▸ ma) k eq
    · rw [(zero a ma).2.1] at eq
      cases eq

namespace Start
variable (h : Start s m t ids n)
include h

theorem unique : ((t.job.parts ++ t.tls).map (·.block.id) ++ t.job.absoluteIds).Nodup := all_unique h.scanned
theorem whole : Entities.Whole (Named.store t.job ids) := store_whole h.sited (job_unique h.unique)
theorem cuts : Entities.Cuts (Named.store t.job ids) (cutOf s m) := cuts_ok h.sited (job_unique h.unique) h.tables
theorem input : (Named.store t.job ids).source.input = t.job.source.input :=
  (store_source h.sited (List.nodup_append.mp (job_unique h.unique)).1 ids).2.2.1
theorem divides : Entities.Divides (Named.store t.job ids) (entriesOf s m t ids n) :=
  Entities.divides_cuts h.whole h.cuts h.fresh

/-- An entry with its section and its row in the table. -/
theorem entry {e : Entities.Entry} (me : e ∈ entriesOf s m t ids n) : ∃ p ∈ t.job.parts, Named.stored ids p = p ∧
    Sharing.eligible p = true ∧ e.owner = p.block.id ∧ n ≤ e.serial ∧ e.span ∈ cutOf s m p ∧
    ∃ fr f, MergeTable s m p fr ∧ f ∈ fr.entries ∧ rowSpan f = e.span := by
  obtain ⟨q,mq,own,span,ge⟩ := Entities.entry_of me
  rw [store_parts] at mq
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
  obtain ⟨same,real,able⟩ := table_same h.tables (List.mem_append_left _ mp) (List.ne_nil_of_mem span)
  obtain ⟨fr,table,eq⟩ := cut_some (List.ne_nil_of_mem span)
  rw [same] at own span table eq
  have span_ := span
  rw [eq] at span
  obtain ⟨f,mf,row⟩ := List.mem_map.mp span
  exact ⟨p,mp,same,able,own,ge,span_,fr,f,table,mf,row⟩

theorem same_part {p q : Part} (mp : p ∈ t.job.parts ++ t.tls) (mq : q ∈ t.job.parts ++ t.tls)
    (same : p.block.id = q.block.id) : p = q := by
  have pairs := List.pairwise_map.mp (List.nodup_append.mp h.unique).1
  rcases Entities.pair_cases pairs mp mq with eq | ne | ne
  · exact eq
  · exact absurd same ne
  · exact absurd same.symm ne

omit h in
theorem mem_store {p : Part} (mp : p ∈ t.job.parts) (same : Named.stored ids p = p) : p ∈ (Named.store t.job ids).parts := by
  rw [store_parts]
  exact List.mem_map.mpr ⟨p,mp,same⟩

/-- What becomes of each part: it stays whole, or it is one of the entries. -/
theorem cases {p q : Part} (mp : p ∈ t.job.parts ++ t.tls)
    (mq : q ∈ Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n) (Named.stored ids p)) :
    ((¬∃ e ∈ entriesOf s m t ids n, e.id = q.block.id) ∧ q = {Named.stored ids p with block := {(Named.stored ids p).block with
        sites := (Named.stored ids p).block.sites.map (Entities.move (oracle t.job.source.input) (entriesOf s m t ids n))}}) ∨
      ∃ e ∈ entriesOf s m t ids n, p ∈ t.job.parts ∧ Named.stored ids p = p ∧ e.owner = p.block.id ∧ q = e.part p
        (p.block.sites.map (Entities.move (oracle t.job.source.input) (entriesOf s m t ids n))) := by
  unfold Entities.parts at mq
  dsimp only at mq
  split at mq
  · rename_i none_
    obtain rfl := List.mem_singleton.mp mq
    refine .inl ⟨?_,rfl⟩
    rintro ⟨e,me,eq⟩
    obtain ⟨p',mp',_,_,own,ge,_⟩ := h.entry me
    have low := h.small p mp
    dsimp only at eq
    rw [stored_id] at eq
    unfold Entities.Entry.id at eq
    split at eq
    · rw [List.isEmpty_iff,List.filter_eq_nil_iff] at none_
      exact none_ e me (by simp [stored_id,eq])
    · omega
  · obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mq
    obtain ⟨me,own⟩ := List.mem_filter.mp inside
    simp only [beq_iff_eq,stored_id] at own
    obtain ⟨p',mp',same,_,own',_⟩ := h.entry me
    obtain rfl := h.same_part (List.mem_append_left _ mp') mp (own'.symm.trans own)
    exact .inr ⟨e,me,mp',same,own,by rw [same]⟩

/-- The first entry of a section keeps its ID. -/
theorem first_entry {p : Part} (mp : p ∈ t.job.parts) (same : Named.stored ids p = p) (some_ : cutOf s m p ≠ []) :
    ∃ e ∈ entriesOf s m t ids n, e.owner = p.block.id ∧ e.id = p.block.id := by
  obtain ⟨fr,table,eq⟩ := cut_some some_
  have tiles := table.tiles
  have order := Entities.number_owner (cut := cutOf s m) h.whole (mem_store mp same) n
  rw [eq] at order
  cases entries_ : fr.entries with
  | nil => exact absurd entries_ table.some_
  | cons f fs =>
    rw [entries_] at order tiles
    have first : rowSpan f ∈ (((Entities.number n (Entities.cuts (Named.store t.job ids) (cutOf s m))).filter
        (·.owner == p.block.id)).map Entities.Entry.span) := by rw [order]; simp
    obtain ⟨x,mx,here⟩ := List.mem_map.mp first
    obtain ⟨mx,ox⟩ := List.mem_filter.mp mx
    have zero : x.span.start = 0 := by rw [here]; exact tiles.1
    refine ⟨x,mx,beq_iff_eq.mp ox,?_⟩
    simp only [Entities.Entry.id,zero,beq_self_eq_true,ite_true]
    exact beq_iff_eq.mp ox

/-- Every part leaves one with its own ID behind. -/
theorem keeps {p : Part} (mp : p ∈ t.job.parts ++ t.tls) :
    ∃ q ∈ Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n) (Named.stored ids p), q.block.id = p.block.id := by
  unfold Entities.parts
  dsimp only
  split
  · exact ⟨_,List.mem_singleton.mpr rfl,stored_id ids p⟩
  · rename_i some_
    simp only [List.isEmpty_iff] at some_
    obtain ⟨e,inside⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨me,own⟩ := List.mem_filter.mp inside
    simp only [beq_iff_eq,stored_id] at own
    obtain ⟨p',mp',same,_,own',_,span,_⟩ := h.entry me
    obtain rfl := h.same_part (List.mem_append_left _ mp') mp (own'.symm.trans own)
    obtain ⟨x,mx,ox,id⟩ := h.first_entry mp' same (List.ne_nil_of_mem span)
    exact ⟨_,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨mx,by simp [ox,stored_id]⟩,rfl⟩,id⟩

theorem old_name {k : Nat} (lt : k < n) :
    oracle (Entities.lower (Named.store t.job ids) (entriesOf s m t ids n)).source.input k = oracle t.job.source.input k := by
  unfold entriesOf
  rw [(Entities.added h.whole h.fresh).old (Entities.key_other lt),h.input]

/-- Sections that Bald merges have no entry past their end. -/
theorem destination {p : Part} (mp : p ∈ t.job.parts ++ t.tls) {a : Site} (here : a ∈ p.block.sites) {d : Defn} (use : a.key.bind (oracle t.job.source.input) = some d) (size : a.kind.isSize = false)
    (cut : Entities.divided (entriesOf s m t ids n) d.sectionId = true) :
    (Entities.destination (entriesOf s m t ids n) a d).isSome := by
  obtain ⟨e,me,own⟩ := List.any_eq_true.mp cut
  obtain ⟨q,mq,same,_,own',_,span,fr,f,table,_⟩ := h.entry me
  have id : q.block.id = d.sectionId := own'.symm.trans (beq_iff_eq.mp own)
  obtain ⟨k,le,off⟩ := h.tables.inside p mp a here d use size q mq id ⟨fr,table⟩
  have mq' := mem_store mq same
  have some_ := List.ne_nil_of_mem span
  have tiles := h.cuts.tiles q mq' some_
  unfold Entities.destination
  rw [off]
  simp only [size,Bool.not_false,guard,ite_true,pure_bind,Option.bind_eq_bind,Option.bind_some,Option.isSome_or,
    Bool.or_eq_true]
  by_cases lt : k < q.size
  · obtain ⟨x,found,_⟩ := Entities.located (n := n) h.whole h.cuts mq' some_ lt
    exact .inl (id ▸ found ▸ rfl)
  · obtain rfl : k = q.size := by omega
    have pos : 0 < q.size := by have := tiles.mem _ span; omega
    obtain ⟨sp,ms,stop⟩ := tiles.last pos
    rw [← Entities.number_owner (cut := cutOf s m) h.whole mq' n] at ms
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ms
    obtain ⟨mx,ox⟩ := List.mem_filter.mp mx
    exact .inr (List.find?_isSome.mpr ⟨x,mx,by simp [stop,← id]; simpa using ox⟩)

end Start

/-! ## Fields after the division -/

/-- A change of fields that leaves their names and places alone, such as the
one for thread-local offsets. -/
structure Relowers (f : Block → Block) : Prop where
  id : ∀ b, (f b).id = b.id
  object : ∀ b, (f b).object = b.object
  sites : ∀ b, ∃ g : Site → Site, (f b).sites = b.sites.map g ∧
    ∀ a, (g a).owner = a.owner ∧ (g a).offset = a.offset ∧ (g a).key = a.key ∧ (g a).kind = a.kind ∧
      (g a).weakUndef = a.weakUndef ∧ (a.key = none → g a = a)

theorem relowers_id : Relowers id := ⟨fun _ => rfl,fun _ => rfl,fun _ => ⟨id,by simp,fun _ => by simp⟩⟩

theorem relowers_tls (r : Resolve) (tp : Nat) : Relowers (LinkReference.Tls.lowerBlock r tp) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun b => ⟨LinkReference.Tls.lower r tp,rfl,fun a => ?_⟩⟩
  unfold LinkReference.Tls.lower
  split
  · rename_i use
    refine ⟨rfl,rfl,rfl,rfl,rfl,fun none_ => ?_⟩
    simp [none_] at use
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem source_sites {src : Source} {ps : List Part} {f : Block → Block} (low : Relowers f)
    (blocks : src.blocks = ps.map (f ∘ Part.block)) (gc : src.gc = false)
    (all : ∀ p ∈ ps, belongs src p.block = true) (r : Resolve) :
    sites src r = ps.flatMap fun p => (f p.block).sites := by
  unfold sites
  rw [kept_all gc]
  · rw [blocks,List.flatMap_map]
    rfl
  · intro b mb
    rw [blocks] at mb
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mb
    have := all p mp
    unfold belongs at this ⊢
    simpa only [Function.comp_apply,low.id,low.object] using this

theorem source_covers {src : Source} {i : Input} {l : Layout} {ps : List Part} {f : Block → Block} (low : Relowers f)
    (blocks : src.blocks = ps.map (f ∘ Part.block)) (gc : src.gc = false) (input : src.input = i)
    (all : ∀ p ∈ ps, belongs src p.block = true) (nodup : (l.map Base.id).Nodup)
    (each : ∀ p ∈ ps, ∀ a ∈ p.block.sites, a.owner ∈ l.map Base.id ∧ Meant i (l.map Base.id) a) :
    covers src l (oracle i) = true := by
  rw [covers_iff input,source_sites low blocks gc all]
  refine ⟨nodup,fun a ma => ?_⟩
  obtain ⟨p,mp,ma⟩ := List.mem_flatMap.mp ma
  obtain ⟨g,eq,same⟩ := low.sites p.block
  rw [eq] at ma
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
  obtain ⟨owner,_,key,kind,weak,_⟩ := same x
  obtain ⟨here,meant⟩ := each p mp x mx
  refine ⟨owner ▸ here,?_⟩
  unfold Meant at meant ⊢
  rw [key,kind,weak]
  exact meant

/-! ## The divided job, also when there is no entry -/

/-- What the proofs below need from the divided job. -/
structure Divided (t : Target) (ids : List Nat) (es : List Entities.Entry) (n : Nat) (k : LinkObjects.Job) : Prop where
  parts : k.parts = (t.job.parts.map (Named.stored ids)).flatMap (Entities.parts (oracle t.job.source.input) es)
  blocks : k.source.blocks = k.parts.map Part.block
  gc : k.source.gc = false
  old : ∀ x < n, oracle k.source.input x = oracle t.job.source.input x
  new : ∀ e ∈ es, oracle k.source.input e.key = some e.defn
  weak : ∀ x, weakOnly k.source.input x = weakOnly t.job.source.input x
  belongs : ∀ p ∈ t.job.parts ++ t.tls, ∀ q ∈ Entities.parts (oracle t.job.source.input) es (Named.stored ids p),
    LinkPlan.belongs k.source q.block = true
  absolute : k.absoluteIds = t.job.absoluteIds

theorem parts_none (r : Resolve) (ps : List Part) : ps.flatMap (Entities.parts r []) = ps := by
  have move (a : Site) : Entities.move r [] a = a := by
    have none_ (d : Defn) : Entities.destination [] a d = none := by
      unfold Entities.destination
      cases a.kind.isSize <;> cases Entities.offset a d <;> simp [guard,Entities.find]
    unfold Entities.move
    simp only [Entities.find,List.find?_nil]
    cases a.key.bind r with
    | none => rfl
    | some d => simp [none_]
  have same (xs : List Site) : xs.map (Entities.move r []) = xs :=
    (List.map_congr_left fun a _ => move a).trans (List.map_id _)
  have one : Entities.parts r [] = fun p => [p] := by
    funext p
    simp [Entities.parts,same]
  rw [one]
  exact List.flatMap_singleton' ps

theorem part_object {r : Resolve} {es : List Entities.Entry} {p q : Part} (mq : q ∈ Entities.parts r es p) :
    q.block.object = p.block.object := by
  unfold Entities.parts at mq
  dsimp only at mq
  split at mq
  · obtain rfl := List.mem_singleton.mp mq
    rfl
  · obtain ⟨e,_,rfl⟩ := List.mem_map.mp mq
    rfl

theorem Start.divided (h : Start s m t ids n) :
    Divided t ids (entriesOf s m t ids n) n (Frames.Audit.cut (Named.store t.job ids) (entriesOf s m t ids n)) := by
  obtain ⟨blocks,gc,input,excluded⟩ := store_source h.sited (List.nodup_append.mp (job_unique h.unique)).1 ids
  have absolute : (Named.store t.job ids).absoluteIds = t.job.absoluteIds := by
    unfold Named.store; split <;> rfl
  unfold Frames.Audit.cut
  split
  · rename_i none_
    have none_ := List.isEmpty_iff.mp none_
    rw [none_]
    refine ⟨?_,blocks,gc,fun _ _ => by rw [input],by simp,fun _ => by rw [input],?_,absolute⟩
    · rw [parts_none,store_parts]
    · intro p mp q mq
      have := parts_none (oracle t.job.source.input) [Named.stored ids p]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil] at this
      rw [this] at mq
      obtain rfl := List.mem_singleton.mp mq
      have := h.sited.chosen p mp
      unfold LinkPlan.belongs at this ⊢
      rwa [input,excluded,stored_id,stored_object]
  · refine ⟨?_,rfl,rfl,fun x lt => h.old_name lt,fun e me => (Entities.added h.whole h.fresh).new me,?_,?_,?_⟩
    · change (Named.store t.job ids).parts.flatMap (Entities.parts (oracle (Named.store t.job ids).source.input) _) = _
      rw [input,store_parts]
    · intro x
      unfold weakOnly
      rw [Entities.lower_select,List.flatMap_append,input]
      simp [Object.refs]
    · intro p mp q mq
      have := h.sited.chosen p mp
      simp only [LinkPlan.belongs,decide_eq_true_eq] at this ⊢
      refine ⟨?_,?_,List.not_mem_nil⟩
      · rw [Entities.lower_select,input,part_object mq,stored_object]
        exact List.mem_append_left _ this.1
      · rw [Entities.lower_discarded,input]
        rcases Entities.ids_mem mq with eq | ⟨e,me,_,eq⟩
        · rw [eq,stored_id]
          exact this.2.1
        · rw [eq,← input]
          exact (Entities.added h.whole h.fresh).gone e me
    · rw [← absolute]
      exact Entities.lower_absolute h.whole

/-! ## The plan -/

/-- The table gives this place to an entry. -/
def Seat (s : Sections) (m : Match) (t : Target) (e : Entities.Entry) (x : Nat × Nat) : Prop :=
  ∃ p ∈ t.job.parts, ∃ fr f, MergeTable s m p fr ∧ f ∈ fr.entries ∧ rowSpan f = e.span ∧ e.owner = p.block.id ∧
    x = (fr.output.val,f.out_off.val)

noncomputable def seat (s : Sections) (m : Match) (t : Target) (e : Entities.Entry) : Nat × Nat :=
  open Classical in if h : ∃ x, Seat s m t e x then h.choose else (0,0)

/-- The first entry at each place supplies the bytes of the others. -/
noncomputable def sharing (s : Sections) (m : Match) (t : Target) (es : List Entities.Entry) : List Sharing.Alias :=
  es.filterMap fun e => do
    let x ← es.find? fun x => seat s m t x == seat s m t e
    let p ← t.job.parts.find? (·.block.id == e.owner)
    if x.id = e.id then none else some ⟨e.part p [],x.part p [],0⟩

/-- An entry whose output section has other permissions than its part. -/
def Mixed (s : Sections) (m : Match) (t : Target) (e : Entities.Entry) : Prop :=
  ∃ p ∈ t.job.parts, e.owner = p.block.id ∧ ∃ o, s.outputs[(seat s m t e).1]? = some o ∧ partPermissions p ≠ access o.flags.val

noncomputable def planOf (s : Sections) (m : Match) (t : Target) (ids : List Nat) (n : Nat) (joined : List Nat)
    (place : Nat → Nat × Nat) : Plan where
  stored := ids
  joined := (joined.filter fun id => !(entriesOf s m t ids n).any (·.id == id)) ++
    (open Classical in (entriesOf s m t ids n).filter fun e => decide (Mixed s m t e)).map (·.id)
  entries := entriesOf s m t ids n
  aliases := sharing s m t (entriesOf s m t ids n)
  place id := match (entriesOf s m t ids n).find? (·.id == id) with
    | some e => seat s m t e
    | none => place id

theorem mixed_mem {s : Sections} {m : Match} {t : Target} {ids : List Nat} {n : Nat} {joined : List Nat} {place : Nat → Nat × Nat} {id : Nat} :
    id ∈ (planOf s m t ids n joined place).joined ↔ (id ∈ joined ∧ (entriesOf s m t ids n).any (·.id == id) = false) ∨
      ∃ e ∈ entriesOf s m t ids n, Mixed s m t e ∧ e.id = id := by
  simp only [planOf,List.mem_append,List.mem_filter,Bool.not_eq_true',List.mem_map,decide_eq_true_eq,and_assoc]

section Plan
variable (h : Start s m t ids n) (joined : List Nat) (place : Nat → Nat × Nat)
include h

theorem Start.seat {e : Entities.Entry} (me : e ∈ entriesOf s m t ids n) : Seat s m t e (seat s m t e) := by
  obtain ⟨p,mp,_,_,own,_,_,fr,f,table,mf,row⟩ := h.entry me
  have some_ : ∃ x, Seat s m t e x := ⟨_,p,mp,fr,f,table,mf,row,own,rfl⟩
  unfold BaldStage.seat
  rw [dite_eq_left some_]
  exact some_.choose_spec

theorem Start.place_entry {e : Entities.Entry} (me : e ∈ entriesOf s m t ids n) :
    (planOf s m t ids n joined place).place e.id = BaldStage.seat s m t e := by
  have some_ : ((entriesOf s m t ids n).find? (·.id == e.id)).isSome := List.find?_isSome.mpr ⟨e,me,by simp⟩
  obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp some_
  have hit := List.find?_some found
  have eq := Entities.entry_unique h.whole h.cuts h.fresh (List.mem_of_find?_eq_some found) me (beq_iff_eq.mp hit)
  simp only [planOf,found,eq]

theorem Start.aliased {id : Nat} : (∃ x ∈ sharing s m t (entriesOf s m t ids n), x.part.block.id = id) ↔
    ∃ e ∈ entriesOf s m t ids n, e.id = id ∧
      ∃ x, (entriesOf s m t ids n).find? (fun x => BaldStage.seat s m t x == BaldStage.seat s m t e) = some x ∧ x.id ≠ e.id := by
  unfold sharing
  constructor
  · rintro ⟨x,mx,rfl⟩
    obtain ⟨e,me,eq⟩ := List.mem_filterMap.mp mx
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at eq
    obtain ⟨y,found,p,_,eq⟩ := eq
    split at eq
    · cases eq
    · rename_i ne
      cases eq
      exact ⟨e,me,rfl,y,found,ne⟩
  · rintro ⟨e,me,rfl,y,found,ne⟩
    obtain ⟨p,mp,_,_,own,_⟩ := h.entry me
    have some_ : (t.job.parts.find? (·.block.id == e.owner)).isSome := List.find?_isSome.mpr ⟨p,mp,by simp [own]⟩
    obtain ⟨q,here⟩ := Option.isSome_iff_exists.mp some_
    refine ⟨⟨e.part q [],y.part q [],0⟩,List.mem_filterMap.mpr ⟨e,me,?_⟩,rfl⟩
    simp only [found,here,Option.bind_eq_bind,Option.bind_some,ite_eq_right ne]

theorem Start.cut_parts : ((planOf s m t ids n joined place).cut t).parts =
    (t.job.parts.map (Named.stored ids)).flatMap (Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n)) :=
  h.divided.parts

theorem Start.tls_parts : (planOf s m t ids n joined place).tls t =
    (t.tls.map (Named.stored ids)).flatMap (Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n)) := by
  unfold Plan.tls Target.tls
  split
  · rename_i none_
    simp [none_]
  · rename_i x some_
    simp only [some_,Option.map_some,Option.getD_some]
    have initial : Frames.Audit.initial x ids = x.tls.map (Named.stored ids) := by
      unfold Frames.Audit.initial
      split
      · rename_i empty
        obtain rfl := List.isEmpty_iff.mp empty
        exact ((List.map_congr_left fun p _ => by simp [Named.stored]).trans (List.map_id _)).symm
      · rfl
    change Frames.Audit.moved x ids (entriesOf s m t ids n) = _
    unfold Frames.Audit.moved
    rw [initial,h.sited.runtime x some_]
    split
    · rename_i empty
      rw [List.isEmpty_iff.mp empty,parts_none]
    · rfl

theorem Start.all_parts : (planOf s m t ids n joined place).parts t =
    ((t.job.parts ++ t.tls).map (Named.stored ids)).flatMap
      (Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n)) := by
  unfold Plan.parts
  rw [h.cut_parts,h.tls_parts,List.map_append,List.flatMap_append]

/-- An entry as a part of the divided job. -/
structure Piece (s : Sections) (m : Match) (t : Target) (ids : List Nat) (n : Nat) (q : Part) (e : Entities.Entry) (p : Part)
    (fr : Fragments) (f : Row) : Prop where
  mem : e ∈ entriesOf s m t ids n
  id : q.block.id = e.id
  owner : e.owner = p.block.id
  real : p ∈ t.job.parts
  table : MergeTable s m p fr
  row : f ∈ fr.entries
  span : rowSpan f = e.span
  seat : seat s m t e = (fr.output.val,f.out_off.val)
  size : q.size = f.len.val
  flags : q.flags = p.flags
  called : q.name = p.name
  noted : q.note = p.note
  zero : q.zeroFill = p.zeroFill
  data : q.zeroFill = false
  able : Sharing.eligible q = true
  alignment : q.alignment = Nat.gcd (max 1 p.alignment) e.span.start
  fields : q.block.sites = ((p.block.sites.drop e.span.start).take e.span.length).map
    fun a => {a with owner := e.id, offset := a.offset - e.span.start}
  literal : ∀ a ∈ q.block.sites, a.kind = .literal ∧ a.key = none
  offsets : q.block.sites.map Site.offset = List.range q.size

theorem Start.piece {q : Part} (mq : q ∈ (planOf s m t ids n joined place).parts t)
    (cut : (planOf s m t ids n joined place).divided q.block.id) :
    q ∈ ((planOf s m t ids n joined place).cut t).parts ∧ ∃ e p fr f, Piece s m t ids n q e p fr f := by
  rw [h.all_parts] at mq
  obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
  rcases h.cases mp mq with ⟨no,_⟩ | ⟨e,me,real,same,own,rfl⟩
  · exact absurd cut no
  refine ⟨?_,e,p,?_⟩
  · rw [h.cut_parts]
    exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem real,mq⟩
  obtain ⟨p',mp',fr,f,table,row,span,own',seat_⟩ := h.seat me
  obtain rfl := h.same_part (List.mem_append_left _ mp') mp (own'.symm.trans own)
  have here := mem_store real same
  have shape : (e.part p' (p'.block.sites.map (Entities.move (oracle t.job.source.input) (entriesOf s m t ids n)))).block.sites = _ :=
    Entities.entry_sites h.whole h.cuts here me own (oracle t.job.source.input)
  have able := Entities.entry_eligible h.whole h.cuts here me own (oracle t.job.source.input)
  obtain ⟨_,_,_,able',_,_,sp,_⟩ := h.entry me
  have some_ : cutOf s m p' ≠ [] := by
    unfold cutOf
    rw [dite_eq_left ⟨fr,table⟩]
    exact fun none_ => (Classical.choose_spec (⟨fr,table⟩ : ∃ fr, MergeTable s m p' fr)).some_ (List.map_eq_nil_iff.mp none_)
  refine ⟨fr,f,me,rfl,own,real,table,row,span,seat_,?_,rfl,rfl,rfl,rfl,?_,able,rfl,shape,?_,?_⟩
  · simp only [Entities.Entry.part,Entities.Span.length,← span,rowSpan]
    omega
  · simp only [Sharing.eligible,Bool.and_eq_true,Bool.not_eq_true'] at able
    exact able.1.1.1.1.1.1.1.2
  · simp only [Sharing.eligible,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at able
    exact able.1.1.2
  · have stop := (table.tiles.mem _ (List.mem_map_of_mem row)).2.2
    rw [span] at stop
    rw [shape,List.map_map]
    have bytes := h.cuts.bytes p' here some_
    have : (Site.offset ∘ fun a : Site => {a with owner := e.id, offset := a.offset - e.span.start}) =
        (fun k => k - e.span.start) ∘ Site.offset := rfl
    rw [this,← List.map_map,List.map_take,List.map_drop,bytes]
    apply List.ext_getElem
    · simp only [List.length_map,List.length_take,List.length_drop,List.length_range,Entities.Entry.part,Entities.Span.length]
      omega
    · intro i _ _
      simp

omit h in
theorem Piece.stop {q : Part} {e p fr f} (x : Piece s m t ids n q e p fr f) : e.span.stop ≤ p.size ∧ 0 < f.len.val := by
  have := x.table.tiles.mem _ (List.mem_map_of_mem x.row)
  have eq := x.span
  simp only [rowSpan] at this eq
  rw [← eq]
  dsimp only
  omega

omit h in
/-- The bytes of a piece are those that its row covers. -/
theorem Piece.content {q : Part} {e p fr f} (x : Piece s m t ids n q e p fr f) :
    q.block.sites.map Site.addend = content p (rowSpan f) := by
  rw [x.fields,x.span,List.map_map]
  rfl

theorem Start.place_piece {q : Part} {e p fr f} (x : Piece s m t ids n q e p fr f) :
    (planOf s m t ids n joined place).place q.block.id = (fr.output.val,f.out_off.val) := by
  rw [x.id,h.place_entry joined place x.mem,x.seat]

/-- Two pieces have room of their own, or they are the same bytes. -/
theorem Start.pieces {q q' : Part} {e p fr f e' p' fr' f'} (x : Piece s m t ids n q e p fr f)
    (y : Piece s m t ids n q' e' p' fr' f') :
    Clear ((planOf s m t ids n joined place).place q.block.id) q.size
      ((planOf s m t ids n joined place).place q'.block.id) q'.size ∨
    (BaldStage.seat s m t e = BaldStage.seat s m t e' ∧ q.size = q'.size ∧
      q.block.sites.map Site.addend = q'.block.sites.map Site.addend) := by
  rw [h.place_piece joined place x,h.place_piece joined place y,x.size,y.size]
  by_cases same : fr.output.val = fr'.output.val
  · rcases h.tables.apart p x.real p' y.real fr fr' x.table y.table same f x.row f' y.row with lt | lt | ⟨off,bytes⟩
    · exact .inl fun _ => .inl lt
    · exact .inl fun _ => .inr lt
    · refine .inr ⟨by rw [x.seat,y.seat,same,off],?_,by rw [x.content,y.content,bytes]⟩
      have sizes := congrArg List.length bytes
      rw [← x.content,← y.content] at sizes
      have a := congrArg List.length x.offsets
      have b := congrArg List.length y.offsets
      simp only [List.length_map,List.length_range] at sizes a b
      rw [← x.size,← y.size]
      omega
  · exact .inl fun eq => absurd eq same

omit h in
/-- A field outside of the entries keeps its meaning. -/
theorem meant_site {es : List Entities.Entry} {k : LinkObjects.Job} {old names : List Nat} (d : Divided t ids es n k)
    (keep : ∀ id ∈ old, id ∈ names) (entries_ : ∀ e ∈ es, e.id ∈ names) {a : Site}
    (plain : Entities.find es a.owner a.offset = none) (meant : Meant t.job.source.input old a)
    (small : ∀ x, a.key = some x → x < n) :
    (Entities.move (oracle t.job.source.input) es a).owner = a.owner ∧
      Meant k.source.input names (Entities.move (oracle t.job.source.input) es a) := by
  have stay (none_ : ∀ d, a.key.bind (oracle t.job.source.input) = some d → Entities.destination es a d = none) :
      Entities.move (oracle t.job.source.input) es a = a := by
    unfold Entities.move
    rw [plain]
    cases use : a.key.bind (oracle t.job.source.input) with
    | none => rfl
    | some d => simp [none_ d use]
  have same : Meant k.source.input names a := by
    unfold Meant at meant ⊢
    cases key : a.key with
    | none => rw [key] at meant; exact meant
    | some x =>
      rw [key] at meant
      dsimp only at meant ⊢
      rw [d.old x (small x key),d.weak x]
      refine ⟨meant.1,?_⟩
      have := meant.2
      cases use : oracle t.job.source.input x with
      | none => rw [use] at this; exact this
      | some y => rw [use] at this; exact keep _ this
  cases use : a.key.bind (oracle t.job.source.input) with
  | none => rw [stay fun d eq => by rw [use] at eq; cases eq]; exact ⟨rfl,same⟩
  | some y =>
    cases found : Entities.destination es a y with
    | none =>
      rw [stay fun d eq => by rw [use] at eq; cases eq; exact found]
      exact ⟨rfl,same⟩
    | some e =>
      have me : e ∈ es := by
        simp only [Entities.destination,Option.bind_eq_bind,Option.bind_eq_some_iff] at found
        obtain ⟨_,_,k,_,found⟩ := found
        rcases Option.or_eq_some_iff.mp found with y | ⟨_,y⟩
        · exact List.mem_of_find?_eq_some y
        · exact List.mem_of_find?_eq_some y
      have eq : Entities.move (oracle t.job.source.input) es a =
          {a with key := some e.key, addend := (y.value : Int) + a.addend - e.span.start} := by
        simp [Entities.move,plain,use,found]
      rw [eq]
      refine ⟨rfl,?_⟩
      unfold Meant
      dsimp only
      rw [d.new e me]
      refine ⟨?_,entries_ e me⟩
      obtain ⟨x,key,_⟩ := Option.bind_eq_some_iff.mp use
      unfold Meant at meant
      rw [key] at meant
      exact meant.1

theorem Start.entry_name {e : Entities.Entry} (me : e ∈ entriesOf s m t ids n) :
    ∃ q ∈ (planOf s m t ids n joined place).parts t, q.block.id = e.id := by
  obtain ⟨p,mp,same,_,own,_⟩ := h.entry me
  refine ⟨e.part p (p.block.sites.map (Entities.move (oracle t.job.source.input) (entriesOf s m t ids n))),?_,rfl⟩
  rw [h.all_parts]
  refine List.mem_flatMap.mpr ⟨p,List.mem_map.mpr ⟨p,List.mem_append_left _ mp,same⟩,?_⟩
  unfold Entities.parts
  dsimp only
  have inside : e ∈ (entriesOf s m t ids n).filter (·.owner == p.block.id) := List.mem_filter.mpr ⟨me,by simp [own]⟩
  rw [ite_eq_right (by simpa [List.isEmpty_iff] using List.ne_nil_of_mem inside)]
  exact List.mem_map_of_mem inside

/-- The fields of the divided program refer to its parts. -/
theorem Start.meant {q : Part} (mq : q ∈ (planOf s m t ids n joined place).parts t) :
    let k := (planOf s m t ids n joined place).cut t
    let names := ((planOf s m t ids n joined place).parts t).map (·.block.id) ++ k.absoluteIds
    ∀ a ∈ q.block.sites, a.owner ∈ names ∧ Meant k.source.input names a := by
  have k : Divided t ids (entriesOf s m t ids n) n ((planOf s m t ids n joined place).cut t) := h.divided
  dsimp only
  have mq_ := mq
  have old := h.scanned
  have input : t.all.source.input = t.job.source.input := by unfold Target.all; split <;> rfl
  rw [covers_iff input,all_sites h.sited] at old
  have keep (id : Nat) (m_ : id ∈ (blank t.job (t.job.parts ++ t.tls)).map Base.id) :
      id ∈ ((planOf s m t ids n joined place).parts t).map (·.block.id) ++ ((planOf s m t ids n joined place).cut t).absoluteIds := by
    rw [blank_id] at m_
    rcases List.mem_append.mp m_ with part | absolute
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp part
      obtain ⟨x,mx,eq⟩ := h.keeps mp
      refine List.mem_append_left _ (List.mem_map.mpr ⟨x,?_,eq⟩)
      rw [h.all_parts]
      exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mp,mx⟩
    · exact List.mem_append_right _ (k.absolute.symm ▸ absolute)
  have own : q.block.id ∈ ((planOf s m t ids n joined place).parts t).map (·.block.id) ++
      ((planOf s m t ids n joined place).cut t).absoluteIds := List.mem_append_left _ (List.mem_map_of_mem mq_)
  by_cases cut : (planOf s m t ids n joined place).divided q.block.id
  · obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place mq cut
    intro a ma
    obtain ⟨_,key⟩ := x.literal a ma
    have fields := x.fields ▸ ma
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp fields
    refine ⟨x.id ▸ own,?_⟩
    have here := List.mem_of_mem_drop (List.mem_of_mem_take mb)
    have := (old.2 b (List.mem_flatMap.mpr ⟨p,List.mem_append_left _ x.real,here⟩)).2
    unfold Meant at this ⊢
    dsimp only at key ⊢
    rw [key] at this ⊢
    exact this
  rw [h.all_parts] at mq
  obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
  rcases h.cases mp mq with ⟨no,rfl⟩ | ⟨e,me,_,_,_,rfl⟩
  case inr => exact absurd ⟨e,me,rfl⟩ cut
  intro a ma
  obtain ⟨b,mb,rfl⟩ := List.mem_map.mp ma
  have owner : b.owner = p.block.id ∧ Meant t.job.source.input ((blank t.job (t.job.parts ++ t.tls)).map Base.id) b ∧
      ∀ x, b.key = some x → x < n := by
    rcases stored_sites ids p with eq | zero
    · rw [eq] at mb
      exact ⟨h.sited.owners p mp b mb,(old.2 b (List.mem_flatMap.mpr ⟨p,mp,mb⟩)).2,h.keys p mp b mb⟩
    · obtain ⟨own,key,weak⟩ := zero b mb
      exact ⟨own,by unfold Meant; rw [key]; exact weak,fun x eq => by rw [key] at eq; cases eq⟩
  obtain ⟨owner,meant,small⟩ := owner
  have none_ : Entities.find (entriesOf s m t ids n) b.owner b.offset = none := by
    cases found : Entities.find (entriesOf s m t ids n) b.owner b.offset with
    | none => rfl
    | some e =>
      obtain ⟨me,eq,_⟩ := Entities.selected found
      obtain ⟨p',mp',same,_,own',_,span,_⟩ := h.entry me
      obtain rfl := h.same_part (List.mem_append_left _ mp') mp (own'.symm.trans (eq.trans owner))
      obtain ⟨x,mx,_,id⟩ := h.first_entry mp' same (List.ne_nil_of_mem span)
      exact absurd ⟨x,mx,id.trans (stored_id ids p').symm⟩ no
  obtain ⟨own_,meant⟩ := meant_site k keep (fun e me => by
    obtain ⟨x,mx,eq⟩ := h.entry_name joined place me
    exact List.mem_append_left _ (List.mem_map.mpr ⟨x,mx,eq⟩)) none_ meant small
  exact ⟨own_ ▸ owner ▸ stored_id ids p ▸ own,meant⟩

omit h in
theorem lower_literal {r : Resolve} {tp : Nat} {b : Block} (plain : ∀ a ∈ b.sites, a.key = none) :
    LinkReference.Tls.lowerBlock r tp b = b := by
  unfold LinkReference.Tls.lowerBlock
  have : b.sites.map (LinkReference.Tls.lower r tp) = b.sites :=
    (List.map_congr_left fun a ma => ((relowers_tls r tp).sites ⟨b.object,b.id,[a],b.retain,b.unwind,b.markers,b.linkOrder⟩).elim
      fun g ⟨_,_⟩ => by simp [LinkReference.Tls.lower,plain a ma]).trans (List.map_id _)
  rw [this]

omit h in
/-- The code after the thread pointer is known. -/
theorem code_source (g : Plan) (t : Target) (block : Template) (blocks : (g.cut t).source.blocks = (g.cut t).parts.map Part.block)
    (gc : (g.cut t).source.gc = false) : ∃ f : Block → Block, Relowers f ∧
      (g.code t block).parts = (g.cut t).parts.map (fun p => {p with block := f p.block}) ∧
      (g.code t block).source.blocks = (g.cut t).parts.map (f ∘ Part.block) ∧ (g.code t block).source.gc = false ∧
      (g.code t block).source.input = (g.cut t).source.input ∧ (g.code t block).source.excluded = (g.cut t).source.excluded ∧
      ∀ b : Block, (∀ a ∈ b.sites, a.key = none) → f b = b := by
  unfold Plan.code
  split
  · exact ⟨id,relowers_id,by simp,blocks,gc,rfl,rfl,fun _ _ => rfl⟩
  · refine ⟨_,relowers_tls _ _,rfl,?_,rfl,rfl,rfl,fun _ => lower_literal⟩
    simp only [Frames.Audit.adjusted,List.map_map]
    rfl

theorem Start.no_alias {q : Part} {e p fr f} (x : Piece s m t ids n q e p fr f)
    (free : ∀ a ∈ (planOf s m t ids n joined place).aliases, a.part.block.id ≠ q.block.id) :
    (entriesOf s m t ids n).find? (fun y => BaldStage.seat s m t y == BaldStage.seat s m t e) = some e := by
  have some_ : ((entriesOf s m t ids n).find? fun y => BaldStage.seat s m t y == BaldStage.seat s m t e).isSome :=
    List.find?_isSome.mpr ⟨e,x.mem,by simp⟩
  obtain ⟨y,found⟩ := Option.isSome_iff_exists.mp some_
  by_cases same : y.id = e.id
  · rw [found,Entities.entry_unique h.whole h.cuts h.fresh (List.mem_of_find?_eq_some found) x.mem same]
  · obtain ⟨a,ma,eq⟩ := h.aliased.mpr ⟨e,x.mem,rfl,y,found,same⟩
    exact absurd (eq.trans x.id.symm) (free a ma)

/-- Every byte of an entry that is left out has a copy. -/
theorem Start.copied (block : Template) : ∀ a ∈ sites ((planOf s m t ids n joined place).code t block).source
      (oracle ((planOf s m t ids n joined place).code t block).source.input),
    ∃ c ∈ sites (Sharing.physical ((planOf s m t ids n joined place).code t block) (planOf s m t ids n joined place).aliases).source
      (oracle (Sharing.physical ((planOf s m t ids n joined place).code t block) (planOf s m t ids n joined place).aliases).source.input),
      SameByte (planOf s m t ids n joined place) ((planOf s m t ids n joined place).cut t).parts a c := by
  have k : Divided t ids (entriesOf s m t ids n) n ((planOf s m t ids n joined place).cut t) := h.divided
  obtain ⟨f,low,parts,blocks,gc,input,excluded,plain⟩ := code_source (planOf s m t ids n joined place) t block k.blocks k.gc
  have chosen : ∀ q ∈ ((planOf s m t ids n joined place).cut t).parts, ∀ src : Source,
      src.input = ((planOf s m t ids n joined place).cut t).source.input →
      src.excluded = ((planOf s m t ids n joined place).cut t).source.excluded → belongs src q.block = true := by
    intro q mq src eq eq'
    rw [k.parts] at mq
    obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
    have := k.belongs p (List.mem_append_left _ mp) q mq
    unfold belongs at this ⊢
    rwa [eq,eq']
  generalize out : (planOf s m t ids n joined place).aliases.map (·.part.block.id) = gone
  have less (r : Resolve) : sites (Sharing.physical ((planOf s m t ids n joined place).code t block)
      (planOf s m t ids n joined place).aliases).source r =
      (((planOf s m t ids n joined place).cut t).parts.filter fun q => !gone.contains q.block.id).flatMap
        fun p => (f p.block).sites := by
    refine source_sites (src := (Sharing.physical ((planOf s m t ids n joined place).code t block)
      (planOf s m t ids n joined place).aliases).source) low ?_ (by rfl)
      (fun q mq => chosen q (List.mem_filter.mp mq).1 _ input excluded) r
    simp only [Sharing.physical,parts,out,List.filter_map,List.map_map]
    rw [show ((fun p : Part => !gone.contains p.block.id) ∘ fun p : Part => {p with block := f p.block}) =
      fun q => !gone.contains q.block.id from funext fun q => by simp [low.id]]
    rfl
  intro a ma
  rw [source_sites low blocks gc (fun q mq => chosen q mq _ input excluded)] at ma
  obtain ⟨q,mq,ma⟩ := List.mem_flatMap.mp ma
  by_cases here : q.block.id ∈ gone
  case neg =>
    refine ⟨a,?_,.inl rfl⟩
    rw [less]
    exact List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨mq,by simpa using here⟩,ma⟩
  rw [← out] at here
  obtain ⟨al,mal,eq⟩ := List.mem_map.mp here
  obtain ⟨e,me,id,y,found,ne⟩ := h.aliased.mp ⟨al,mal,eq⟩
  have my := List.mem_of_find?_eq_some found
  have seats := List.find?_some found
  simp only [beq_iff_eq] at seats
  obtain ⟨_,e',p,fr,row,x⟩ := h.piece joined place (List.mem_append_left _ mq) ⟨e,me,id⟩
  obtain rfl := Entities.entry_unique h.whole h.cuts h.fresh me x.mem (id.trans x.id)
  obtain ⟨q',mq',id'⟩ := h.entry_name joined place my
  obtain ⟨real,e',p',fr',row',x'⟩ := h.piece joined place mq' ⟨y,my,id'.symm⟩
  obtain rfl := Entities.entry_unique h.whole h.cuts h.fresh my x'.mem (id'.symm.trans x'.id)
  have places : (planOf s m t ids n joined place).place q.block.id = (planOf s m t ids n joined place).place q'.block.id := by
    rw [x.id,x'.id,h.place_entry joined place me,h.place_entry joined place my,seats]
  have pos := x.size ▸ x.stop.2
  have pos' := x'.size ▸ x'.stop.2
  rcases h.pieces joined place x x' with clear | ⟨_,size,bytes⟩
  · have := clear (by rw [places])
    rw [places] at this
    omega
  rw [plain q.block fun a ma => (x.literal a ma).2] at ma
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp ma
  have lengths : q.block.sites.length = q'.block.sites.length := by simpa using congrArg List.length bytes
  have lt' : i < q'.block.sites.length := lengths ▸ lt
  refine ⟨q'.block.sites[i],?_,.inr ⟨⟨q,mq,pos,?_⟩,⟨q',real,pos',?_⟩,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [less]
    refine List.mem_flatMap.mpr ⟨q',List.mem_filter.mpr ⟨real,?_⟩,?_⟩
    · simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not]
      intro bad
      rw [← out] at bad
      obtain ⟨al,mal,eq⟩ := List.mem_map.mp bad
      obtain ⟨z,mz,zid,w,found',ne'⟩ := h.aliased.mp ⟨al,mal,eq⟩
      obtain rfl := Entities.entry_unique h.whole h.cuts h.fresh mz my (zid.trans id')
      rw [seats,found] at found'
      cases found'
      exact ne' rfl
    · rw [plain q'.block fun a ma => (x'.literal a ma).2]
      exact List.getElem_mem lt'
  all_goals have left := List.getElem_mem lt
  all_goals have right := List.getElem_mem lt'
  · rw [x.id]
    simp only [x.fields,List.getElem_map]
  · rw [x'.id]
    simp only [x'.fields,List.getElem_map]
  · exact (x.literal _ left).1
  · exact (x'.literal _ right).1
  · exact (x.literal _ left).2
  · exact (x'.literal _ right).2
  · have := List.getElem_map Site.addend (l := q.block.sites) (i := i) (h := by simpa using lt)
    have other := List.getElem_map Site.addend (l := q'.block.sites) (i := i) (h := by simpa using lt')
    rw [← this,← other]
    simp only [bytes]
  all_goals
    have own : (q.block.sites[i]).owner = q.block.id := by rw [x.id]; simp only [x.fields,List.getElem_map]
    have own' : (q'.block.sites[i]).owner = q'.block.id := by rw [x'.id]; simp only [x'.fields,List.getElem_map]
    rw [own,own',places]
  have off : (q.block.sites[i]).offset = i := by
    have := List.getElem_map Site.offset (l := q.block.sites) (i := i) (h := by simpa using lt)
    rw [← this]
    simp only [x.offsets,List.getElem_range]
  have off' : (q'.block.sites[i]).offset = i := by
    have := List.getElem_map Site.offset (l := q'.block.sites) (i := i) (h := by simpa using lt')
    rw [← this]
    simp only [x'.offsets,List.getElem_range]
  rw [off,off']

theorem Start.distinct_ids : (((planOf s m t ids n joined place).parts t).map (·.block.id) ++
    ((planOf s m t ids n joined place).cut t).absoluteIds).Nodup := by
  have k : Divided t ids (entriesOf s m t ids n) n ((planOf s m t ids n joined place).cut t) := h.divided
  have unique := h.unique
  have whole := h.divides.1
  have absolute : (Entities.lower (Named.store t.job ids) (entriesOf s m t ids n)).absoluteIds =
      ((planOf s m t ids n joined place).cut t).absoluteIds := by
    refine (Entities.lower_absolute h.whole).trans (Eq.trans ?_ k.absolute.symm)
    unfold Named.store; split <;> rfl
  rw [show (Entities.lower (Named.store t.job ids) (entriesOf s m t ids n)).parts =
    ((planOf s m t ids n joined place).cut t).parts by
      rw [h.cut_parts]
      change (Named.store t.job ids).parts.flatMap (Entities.parts (oracle (Named.store t.job ids).source.input) _) = _
      rw [h.input,store_parts],absolute] at whole
  -- Thread-local parts have no entries.
  have alone {q : Part} (mq : q ∈ (planOf s m t ids n joined place).tls t) :
      ¬(planOf s m t ids n joined place).divided q.block.id := by
    rw [h.tls_parts] at mq
    obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
    rcases h.cases (List.mem_append_right _ mp) mq with ⟨no,_⟩ | ⟨_,_,real,_⟩
    · exact no
    · rw [List.map_append,List.append_assoc] at unique
      have := (List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem real) _
        (List.mem_append_left _ (List.mem_map_of_mem mp))
      exact absurd rfl this
  have tls : ((planOf s m t ids n joined place).tls t).map (·.block.id) = t.tls.map (·.block.id) := by
    have each : ∀ p ∈ t.tls, (Entities.parts (oracle t.job.source.input) (entriesOf s m t ids n) (Named.stored ids p)).map
        (·.block.id) = [p.block.id] := by
      intro p mp
      unfold Entities.parts
      dsimp only
      split
      · simp [stored_id]
      · rename_i some_
        rw [List.isEmpty_iff] at some_
        obtain ⟨e,inside⟩ := List.exists_mem_of_ne_nil _ some_
        obtain ⟨me,own⟩ := List.mem_filter.mp inside
        simp only [beq_iff_eq,stored_id] at own
        obtain ⟨p',mp',_,_,own',_⟩ := h.entry me
        rw [List.map_append,List.append_assoc] at unique
        exact absurd (own'.symm.trans own) ((List.nodup_append.mp unique).2.2 _ (List.mem_map_of_mem mp') _
          (List.mem_append_left _ (List.mem_map_of_mem mp)))
    rw [h.tls_parts,List.map_flatMap,List.flatMap_map]
    clear alone whole unique k
    generalize t.tls = ps at each
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons,each p (by simp),ih fun q mq => each q (List.mem_cons_of_mem _ mq)]
      rfl
  obtain ⟨one,abs,apart⟩ := List.nodup_append.mp whole
  rw [List.map_append,List.append_assoc] at unique
  obtain ⟨_,rest,_⟩ := List.nodup_append.mp unique
  unfold Plan.parts
  rw [List.map_append,tls,List.append_assoc]
  refine List.nodup_append.mpr ⟨one,k.absolute.symm ▸ rest,?_⟩
  intro x mx y my
  rcases List.mem_append.mp my with tls_ | abs_
  · obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mx
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp tls_
    have mq := h.cut_parts joined place ▸ mq
    obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
    have old := h.unique
    rw [List.map_append,List.append_assoc] at old
    rcases h.cases (List.mem_append_left _ mp) mq with ⟨_,rfl⟩ | ⟨e,me,real,_,own,rfl⟩
    · dsimp only
      rw [stored_id]
      exact (List.nodup_append.mp old).2.2 _ (List.mem_map_of_mem mp) _ (List.mem_append_left _ (List.mem_map_of_mem mr))
    · change e.id ≠ r.block.id
      unfold Entities.Entry.id
      split
      · rw [own]
        exact (List.nodup_append.mp old).2.2 _ (List.mem_map_of_mem mp) _ (List.mem_append_left _ (List.mem_map_of_mem mr))
      · obtain ⟨_,_,_,_,_,ge,_⟩ := h.entry me
        have := h.small r (List.mem_append_right _ mr)
        omega
  · exact apart x mx y abs_

end Plan

theorem fold_bits (qs : List Part) (n i : Nat) : (qs.foldl (fun x q => x ||| (q.flags &&& 5)) n).testBit i =
    (n.testBit i || qs.any fun q => (q.flags &&& 5).testBit i) := by
  induction qs generalizing n with
  | nil => simp
  | cons q qs ih => rw [List.foldl_cons,ih,Nat.testBit_or,List.any_cons,Bool.or_assoc]

/-- The parts go to the same output section. A stored part has another type,
but only where types do not matter. -/
structure Alike (y x : Part) : Prop where
  flags : y.flags = x.flags
  called : y.name = x.name
  noted : y.note = x.note
  zero : y.zeroFill = x.zeroFill ∨ Named.mixed x.name = true

theorem Alike.trans {x y z : Part} (a : Alike x y) (b : Alike y z) : Alike x z where
  flags := a.flags.trans b.flags
  called := a.called.trans b.called
  noted := a.noted.trans b.noted
  zero := by
    rcases a.zero with h | h
    · exact b.zero.imp h.trans id
    · exact .inr (b.called ▸ h)

theorem mixed_same {m n : List Nat} (same : Named.outputName m = Named.outputName n) : Named.mixed m = Named.mixed n := by
  unfold Named.mixed; rw [same]

theorem Alike.together {p q x y : Part} (a : Alike q p) (b : Alike y x) : Named.together q y = Named.together p x := by
  unfold Named.together
  rw [a.called,b.called,a.noted,b.noted,a.flags,b.flags]
  by_cases near : Named.outputName x.name = Named.outputName p.name
  · by_cases any : Named.mixed p.name = true
    · rw [any,Bool.true_or,Bool.true_or]
    · rw [a.zero.resolve_right any,b.zero.resolve_right (by rwa [mixed_same near])]
  · rw [beq_eq_false_iff_ne.mpr near,Bool.false_and,Bool.false_and]

/-- Cutting the parts of an output section does not change its permissions. -/
theorem joined_same {ps qs : List Part} {is js : List Nat} {p q : Part} (hp : p.block.id ∈ is) (hq : q.block.id ∈ js)
    (same : Alike q p) (there : ∀ x ∈ ps, ∃ y ∈ qs, Alike y x) (back : ∀ y ∈ qs, ∃ x ∈ ps, Alike y x) :
    (Named.joined qs js q).flags = (Named.joined ps is p).flags := by
  unfold Named.joined
  rw [ite_eq_left (by simpa using hq),ite_eq_left (by simpa using hp)]
  dsimp only
  rw [same.flags,same.called]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [fold_bits,fold_bits]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,List.mem_filter]
  constructor
  · rintro ⟨y,⟨my,near⟩,bit⟩
    obtain ⟨x,mx,a⟩ := back y my
    exact ⟨x,⟨mx,by rwa [same.together a] at near⟩,by rwa [a.flags] at bit⟩
  · rintro ⟨x,⟨mx,near⟩,bit⟩
    obtain ⟨y,my,a⟩ := there x mx
    exact ⟨y,⟨my,by rwa [same.together a]⟩,by rwa [a.flags]⟩

theorem stored_alike {t : Target} {ids : List Nat} (mixes : Mixes t ids) {p : Part} (mp : p ∈ t.job.parts) : Alike (Named.stored ids p) p := by
  unfold Named.stored
  split
  · rename_i c
    rw [Bool.and_eq_true,List.contains_iff_mem] at c
    exact ⟨rfl,rfl,rfl,.inr (mixes p mp c.2 c.1)⟩
  · exact ⟨rfl,rfl,rfl,.inl rfl⟩

/-- Each part has pieces, which go to the same output section. -/
theorem pieces_shape (r : Resolve) (es : List Entities.Entry) (p : Part) :
    Entities.parts r es p ≠ [] ∧ ∀ q ∈ Entities.parts r es p, Alike q p := by
  unfold Entities.parts
  dsimp only
  split
  · exact ⟨by simp,fun q mq => by rw [List.mem_singleton.mp mq]; exact ⟨rfl,rfl,rfl,.inl rfl⟩⟩
  · rename_i some_
    refine ⟨fun none_ => some_ (by rw [List.map_eq_nil_iff.mp none_]; rfl),fun q mq => ?_⟩
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mq
    exact ⟨rfl,rfl,rfl,.inl rfl⟩

/-- Dividing sections binds the names of the program to the same definitions. -/
theorem Start.kept_name (h : Start s m t ids n) {p : Part} (mp : p ∈ t.job.parts ++ t.tls) {a : Site} (ma : a ∈ p.block.sites) :
    a.key.bind (oracle (Frames.Audit.cut (Named.store t.job ids) (entriesOf s m t ids n)).source.input) =
      a.key.bind (oracle t.job.source.input) := by
  cases key : a.key with
  | none => rw [Option.bind_none,Option.bind_none]
  | some x =>
    rw [Option.bind_some,Option.bind_some]
    exact h.divided.old x (h.keys p mp a ma x key)

/-- Where the plan puts the entries: each is a row of the table of its section, and together they hold every byte. -/
structure Seated (s : Sections) (m : Match) (t : Target) (g : Plan) : Prop where
  seats : ∀ e ∈ g.entries, Seat s m t e (g.place e.id)
  parts : ∀ e ∈ g.entries, ∃ q ∈ g.parts t, q.block.id = e.id
  cover : ∀ p ∈ t.job.parts, (∃ fr, MergeTable s m p fr) → ∀ v < p.size, ∃ e ∈ g.entries, e.owner = p.block.id ∧ e.span.has v = true

theorem Start.seated (h : Start s m t ids n) (joined : List Nat) (place : Nat → Nat × Nat) :
    Seated s m t (planOf s m t ids n joined place) := by
  refine ⟨fun e me => ?_,fun e me => h.entry_name joined place me,fun p mp ⟨fr,table⟩ v lt => ?_⟩
  · rw [h.place_entry joined place me]
    exact h.seat me
  · have some_ : cutOf s m p ≠ [] := by
      unfold cutOf
      rw [dite_eq_left ⟨fr,table⟩]
      exact fun none_ => (Classical.choose_spec (⟨fr,table⟩ : ∃ fr, MergeTable s m p fr)).some_ (List.map_eq_nil_iff.mp none_)
    have able := table_eligible table (by omega)
    simp only [Sharing.eligible,Bool.and_eq_true,Bool.not_eq_true'] at able
    have mq := mem_store (ids := ids) mp (stored_plain ids able.1.1.1.1.1.1.1.2)
    obtain ⟨x,found,_⟩ := Entities.located (n := n) h.whole h.cuts mq some_ lt
    have both := List.find?_some found
    simp only [Bool.and_eq_true,beq_iff_eq] at both
    exact ⟨x,List.mem_of_find?_eq_some found,both⟩

private theorem planned_entries (sited : Sited t) (tables : MergeTables s m t) (scanned : Scanned t) (b : Binding σ)
    (mixes : Mixes t ids) (joined : List Nat) (place : Nat → Nat × Nat) : ∃ n, Start s m t ids n ∧
      (∀ id, ¬(planOf s m t ids n joined place).divided id → (planOf s m t ids n joined place).place id = place id ∧
        (id ∈ (planOf s m t ids n joined place).joined ↔ id ∈ joined)) ∧ Merged s m b t (planOf s m t ids n joined place) := by
  obtain ⟨n,past,h⟩ := start_exists (ids := ids) (1 + LinkIndex.stride * m.note.getD 0) sited tables scanned.covered
  have k : Divided t ids (entriesOf s m t ids n) n ((planOf s m t ids n joined place).cut t) := h.divided
  have undivided {id : Nat} (no : ¬(planOf s m t ids n joined place).divided id) :
      (entriesOf s m t ids n).any (·.id == id) = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨e,me,eq⟩ := List.any_eq_true.mp bad
    exact no ⟨e,me,beq_iff_eq.mp eq⟩
  have belongs_ : ∀ q ∈ (planOf s m t ids n joined place).parts t, ∀ src : Source,
      src.input = ((planOf s m t ids n joined place).cut t).source.input →
      src.excluded = ((planOf s m t ids n joined place).cut t).source.excluded → belongs src q.block = true := by
    intro q mq src eq eq'
    rw [h.all_parts] at mq
    obtain ⟨p,here,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp here
    have := k.belongs p mp q mq
    unfold belongs at this ⊢
    rwa [eq,eq']
  refine ⟨n,h,?_,?_⟩
  · intro id no
    have none_ := undivided no
    have missing : (entriesOf s m t ids n).find? (·.id == id) = none := by
      rw [List.find?_eq_none]
      intro e me
      simpa using List.any_eq_false.mp none_ e me
    refine ⟨by simp only [planOf,missing],?_⟩
    have apart : ∀ e ∈ entriesOf s m t ids n, e.id ≠ id := fun e me => by simpa using List.any_eq_false.mp none_ e me
    rw [mixed_mem]
    exact ⟨fun h => (h.resolve_right fun ⟨e,me,_,eq⟩ => apart e me eq).1,fun here => .inl ⟨here,none_⟩⟩
  refine {
    divides := .inr h.divides
    tabled := ?_
    fresh := ?_
    follows := ?_
    spots := ?_
    fits := ?_
    pooled := ?_
    apart := ?_
    hosts := ?_
    copies := fun block => h.copied joined place block
    distinct := h.distinct_ids joined place
    covered := ?_ }
  · intro file sec p n' lt place_ map_ q mq id
    have mq_ := mq
    rw [h.all_parts] at mq
    obtain ⟨p',here,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨p',mp,rfl⟩ := List.mem_map.mp here
    rcases h.cases mp mq with ⟨_,rfl⟩ | ⟨e,me,_,_,_,rfl⟩
    · dsimp only at id ⊢
      rw [stored_id] at id ⊢
      obtain ⟨real,fr,table⟩ := tables.known p' mp file sec p n' lt id place_ map_
      have some_ : cutOf s m p' ≠ [] := by
        unfold cutOf
        rw [dite_eq_left ⟨fr,table⟩]
        exact fun none_ => (Classical.choose_spec (⟨fr,table⟩ : ∃ fr, MergeTable s m p' fr)).some_ (List.map_eq_nil_iff.mp none_)
      have same : Named.stored ids p' = p' := by
        have pos : 0 < p'.size := by
          obtain ⟨f,mf⟩ := List.exists_mem_of_ne_nil _ table.some_
          have := table.tiles.mem _ (List.mem_map_of_mem mf)
          omega
        have able := table_eligible table pos
        simp only [Sharing.eligible,Bool.and_eq_true,Bool.not_eq_true'] at able
        exact stored_plain ids able.1.1.1.1.1.1.1.2
      obtain ⟨e,me,_,eq⟩ := h.first_entry real same some_
      exact ⟨e,me,eq⟩
    · exact ⟨e,me,rfl⟩
  · intro e me k some_
    rw [some_] at past
    obtain ⟨_,_,_,_,_,ge,_⟩ := h.entry me
    simp only [Option.getD_some] at past
    omega
  · intro x some_
    refine .inr ?_
    intro p mp a ma
    have job := sited.runtime x some_
    have mp' : p ∈ t.job.parts ++ t.tls := List.mem_append_right _ (by simpa [Target.tls,some_] using mp)
    have input := h.input
    change Entities.Movable (oracle (Named.store x.job ids).source.input) (entriesOf s m t ids n) a ∧
      a.key.bind (oracle (Frames.Audit.cut (Named.store x.job ids) (entriesOf s m t ids n)).source.input) =
        a.key.bind (oracle (Named.store x.job ids).source.input)
    rw [job,input]
    have owner := sited.owners p mp' a ma
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro cut
      obtain ⟨e,me,own⟩ := List.any_eq_true.mp cut
      obtain ⟨q,mq,_,_,own',_⟩ := h.entry me
      have unique := h.unique
      rw [List.map_append,List.append_assoc] at unique
      exact absurd (own'.symm.trans ((beq_iff_eq.mp own).trans owner)) ((List.nodup_append.mp unique).2.2 _
        (List.mem_map_of_mem mq) _ (List.mem_append_left _ (List.mem_map_of_mem (by simpa [Target.tls,some_] using mp))))
    · cases use : a.key.bind (oracle t.job.source.input) with
      | none => rfl
      | some d =>
        simp only [Option.all_some,Bool.or_eq_true,Bool.not_eq_true']
        by_cases size : a.kind.isSize = true
        · exact .inl (.inl size)
        cases cut : Entities.divided (entriesOf s m t ids n) d.sectionId with
        | false => exact .inl (.inr rfl)
        | true =>
          refine .inr ?_
          exact h.destination mp' ma use (by simpa using size) cut
    · exact h.kept_name mp' ma
  · intro q mq cut
    obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place mq cut
    obtain ⟨file,sec,pl,n',lt,id,placed,map_,merges⟩ := x.table.here
    have eq := x.span
    have spot : Spot s m b t.job.source.input (planOf s m t ids n joined place).entries e.id
        (fr.output.val,f.out_off.val + (e.span.start - f.in_off.val)) :=
      .entry x.mem lt (x.owner.trans id) placed map_ merges x.row (by rw [← eq]; exact Nat.le_refl _)
        (by rw [← eq]; exact Nat.le_refl _)
    rw [h.place_piece joined place x,x.id]
    rw [← eq] at spot
    simpa [rowSpan] using spot
  · intro q mq cut
    obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place mq cut
    obtain ⟨⟨o,here,inside,align,access_,kind⟩,aligned,_⟩ := tables.rooms p x.real fr x.table f x.row
    have pos : 0 < max 1 p.alignment := by omega
    have div : max 1 q.alignment ∣ max 1 p.alignment := by
      rw [x.alignment,Nat.max_eq_right (Nat.gcd_pos_of_pos_left _ pos)]
      exact Nat.gcd_dvd_left ..
    refine ⟨o,?_,?_,?_,Nat.dvd_trans div align,fun _ => ⟨?_,?_⟩⟩
    · rw [h.place_piece joined place x]; exact here
    · rw [h.place_piece joined place x,x.size]; exact inside
    · rw [h.place_piece joined place x]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero aligned))
    · have mine : (seat s m t e).1 = fr.output.val := by rw [x.seat]
      by_cases plain : partPermissions p = access o.flags.val
      · have out : q.block.id ∉ (planOf s m t ids n joined place).joined := by
          intro bad
          rcases mixed_mem.mp bad with ⟨_,bad⟩ | ⟨e',me',mixed,eq⟩
          · exact Bool.eq_false_iff.mp bad (List.any_eq_true.mpr ⟨e,x.mem,by simp [x.id]⟩)
          · obtain rfl := Entities.entry_unique h.whole h.cuts h.fresh me' x.mem (eq.trans x.id)
            obtain ⟨p',mp',own,o',here',ne⟩ := mixed
            obtain rfl := h.same_part (List.mem_append_left _ mp') (List.mem_append_left _ x.real) (own.symm.trans x.owner)
            rw [mine,here] at here'
            cases here'
            exact ne plain
        have same : Named.joined ((planOf s m t ids n joined place).cut t).parts (planOf s m t ids n joined place).joined q = q := by
          unfold Named.joined
          rw [ite_eq_right (by simpa using out)]
        rw [same,← plain]
        unfold partPermissions
        rw [x.flags]
      · have other := access_.resolve_left plain
        have mem : q.block.id ∈ (planOf s m t ids n joined place).joined := by
          exact mixed_mem.mpr (.inr ⟨e,x.mem,⟨p,x.real,x.owner,o,by rw [mine]; exact here,plain⟩,x.id.symm⟩)
        have cuts := h.cut_parts joined place
        have shape {y : Part} (my : y ∈ ((planOf s m t ids n joined place).cut t).parts) : ∃ z ∈ t.job.parts, Alike y z := by
          rw [cuts] at my
          obtain ⟨_,there,my⟩ := List.mem_flatMap.mp my
          obtain ⟨z,mz,rfl⟩ := List.mem_map.mp there
          exact ⟨z,mz,((pieces_shape _ _ _).2 y my).trans (stored_alike mixes mz)⟩
        rw [← other]
        unfold partPermissions
        rw [joined_same (ps := t.job.parts) (is := [p.block.id]) (p := p) (by simp) mem ⟨x.flags,x.called,x.noted,.inl x.zero⟩ (fun z mz => ?_) (fun y my => shape my)]
        have some_ := (pieces_shape (oracle t.job.source.input) (entriesOf s m t ids n) (Named.stored ids z)).1
        obtain ⟨y,my⟩ := List.exists_mem_of_ne_nil _ some_
        exact ⟨y,by rw [cuts]; exact List.mem_flatMap.mpr ⟨_,List.mem_map_of_mem mz,my⟩,
          ((pieces_shape _ _ _).2 y my).trans (stored_alike mixes mz)⟩
    · simp [x.data,kind]
  · intro q mq cut
    obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place (List.mem_append_left _ mq) cut
    rw [h.place_piece joined place x,x.size]
    exact (tables.rooms p x.real fr x.table f x.row).pooled
  · intro j which q mq q' mq' ne cut cut'
    -- Entries hold only literals, so the code has the same ones.
    have same : ∀ q ∈ j.parts, (planOf s m t ids n joined place).divided q.block.id →
        q ∈ ((planOf s m t ids n joined place).cut t).parts := by
      rcases which with rfl | ⟨block,rfl⟩
      · exact fun q mq _ => mq
      · intro q mq cut
        obtain ⟨f,low,parts,_,_,_,_,plain⟩ := code_source (planOf s m t ids n joined place) t block k.blocks k.gc
        rw [parts] at mq
        obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mq
        dsimp only at cut
        rw [low.id] at cut
        obtain ⟨_,_,_,_,_,x⟩ := h.piece joined place (List.mem_append_left _ mr) cut
        rw [plain r.block fun a ma => (x.literal a ma).2]
        exact mr
    obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place (List.mem_append_left _ (same q mq cut)) cut
    obtain ⟨_,e',p',fr',f',x'⟩ := h.piece joined place (List.mem_append_left _ (same q' mq' cut')) cut'
    rcases h.pieces joined place x x' with clear | ⟨seats,size,bytes⟩
    · exact .inl clear
    · have places : (planOf s m t ids n joined place).place q.block.id = (planOf s m t ids n joined place).place q'.block.id := by
        rw [x.id,x'.id,h.place_entry joined place x.mem,h.place_entry joined place x'.mem,seats]
      refine .inr ⟨by rw [places],?_⟩
      unfold Sharing.sharedAt
      dsimp only
      rw [Bool.or_eq_true]
      exact .inr (decide_eq_true ⟨by rw [places],by rw [places],size,x.able,x'.able,bytes⟩)
  · intro q mq q' mq' ne cut cut' free free'
    obtain ⟨_,e,p,fr,f,x⟩ := h.piece joined place (List.mem_append_left _ mq) cut
    obtain ⟨_,e',p',fr',f',x'⟩ := h.piece joined place (List.mem_append_left _ mq') cut'
    rcases h.pieces joined place x x' with clear | ⟨seats,_⟩
    · exact clear
    · have one := h.no_alias joined place x free
      have two := h.no_alias joined place x' free'
      rw [seats] at one
      rw [one] at two
      cases two
      exact absurd (x.id.trans x'.id.symm) ne
  · intro block j which
    have names := h.distinct_ids joined place
    rw [← blank_id] at names
    have each := fun q mq => h.meant joined place (q := q) mq
    simp only [← blank_id] at each
    simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl | rfl
    · obtain ⟨f,low,_,blocks,gc,input,excluded,_⟩ := code_source (planOf s m t ids n joined place) t block k.blocks k.gc
      rw [input]
      exact source_covers low blocks gc input (fun q mq => belongs_ q (List.mem_append_left _ mq) _ input excluded) names
        fun q mq => each q (List.mem_append_left _ mq)
    · unfold Plan.whole
      split
      · exact source_covers relowers_id k.blocks k.gc rfl (fun q mq => belongs_ q (List.mem_append_left _ mq) _ rfl rfl) names
          fun q mq => each q (List.mem_append_left _ mq)
      · exact source_covers (ps := (planOf s m t ids n joined place).parts t) (relowers_tls _ _) rfl rfl rfl
          (fun q mq => belongs_ q mq _ rfl rfl) names each

/-- Stage 84. The tables of merged sections give a plan for each target. -/
theorem merged_of_tables (sited : Sited t) (tables : MergeTables s m t) (scanned : Scanned t) (b : Binding σ)
    (mixes : Mixes t ids) (joined : List Nat) (place : Nat → Nat × Nat) : ∃ g : Plan, g.stored = ids ∧
      (∀ id, ¬g.divided id → g.place id = place id ∧ (id ∈ g.joined ↔ id ∈ joined)) ∧ Merged s m b t g ∧
        Seated s m t g := by
  obtain ⟨n,h,same,merged⟩ := planned_entries (ids := ids) sited tables scanned b mixes joined place
  exact ⟨planOf s m t ids n joined place,rfl,same,merged,h.seated joined place⟩

#print axioms merged_of_tables
end Build

end BaldStage
