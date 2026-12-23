import LinkReferenceEntityLink

/-! Any set of mergeable sections can be divided, whichever sections the
linker chooses, if their entries lie end to end and no address points past
the end. This also builds the numbers of the new entries. -/
namespace LinkReference.Entities
open LinkObjects LinkPlan LinkResolve
set_option maxHeartbeats 400000

/-- The spans follow each other from one offset to another. -/
def Tiles : Nat → List Span → Nat → Prop
  | a, [], b => a = b
  | a, s :: ss, b => s.start = a ∧ s.start < s.stop ∧ Tiles s.stop ss b

theorem Tiles.le {ss : List Span} : ∀ {a b}, Tiles a ss b → a ≤ b := by
  induction ss with
  | nil => exact fun h => Nat.le_of_eq h
  | cons s ss ih => exact fun ⟨h,lt,rest⟩ => by have := ih rest; omega

theorem Tiles.mem {ss : List Span} : ∀ {a b}, Tiles a ss b → ∀ s ∈ ss, a ≤ s.start ∧ s.start < s.stop ∧ s.stop ≤ b := by
  induction ss with
  | nil => exact fun _ _ m => nomatch m
  | cons x ss ih =>
    rintro a b ⟨h,lt,rest⟩ s m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨by omega,lt,rest.le⟩
    · have := ih rest s m
      omega

theorem Tiles.find {ss : List Span} : ∀ {a b}, Tiles a ss b → ∀ n, a ≤ n → n < b → ∃ s ∈ ss, s.has n = true := by
  induction ss with
  | nil => exact fun h n lo hi => by simp only [Tiles] at h; omega
  | cons x ss ih =>
    rintro a b ⟨h,lt,rest⟩ n lo hi
    by_cases here : n < x.stop
    · exact ⟨x,by simp,by simp [Span.has]; omega⟩
    · obtain ⟨s,m,has⟩ := ih rest n (by omega) hi
      exact ⟨s,List.mem_cons_of_mem _ m,has⟩

theorem Tiles.last {ss : List Span} : ∀ {a b}, Tiles a ss b → a < b → ∃ s ∈ ss, s.stop = b := by
  induction ss with
  | nil => exact fun h lt => by simp only [Tiles] at h; omega
  | cons x ss ih =>
    rintro a b ⟨h,lt,rest⟩ _
    by_cases done : x.stop < b
    · obtain ⟨s,m,e⟩ := ih rest done
      exact ⟨s,List.mem_cons_of_mem _ m,e⟩
    · have := rest.le
      exact ⟨x,by simp,by omega⟩

/-- Taking the list apart at the spans and joining it again changes nothing. -/
theorem Tiles.join {α : Type} (xs : List α) {ss : List Span} : ∀ {a b}, Tiles a ss b →
    (ss.flatMap fun s => (xs.drop s.start).take s.length) = (xs.drop a).take (b-a) := by
  induction ss with
  | nil => exact fun h => by simp only [Tiles] at h; simp [h]
  | cons x ss ih =>
    rintro a b ⟨rfl,lt,rest⟩
    have le := rest.le
    rw [List.flatMap_cons,ih rest,Span.length,show b - x.start = (x.stop - x.start) + (b - x.stop) by omega,
      List.take_add,List.drop_drop,show x.start + (x.stop - x.start) = x.stop by omega]

theorem pair_cases {α : Type} {R : α → α → Prop} {xs : List α} (h : xs.Pairwise R) {a b : α} (ma : a ∈ xs)
    (mb : b ∈ xs) : a = b ∨ R a b ∨ R b a := by
  induction h with
  | nil => cases ma
  | cons head _ ih =>
    rcases List.mem_cons.mp ma with rfl | here <;> rcases List.mem_cons.mp mb with rfl | there
    · exact .inl rfl
    · exact .inr (.inl (head b there))
    · exact .inr (.inr (head a here))
    · exact ih here there

/-- What the parser and the garbage collector establish about a job. -/
structure Whole (j : Job) : Prop where
  blocks : j.parts.map Part.block = kept j.source (oracle j.source.input)
  ids : (j.parts.map (·.block.id) ++ j.absoluteIds).Nodup
  owners : ∀ p ∈ j.parts, ∀ a ∈ p.block.sites, a.owner = p.block.id

/-- How the linker divides each part. A part that stays whole has no spans. -/
structure Cuts (j : Job) (cut : Part → List Span) : Prop where
  tiles : ∀ p ∈ j.parts, cut p ≠ [] → Tiles 0 (cut p) p.size
  units : ∀ p ∈ j.parts, ∀ s ∈ cut p, UnitSpan p s
  bytes : ∀ p ∈ j.parts, cut p ≠ [] → p.block.sites.map Site.offset = List.range p.size
  /-- No address points past the end of a divided part. -/
  targets : ∀ a ∈ sites j.source (oracle j.source.input), ∀ d, a.key.bind (oracle j.source.input) = some d →
    a.kind.isSize = false → ∀ p ∈ j.parts, p.block.id = d.sectionId → cut p ≠ [] →
      ∃ n ≤ p.size, offset a d = some n

/-- Numbers that no section and no symbol has. -/
structure Fresh (j : Job) (n : Nat) : Prop where
  parts : ∀ p ∈ j.parts, p.block.id < n
  absolute : ∀ id ∈ j.absoluteIds, id < n
  gone : ∀ id ∈ discarded j.source.input, id < n
  defs : ∀ d ∈ (select j.source.input).flatMap Object.defs, d.key < n
  keys : ∀ a ∈ sites j.source (oracle j.source.input), ∀ k, a.key = some k → k < n

def cuts (j : Job) (cut : Part → List Span) : List (Nat × Span) :=
  j.parts.flatMap fun p => (cut p).map (p.block.id,·)

def number (n : Nat) (cs : List (Nat × Span)) : List Entry :=
  (cs.zipIdx n).map fun c => ⟨c.1.1,c.1.2,c.2⟩

theorem number_mem {cs : List (Nat × Span)} {n e} (m : e ∈ number n cs) : (e.owner,e.span) ∈ cs ∧ n ≤ e.serial := by
  obtain ⟨⟨⟨id,s⟩,i⟩,m',rfl⟩ := List.mem_map.mp m
  have := List.mem_zipIdx m'
  exact ⟨this.2.2 ▸ List.getElem_mem _,this.1⟩

theorem number_map (n : Nat) (cs : List (Nat × Span)) : (number n cs).map (fun e => (e.owner,e.span)) = cs := by
  unfold number
  rw [List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst n cs]
  rfl

theorem number_serials (n : Nat) (cs : List (Nat × Span)) : (number n cs).Pairwise (·.serial < ·.serial) := by
  have h : ((cs.zipIdx n).map Prod.snd).Pairwise (· < ·) := by
    rw [List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  rw [List.pairwise_map] at h
  exact List.pairwise_map.mpr h

/-- The spans of one part, in order. -/
theorem number_owner {j : Job} {cut : Part → List Span} (whole : Whole j) {p : Part} (m : p ∈ j.parts) (n : Nat) :
    ((number n (cuts j cut)).filter (·.owner == p.block.id)).map Entry.span = cut p := by
  have step : ((number n (cuts j cut)).filter (·.owner == p.block.id)).map Entry.span =
      ((cuts j cut).filter (·.1 == p.block.id)).map Prod.snd := by
    conv => rhs; rw [← number_map n (cuts j cut),List.filter_map,List.map_map]
    rfl
  rw [step]
  have ids : (j.parts.map (·.block.id)).Nodup := (List.nodup_append.mp whole.ids).1
  unfold cuts
  clear step whole
  generalize j.parts = ps at m ids
  induction ps with
  | nil => cases m
  | cons q ps ih =>
    obtain ⟨no,ids⟩ := List.nodup_cons.mp ids
    rw [List.flatMap_cons,List.filter_append,List.map_append]
    have rest (absent : p.block.id ∉ ps.map (·.block.id)) :
        ((ps.flatMap fun p => (cut p).map (p.block.id,·)).filter (·.1 == p.block.id)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro c mc
      obtain ⟨r,mr,mc⟩ := List.mem_flatMap.mp mc
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp mc
      exact fun eq => absent (List.mem_map.mpr ⟨r,mr,beq_iff_eq.mp eq⟩)
    rcases List.mem_cons.mp m with rfl | m
    · rw [rest no,List.map_nil,List.append_nil,List.filter_map,List.map_map]
      simp [Function.comp_def]
    · have ne : q.block.id ≠ p.block.id := fun eq => no (List.mem_map.mpr ⟨p,m,eq.symm⟩)
      rw [ih m ids,List.filter_map]
      simp [Function.comp_def,ne]

/-! ## Looking up names after the division -/


theorem lower_select (j : Job) (es : List Entry) : select (lower j es).source.input =
    select j.source.input ++ [⟨[],es.map Entry.defn,[],none,[],[],[],[],{}⟩] := rfl

theorem lower_discarded (j : Job) (es : List Entry) :
    discarded (lower j es).source.input = discarded j.source.input := by
  unfold discarded
  rw [lower_select]
  congr 1
  have claims : LinkOnceEntry.claims (select j.source.input ++ [⟨[],es.map Entry.defn,[],none,[],[],[],[],{}⟩]) =
      LinkOnceEntry.claims (select j.source.input) := by
    funext x
    unfold LinkOnceEntry.claims LinkOnceEntry.shared
    dsimp only
    rw [List.flatMap_append,List.find?_append]
    simp
  unfold competing
  rw [claims,List.flatMap_append]
  simp

theorem normalize_append {ds : List Defn} {es : List Defn} (plain : ∀ e ∈ es, e.common = none)
    (apart : ∀ e ∈ es, ∀ d ∈ ds, d.key ≠ e.key) :
    normalizeDefs (ds ++ es) = ordinaryDefs ds ++ es ++ (allocations ds).map Common.defn := by
  have ordinary : ordinaryDefs (ds ++ es) = ordinaryDefs ds ++ es := by
    unfold ordinaryDefs
    rw [List.filter_append]
    congr 1
    exact List.filter_eq_self.mpr fun e m => by simp [plain e m]
  have none_ : (es.filterMap fun d => d.common.map (d.key, ·)) = [] :=
    List.filterMap_eq_nil_iff.mpr fun e m => by simp [plain e m]
  unfold normalizeDefs
  rw [ordinary]
  congr 2
  unfold allocations
  dsimp only
  rw [ordinary,List.filterMap_append,none_,List.append_nil]
  have same (c : Nat × List Nat) : aggregate (ds ++ es) c.1 c.2 = aggregate ds c.1 c.2 := by
    have : requests (ds ++ es) c.1 = requests ds c.1 := by
      unfold requests
      rw [List.filter_append,(List.filter_eq_nil_iff (l := es)).mpr (fun e m => by simp [plain e m]),List.append_nil]
    unfold aggregate
    rw [this]
  simp only [same]
  congr 1
  apply List.filter_congr
  intro c m
  obtain ⟨d,md,eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp m)
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp eq
  dsimp only
  rw [List.any_append,(List.any_eq_false (l := es)).mpr fun e me => by simp [Ne.symm (apart e me d md)],Bool.or_false]

theorem allocated_key {ds : List Defn} {d : Defn} (m : d ∈ (allocations ds).map Common.defn) : ∃ x ∈ ds, x.key = d.key := by
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  obtain ⟨⟨k,name⟩,mk,rfl⟩ := List.mem_map.mp mc
  obtain ⟨x,mx,eq⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp (List.mem_filter.mp mk).1)
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨x,mx,congrArg Prod.fst eq⟩

/-- The names of a divided job: those of the job, and one for each entry. -/
structure Added (j : Job) (es : List Entry) : Prop where
  gone : ∀ e ∈ es, e.id ∉ discarded j.source.input
  keys : ∀ e ∈ es, ∀ d ∈ (select j.source.input).flatMap Object.defs, d.key < e.key
  serials : es.Pairwise (·.serial < ·.serial)

theorem Added.surviving {j : Job} {es : List Entry} (ok : Added j es) : surviving (lower j es).source.input =
    ordinaryDefs (unmasked j.source.input) ++ es.map Entry.defn ++ (allocations (unmasked j.source.input)).map Common.defn := by
  have split : unmasked (lower j es).source.input = unmasked j.source.input ++ es.map Entry.defn := by
    unfold unmasked
    rw [lower_discarded,lower_select,List.flatMap_append,List.filter_append]
    congr 1
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    apply List.filter_eq_self.mpr
    intro d m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    simpa [Entry.defn] using ok.gone e me
  unfold LinkResolve.surviving
  rw [split]
  apply normalize_append
  · intro d m
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
    rfl
  · intro d m x mx
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    exact Nat.ne_of_lt (ok.keys e me x (List.mem_filter.mp mx).1)

theorem Added.old_candidates {j : Job} {es : List Entry} (ok : Added j es) {k : Nat} (other : ∀ e ∈ es, e.key ≠ k) :
    candidates (lower j es).source.input k = candidates j.source.input k := by
  unfold candidates
  rw [ok.surviving]
  unfold LinkResolve.surviving normalizeDefs
  rw [List.filter_append,List.filter_append,List.filter_append,
    (List.filter_eq_nil_iff (l := es.map Entry.defn)).mpr,List.append_nil]
  intro d m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
  simpa [Entry.defn] using other e me

theorem Added.old {j : Job} {es : List Entry} (ok : Added j es) {k : Nat} (other : ∀ e ∈ es, e.key ≠ k) :
    oracle (lower j es).source.input k = oracle j.source.input k := by
  unfold oracle
  rw [ok.old_candidates other]

theorem filter_single {α : Type} {p : α → Bool} {xs : List α} {x : α} (m : x ∈ xs) (yes : p x = true)
    (apart : xs.Pairwise fun a b => p a = true → p b = false) : xs.filter p = [x] := by
  induction xs with
  | nil => cases m
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp m with rfl | m
    · rw [List.filter_cons,ite_eq_left yes,List.filter_eq_nil_iff.mpr fun z mz => by simp [head z mz yes]]
    · have no : p y = false := by
        cases h : p y with
        | false => rfl
        | true => rw [head x m h] at yes; cases yes
      rw [List.filter_cons,no]
      exact ih m tail

theorem Added.new_candidates {j : Job} {es : List Entry} (ok : Added j es) {e : Entry} (m : e ∈ es) :
    candidates (lower j es).source.input e.key = [e.defn] := by
  unfold candidates
  rw [ok.surviving,List.filter_append,List.filter_append,
    (List.filter_eq_nil_iff (l := ordinaryDefs (unmasked j.source.input))).mpr,
    (List.filter_eq_nil_iff (l := (allocations (unmasked j.source.input)).map Common.defn)).mpr,
    List.nil_append,List.append_nil]
  · apply filter_single (List.mem_map_of_mem m) (by simp [Entry.defn])
    rw [List.pairwise_map]
    exact ok.serials.imp fun {a b} lt => by simp only [Entry.defn,Entry.key,beq_iff_eq,beq_eq_false_iff_ne]; omega
  · intro d md
    obtain ⟨x,mx,eq⟩ := allocated_key md
    have := ok.keys e m x (List.mem_filter.mp mx).1
    simp only [beq_iff_eq]
    omega
  · intro d md
    have := ok.keys e m d (List.mem_filter.mp (List.mem_filter.mp md).1).1
    simp only [beq_iff_eq]
    omega

theorem Added.new {j : Job} {es : List Entry} (ok : Added j es) {e : Entry} (m : e ∈ es) :
    oracle (lower j es).source.input e.key = some e.defn := by
  unfold oracle
  rw [ok.new_candidates m]
  rfl

/-! ## The divided job -/

section Divided
variable {j : Job} {cut : Part → List Span} {n : Nat}

theorem entry_of {e : Entry} (m : e ∈ number n (cuts j cut)) :
    ∃ p ∈ j.parts, e.owner = p.block.id ∧ e.span ∈ cut p ∧ n ≤ e.serial := by
  obtain ⟨m,ge⟩ := number_mem m
  obtain ⟨p,mp,ms⟩ := List.mem_flatMap.mp m
  obtain ⟨s,ms,eq⟩ := List.mem_map.mp ms
  obtain ⟨own,span⟩ := Prod.mk.inj eq
  exact ⟨p,mp,own.symm,span ▸ ms,ge⟩

theorem present (whole : Whole j) {p : Part} (m : p ∈ j.parts) :
    p.block.object ∈ select j.source.input ∧ p.block.id ∉ discarded j.source.input := by
  have := whole.blocks ▸ List.mem_map_of_mem (f := Part.block) m
  have := (List.mem_filter.mp (List.mem_filter.mp this).1).2
  simp only [belongs,decide_eq_true_eq] at this
  exact ⟨this.1,this.2.1⟩

theorem added (whole : Whole j) (fresh : Fresh j n) : Added j (number n (cuts j cut)) where
  gone e m := by
    obtain ⟨p,mp,own,_,ge⟩ := entry_of m
    unfold Entry.id
    split
    · exact own ▸ (present whole mp).2
    · exact fun bad => by have := fresh.gone _ bad; omega
  keys e m d md := by
    obtain ⟨_,_,_,_,ge⟩ := entry_of m
    have := fresh.defs d md
    unfold Entry.key
    omega
  serials := number_serials ..

theorem key_other {k : Nat} (small : k < n) : ∀ e ∈ number n (cuts j cut), e.key ≠ k := by
  intro e m
  obtain ⟨_,_,_,_,ge⟩ := entry_of m
  unfold Entry.key
  omega

theorem part_of (whole : Whole j) {p q : Part} (mp : p ∈ j.parts) (mq : q ∈ j.parts) (same : p.block.id = q.block.id) :
    p = q := by
  have ids : j.parts.Pairwise fun p q => p.block.id ≠ q.block.id :=
    List.pairwise_map.mp (List.nodup_append.mp whole.ids).1
  rcases pair_cases ids mp mq with eq | ne | ne
  · exact eq
  · exact absurd same ne
  · exact absurd same.symm ne

/-- The entries of a divided part, found by the offset in it. -/
theorem located (whole : Whole j) (ok : Cuts j cut) {p : Part} (m : p ∈ j.parts) (some_ : cut p ≠ []) {k : Nat}
    (inside : k < p.size) : ∃ e, find (number n (cuts j cut)) p.block.id k = some e ∧ e ∈ number n (cuts j cut) ∧
      e.owner = p.block.id ∧ e.span ∈ cut p ∧ e.span.start ≤ k ∧ k < e.span.stop := by
  obtain ⟨s,ms,has⟩ := (ok.tiles p m some_).find k (Nat.zero_le _) inside
  rw [← number_owner (cut := cut) whole m n] at ms
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp ms
  obtain ⟨me,own⟩ := List.mem_filter.mp me
  have found : (find (number n (cuts j cut)) p.block.id k).isSome :=
    List.find?_isSome.mpr ⟨e,me,by simp [has]; simpa using own⟩
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp found
  have hit := List.find?_some eq
  simp only [Bool.and_eq_true,beq_iff_eq,Span.has,decide_eq_true_eq] at hit
  have mx := List.mem_of_find?_eq_some eq
  obtain ⟨q,mq,owner,span,_⟩ := entry_of mx
  obtain rfl := part_of whole mq m (owner.symm.trans hit.1)
  exact ⟨x,eq,mx,hit.1,span,hit.2⟩

theorem divided_iff (whole : Whole j) {p : Part} (m : p ∈ j.parts) :
    divided (number n (cuts j cut)) p.block.id = true ↔ cut p ≠ [] := by
  rw [← number_owner (cut := cut) whole m n]
  simp [divided,List.filter_eq_nil_iff]

/-- The parts of one part, when it is divided and when it is not. -/
theorem parts_sites (whole : Whole j) (ok : Cuts j cut) {p : Part} (m : p ∈ j.parts) (r : Resolve) :
    (parts r (number n (cuts j cut)) p).flatMap (·.block.sites) = p.block.sites.map (move r (number n (cuts j cut))) := by
  have spans := number_owner (cut := cut) whole m n
  unfold parts
  dsimp only
  split
  · simp
  · rename_i some_
    have some_ : cut p ≠ [] := by
      intro none_
      rw [none_,List.map_eq_nil_iff] at spans
      exact some_ (by simp [spans])
    have size : p.block.sites.length = p.size := by
      have := congrArg List.length (ok.bytes p m some_)
      simpa using this
    have tiles := (ok.tiles p m some_).join (p.block.sites.map (move r (number n (cuts j cut))))
    rw [← spans,List.flatMap_map] at tiles
    rw [List.flatMap_map]
    refine tiles.trans ?_
    rw [List.drop_zero,Nat.sub_zero,← size]
    exact List.take_of_length_le (by simp)

theorem ids_mem {r : Resolve} {es : List Entry} {p q : Part} (m : q ∈ parts r es p) :
    q.block.id = p.block.id ∨ ∃ e ∈ es, e.owner = p.block.id ∧ q.block.id = e.id := by
  unfold parts at m
  dsimp only at m
  split at m
  · obtain rfl := List.mem_singleton.mp m
    exact .inl rfl
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    obtain ⟨me,own⟩ := List.mem_filter.mp me
    exact .inr ⟨e,me,beq_iff_eq.mp own,rfl⟩

theorem lower_kept (whole : Whole j) (fresh : Fresh j n) (r : Resolve) :
    let q := lower j (number n (cuts j cut))
    kept q.source r = q.parts.map Part.block := by
  dsimp only
  have all : ∀ b ∈ (lower j (number n (cuts j cut))).source.blocks, belongs (lower j (number n (cuts j cut))).source b = true := by
    intro b m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,mp,mq⟩ := List.mem_flatMap.mp mq
    obtain ⟨object,here⟩ := present whole mp
    have same : q.block.object = p.block.object := by
      unfold parts at mq
      dsimp only at mq
      split at mq
      · obtain rfl := List.mem_singleton.mp mq
        rfl
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp mq
        rfl
    simp only [belongs,decide_eq_true_eq]
    refine ⟨?_,?_,List.not_mem_nil⟩
    · rw [lower_select,same]
      exact List.mem_append_left _ object
    · rw [lower_discarded]
      rcases ids_mem mq with eq | ⟨e,me,_,eq⟩
      · exact eq ▸ here
      · exact eq ▸ (added whole fresh).gone e me
  unfold kept selected
  rw [List.filter_eq_self.mpr all]
  exact List.filter_eq_self.mpr fun b _ => by simp [reachable,lower]

private theorem Tiles.ordered {ss : List Span} : ∀ {a b}, Tiles a ss b → ss.Pairwise (·.start < ·.start) := by
  induction ss with
  | nil => exact fun _ => .nil
  | cons x ss ih =>
    rintro a b ⟨_,lt,rest⟩
    exact .cons (fun y my => by have := rest.mem y my; omega) (ih rest)

private theorem unique_ids (whole : Whole j) (ok : Cuts j cut) (fresh : Fresh j n) (r : Resolve) :
    ((j.parts.flatMap (parts r (number n (cuts j cut)))).map (·.block.id) ++ j.absoluteIds).Nodup := by
  obtain ⟨old,absolute,apart⟩ := List.nodup_append.mp whole.ids
  have serials := number_serials n (cuts j cut)
  have kind {p q : Part} (mp : p ∈ j.parts) (m : q ∈ parts r (number n (cuts j cut)) p) :
      q.block.id = p.block.id ∨ ∃ e ∈ number n (cuts j cut), e.owner = p.block.id ∧ q.block.id = e.serial ∧ n ≤ e.serial := by
    rcases ids_mem m with eq | ⟨e,me,own,eq⟩
    · exact .inl eq
    · obtain ⟨_,_,_,_,ge⟩ := entry_of me
      unfold Entry.id at eq
      split at eq
      · exact .inl (eq.trans own)
      · exact .inr ⟨e,me,own,eq,ge⟩
  refine List.nodup_append.mpr ⟨?_,absolute,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_flatMap]
    constructor
    · intro p mp
      unfold parts
      dsimp only
      split
      · simp
      · rw [List.pairwise_map]
        rename_i some_
        have low := fresh.parts p mp
        have order : (((number n (cuts j cut)).filter (·.owner == p.block.id)).map Entry.span).Pairwise (·.start < ·.start) := by
          rw [number_owner whole mp n]
          by_cases none_ : cut p = []
          · rw [none_]
            exact .nil
          · exact (ok.tiles p mp none_).ordered
        refine ((List.pairwise_map.mp order).and (serials.filter _)).imp_of_mem ?_
        intro a b ma mb ⟨starts,lt⟩
        obtain ⟨ma,own⟩ := List.mem_filter.mp ma
        obtain ⟨_,_,_,_,ge⟩ := entry_of (List.mem_filter.mp mb).1
        have own := beq_iff_eq.mp own
        change a.id ≠ b.id
        unfold Entry.id
        have later : (b.span.start == 0) = false := by simp; omega
        rw [later]
        split <;> simp <;> omega
    · refine (List.pairwise_map.mp old).imp_of_mem ?_
      intro p q mp mq ne x mx y my
      have low := fresh.parts p mp
      have low' := fresh.parts q mq
      rcases kind mp mx with eq | ⟨e,me,own,eq,ge⟩ <;> rcases kind mq my with eq' | ⟨e',me',own',eq',ge'⟩
      · rwa [eq,eq']
      · omega
      · omega
      · rcases pair_cases serials me me' with same | lt | lt
        · exact absurd (own.symm.trans ((congrArg Entry.owner same).trans own')) ne
        · omega
        · omega
  · intro x mx y my
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mx
    obtain ⟨p,mp,mq⟩ := List.mem_flatMap.mp mq
    rcases kind mp mq with eq | ⟨e,_,_,eq,ge⟩
    · exact eq ▸ apart _ (List.mem_map_of_mem mp) y my
    · have := fresh.absolute y my
      omega

private theorem next_nothing (mode : ArchiveMode) (pool : List Object) : next mode [] pool = none := by
  simp [next,choose,demands]

theorem select_head (i : Input) : (select i).head? = i.regular.head? := by
  have go (mode : ArchiveMode) : ∀ n live pool, (drain mode n live pool).head? = live.head? := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro live pool
      rw [drain]
      split
      · rfl
      · rename_i o found
        rw [ih]
        cases live with
        | nil => rw [next_nothing] at found; cases found
        | cons x xs => rfl
  exact go ..

theorem lower_absolute (whole : Whole j) : (lower j (number n (cuts j cut))).absoluteIds = j.absoluteIds := by
  have first : ((lower j (number n (cuts j cut))).source.input.regular.head?.any fun o => o.defs.any (·.sectionId == 0)) =
      (j.source.input.regular.head?.any fun o => o.defs.any (·.sectionId == 0)) := by
    rw [← select_head j.source.input]
    change ((select j.source.input ++ [_]).head?.any _) = _
    cases h : select j.source.input with
    | cons o os => rfl
    | nil =>
      have none_ : number n (cuts j cut) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e m
        obtain ⟨p,mp,_⟩ := entry_of m
        have := (present whole mp).1
        rw [h] at this
        cases this
      rw [none_]
      rfl
  unfold Job.absoluteIds Job.assignmentIds
  rw [first]
  rfl

/-- The entries of any suitable parts describe the same program. -/
theorem divides_cuts (whole : Whole j) (ok : Cuts j cut) (fresh : Fresh j n) :
    Divides j (number n (cuts j cut)) := by
  have names := added (cut := cut) whole fresh
  have keep (a : Site) (m : a ∈ sites j.source (oracle j.source.input)) :
      a.key.bind (oracle (lower j (number n (cuts j cut))).source.input) = a.key.bind (oracle j.source.input) := by
    cases h : a.key with
    | none => rfl
    | some k => exact names.old (key_other (fresh.keys a m k h))
  refine ⟨lower_absolute whole ▸ unique_ids whole ok fresh (oracle j.source.input),?_,?_,?_,?_⟩
  · intro e m
    obtain ⟨p,mp,own,span,_⟩ := entry_of m
    exact ⟨names.new m,p,mp,own,ok.units p mp _ span⟩
  · exact fun d m => names.old (key_other (fresh.defs d m))
  · intro a m
    refine ⟨⟨?_,?_⟩,keep a m⟩
    · intro cut_
      have m' := m
      unfold sites at m'
      rw [← whole.blocks,List.flatMap_map] at m'
      obtain ⟨p,mp,ma⟩ := List.mem_flatMap.mp m'
      have own := whole.owners p mp a ma
      rw [own] at cut_
      have some_ := (divided_iff whole mp).mp cut_
      obtain ⟨s,ms⟩ := List.exists_mem_of_ne_nil _ some_
      have unit := (ok.units p mp s ms).1
      simp only [Sharing.eligible,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at unit
      obtain ⟨kind,key⟩ := unit.1.1.2 a ma
      have off : a.offset < p.size := by
        have := ok.bytes p mp some_ ▸ List.mem_map_of_mem (f := Site.offset) ma
        exact List.mem_range.mp this
      obtain ⟨e,found,_⟩ := located (n := n) whole ok mp some_ off
      exact ⟨kind,key,own ▸ found ▸ rfl⟩
    · cases h : a.key.bind (oracle j.source.input) with
      | none => rfl
      | some d =>
        simp only [Option.all_some,Bool.or_eq_true,Bool.not_eq_true']
        by_cases size : a.kind.isSize = true
        · exact .inl (.inl size)
        have size : a.kind.isSize = false := by simpa using size
        cases cut_ : divided (number n (cuts j cut)) d.sectionId with
        | false => exact .inl (.inr rfl)
        | true =>
          refine .inr ?_
          obtain ⟨e,me,own⟩ := List.any_eq_true.mp cut_
          obtain ⟨p,mp,own',span,_⟩ := entry_of me
          have same : p.block.id = d.sectionId := own'.symm.trans (beq_iff_eq.mp own)
          have some_ := List.ne_nil_of_mem span
          obtain ⟨k,le,off⟩ := ok.targets a m d h size p mp same some_
          have tiles := ok.tiles p mp some_
          unfold destination
          rw [off]
          simp only [size,Bool.not_false,guard,ite_true,pure_bind,Option.bind_eq_bind,Option.bind_some,Option.isSome_or,Bool.or_eq_true]
          by_cases lt : k < p.size
          · obtain ⟨e,found,_⟩ := located (n := n) whole ok mp some_ lt
            exact .inl (same ▸ found ▸ rfl)
          · obtain rfl : k = p.size := by omega
            have pos : 0 < p.size := by
              have := tiles.mem _ span
              omega
            obtain ⟨s,ms,stop⟩ := tiles.last pos
            rw [← number_owner (cut := cut) whole mp n] at ms
            obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ms
            obtain ⟨mx,ox⟩ := List.mem_filter.mp mx
            exact .inr (List.find?_isSome.mpr ⟨x,mx,by simp [stop,← same]; simpa using ox⟩)
  · unfold sites
    rw [lower_kept whole fresh,← whole.blocks]
    simp only [lower,List.flatMap_map,List.map_flatMap,List.flatMap_assoc]
    rw [List.flatMap_def,List.flatMap_def]
    congr 1
    exact List.map_congr_left fun p m => parts_sites whole ok m _

theorem entry_unique (whole : Whole j) (ok : Cuts j cut) (fresh : Fresh j n) {a b : Entry}
    (ma : a ∈ number n (cuts j cut)) (mb : b ∈ number n (cuts j cut)) (same : a.id = b.id) : a = b := by
  obtain ⟨p,mp,own,span,ge⟩ := entry_of ma
  obtain ⟨q,mq,own',span',ge'⟩ := entry_of mb
  have low := fresh.parts p mp
  have low' := fresh.parts q mq
  have serials := number_serials n (cuts j cut)
  have equal (eq : a.serial = b.serial) : a = b := by
    rcases pair_cases serials ma mb with h | h | h
    · exact h
    · omega
    · omega
  unfold Entry.id at same
  split at same <;> split at same
  · rename_i za zb
    obtain rfl := part_of whole mp mq (own.symm.trans (same.trans own'))
    have order : (((number n (cuts j cut)).filter (·.owner == p.block.id)).map Entry.span).Pairwise (·.start < ·.start) := by
      rw [number_owner whole mp n]
      exact (ok.tiles p mp (List.ne_nil_of_mem span)).ordered
    simp only [beq_iff_eq] at za zb
    rcases pair_cases (List.pairwise_map.mp order) (List.mem_filter.mpr ⟨ma,by simp [own]⟩)
      (List.mem_filter.mpr ⟨mb,by simp [own']⟩) with h | h | h
    · exact h
    · omega
    · omega
  · omega
  · omega
  · exact equal same

private theorem Tiles.apart {ss : List Span} : ∀ {a b}, Tiles a ss b → ss.Pairwise (·.stop ≤ ·.start) := by
  induction ss with
  | nil => exact fun _ => .nil
  | cons x ss ih =>
    rintro a b ⟨_,lt,rest⟩
    exact .cons (fun y my => (rest.mem y my).1) (ih rest)

theorem find_entry (whole : Whole j) (ok : Cuts j cut) {p : Part} (mp : p ∈ j.parts) {e : Entry}
    (me : e ∈ number n (cuts j cut)) (own : e.owner = p.block.id) {k : Nat} (lo : e.span.start ≤ k) (hi : k < e.span.stop) :
    find (number n (cuts j cut)) p.block.id k = some e := by
  obtain ⟨q,mq,own',span,_⟩ := entry_of me
  obtain rfl := part_of whole mp mq (own.symm.trans own')
  have some_ := List.ne_nil_of_mem span
  have tiles := ok.tiles p mp some_
  have inside := tiles.mem _ span
  obtain ⟨x,found,mx,ox,_,lx,hx⟩ := located (n := n) whole ok mp some_ (k := k) (by omega)
  have apart : (((number n (cuts j cut)).filter (·.owner == p.block.id)).map Entry.span).Pairwise (·.stop ≤ ·.start) := by
    rw [number_owner whole mp n]
    exact tiles.apart
  rcases pair_cases (List.pairwise_map.mp apart) (List.mem_filter.mpr ⟨me,by simp [own]⟩)
    (List.mem_filter.mpr ⟨mx,by simp [ox]⟩) with h | h | h
  · exact h ▸ found
  · omega
  · omega

/-- The bytes of an entry are those of its section. -/
theorem entry_sites (whole : Whole j) (ok : Cuts j cut) {p : Part} (mp : p ∈ j.parts) {e : Entry}
    (me : e ∈ number n (cuts j cut)) (own : e.owner = p.block.id) (r : Resolve) :
    (e.part p (p.block.sites.map (move r (number n (cuts j cut))))).block.sites =
      ((p.block.sites.drop e.span.start).take e.span.length).map
        fun a => {a with owner := e.id, offset := a.offset - e.span.start} := by
  obtain ⟨q,mq,own',span,_⟩ := entry_of me
  obtain rfl := part_of whole mp mq (own.symm.trans own')
  have some_ := List.ne_nil_of_mem span
  have offsets := ok.bytes p mp some_
  simp only [Entry.part,← List.map_drop,← List.map_take]
  apply List.map_congr_left
  intro a ma
  have here := List.mem_of_mem_drop (List.mem_of_mem_take ma)
  have off : a.offset ∈ ((List.range p.size).drop e.span.start).take e.span.length := by
    rw [← offsets,← List.map_drop,← List.map_take]
    exact List.mem_map_of_mem ma
  obtain ⟨i,lt,eq⟩ := List.mem_iff_getElem.mp off
  simp only [List.length_take,List.length_drop,List.length_range,Span.length] at lt
  simp only [List.getElem_take,List.getElem_drop,List.getElem_range] at eq
  unfold move
  rw [whole.owners p mp a here,find_entry whole ok mp me own (by omega) (by omega)]
  rfl

/-- An entry can be pooled like its section. -/
theorem entry_eligible (whole : Whole j) (ok : Cuts j cut) {p : Part} (mp : p ∈ j.parts) {e : Entry}
    (me : e ∈ number n (cuts j cut)) (own : e.owner = p.block.id) (r : Resolve) :
    Sharing.eligible (e.part p (p.block.sites.map (move r (number n (cuts j cut))))) = true := by
  have sites_ := entry_sites whole ok mp me own r
  obtain ⟨q,mq,own',span,_⟩ := entry_of me
  obtain rfl := part_of whole mp mq (own.symm.trans own')
  obtain ⟨able,stride,lt,le,_,unit,rest⟩ := ok.units p mp _ span
  have size : p.block.sites.length = p.size := by
    simpa using congrArg List.length (ok.bytes p mp (List.ne_nil_of_mem span))
  simp only [Sharing.eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at able ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨merge,read⟩,data⟩,code⟩,_⟩,_⟩,_⟩,literal⟩,order⟩ := able.1
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨merge,read⟩,data⟩,code⟩,stride⟩,?_⟩,?_⟩,?_⟩,order⟩,?_⟩
  · simp only [Entry.part,Span.length]
    omega
  · simpa [Entry.part] using unit
  · rw [sites_]
    intro a ma
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
    exact literal x (List.mem_of_mem_drop (List.mem_of_mem_take mx))
  · by_cases plain : p.flags &&& 32 = 0
    · exact .inl (by simpa [Entry.part] using plain)
    rw [ite_eq_right plain] at rest
    refine .inr ?_
    have last := rest.2.1
    unfold zeroUnit at last
    unfold Sharing.terminated
    rw [sites_]
    have whole_ : p.stride ≤ e.span.length := Nat.le_of_dvd (by unfold Span.length; omega) (Nat.dvd_of_mod_eq_zero unit)
    simp only [Entry.part,List.all_eq_true] at last ⊢
    intro a ma
    rw [← List.map_drop] at ma
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
    apply last x
    rw [List.drop_take,List.drop_drop] at mx
    unfold Span.length at mx whole_
    rwa [show e.span.stop - e.span.start - (e.span.stop - e.span.start - p.stride) = p.stride by omega,
      show e.span.start + (e.span.stop - e.span.start - p.stride) = e.span.stop - p.stride by omega] at mx

end Divided

end LinkReference.Entities
