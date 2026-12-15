import DynVersionTypes

/-! Incremental .gnu.version_r updates. A library name is part of the key.
The table allocates new indices before pruning retired versions, and
therefore often leaves holes. We compare requirements by name, the
identity attached to each index and which versions the loader must find. -/
namespace Relr.Dynamic.Incremental

abbrev Key := NameBytes × NameBytes
abbrev Table := List (Nat × Key)

structure Demand where
  key : Key
  weak : Bool
  deriving Repr, DecidableEq

structure Revision where
  -- A bare requirement is carried as a demand with its own weak flag.
  imports : List Demand
  definitions : List NameBytes
  aliases : List (NameBytes × Version)
  reuse : Bool
  deriving Repr

def keys (t : Table) := t.map Prod.snd

def next : Table → Nat
  | [] => 2
  | (i,_) :: tail => max (i+1) (next tail)

def require (t : Table) (k : Key) : Table :=
  if k ∈ keys t then t else t ++ [(next t,k)]

def extend (t : Table) (ks : List Key) := ks.foldl require t

def update (t : Table) (ks : List Key) : Table :=
  (extend t ks).filter fun e => decide (e.2 ∈ ks)

def Valid (t : Table) : Prop :=
  (∀ e ∈ t, 2 ≤ e.1) ∧ (t.map Prod.fst).Nodup ∧ (keys t).Nodup

private theorem bound (t : Table) :
    2 ≤ next t ∧ ∀ e ∈ t, e.1 < next t := by
  induction t with
  | nil => simp [next]
  | cons x xs ih =>
    obtain ⟨i,k⟩ := x
    simp only [next, List.forall_mem_cons]
    exact ⟨by omega,by omega,fun e h => by have := ih.2 e h; omega⟩

theorem require_valid (t : Table) (ok : Valid t) (k : Key) : Valid (require t k) := by
  unfold require
  split
  · exact ok
  rename_i miss
  have free : next t ∉ t.map Prod.fst := by
    intro h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp h
    exact (Nat.ne_of_lt ((bound t).2 e he)) eq
  have add {α : Type} (xs : List α) (x : α) (nd : xs.Nodup) (absent : x ∉ xs) :
      (xs ++ [x]).Nodup := by
    exact List.perm_append_comm.nodup_iff.mpr (List.nodup_cons.mpr ⟨absent,nd⟩)
  refine ⟨?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact ok.1 e h
    · rw [List.mem_singleton.mp h]; exact (bound t).1
  · rw [List.map_append]; exact add _ _ ok.2.1 free
  · unfold keys; rw [List.map_append]; exact add _ _ ok.2.2 miss

private theorem extend_sound (t : Table) (ks : List Key) (ok : Valid t) :
    Valid (extend t ks) ∧ (∀ e ∈ t, e ∈ extend t ks) ∧
    (∀ k ∈ ks, k ∈ keys (extend t ks)) := by
  induction ks generalizing t with
  | nil => simp [extend, ok]
  | cons k ks ih =>
    obtain ⟨valid,stay,cover⟩ := ih _ (require_valid t ok k)
    have inside : k ∈ keys (require t k) := by
      unfold require
      split
      · assumption
      · simp [keys]
    refine ⟨valid,fun e he => stay e ?_,List.forall_mem_cons.mpr ⟨?_,cover⟩⟩
    · unfold require
      split <;> simp [he]
    · obtain ⟨e,h,rfl⟩ := List.mem_map.mp inside
      exact List.mem_map.mpr ⟨e,stay e h,rfl⟩

/-- Survivors keep their old index. The result has exactly the requested
keys, once each, regardless of duplicate references or prior holes. -/
theorem update_exact (t : Table) (ks : List Key) (ok : Valid t) :
    Valid (update t ks) ∧ (∀ k, k ∈ keys (update t ks) ↔ k ∈ ks) ∧
    (∀ e ∈ t, e.2 ∈ ks → e ∈ update t ks) := by
  obtain ⟨valid,stay,cover⟩ := extend_sound t ks ok
  have sub : (update t ks).Sublist (extend t ks) := List.filter_sublist _
  refine ⟨⟨fun e h => valid.1 e (sub.subset h), (sub.map _).nodup valid.2.1,
    (sub.map Prod.snd).nodup valid.2.2⟩,?_,?_⟩
  · intro k
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      exact of_decide_eq_true (List.mem_filter.mp he).2
    · intro hk
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (cover k hk)
      exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,decide_eq_true hk⟩,rfl⟩
  · exact fun e he hk => List.mem_filter.mpr ⟨stay e he,decide_eq_true hk⟩

def strong (ds : List Demand) (k : Key) : Bool :=
  ds.any fun d => d.key == k && !d.weak

def mandatory (ds : List Demand) (t : Table) : List Nat :=
  (t.filter fun e => strong ds e.2).map Prod.fst

/-- The index set computed by the strong-import pass cannot give an
unrelated version a strong requirement. -/
theorem strength (ds : List Demand) (t : Table) (ok : Valid t) (x : Nat × Key) (hx : x ∈ t) :
    x.1 ∈ mandatory ds t ↔ ∃ d ∈ ds, d.key = x.2 ∧ d.weak = false := by
  have eq : ∀ y ∈ t, y.1 = x.1 → y = x := by
    have nd := ok.2.1
    clear ok
    induction t with
    | nil => contradiction
    | cons z zs ih =>
      obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
      intro y hy e
      rcases List.mem_cons.mp hx with rfl | hx2 <;> rcases List.mem_cons.mp hy with rfl | hy2
      · rfl
      · exact False.elim (miss (List.mem_map.mpr ⟨y,hy2,e⟩))
      · exact False.elim (miss (List.mem_map.mpr ⟨x,hx2,e.symm⟩))
      · exact ih hx2 tail y hy2 e
  have selected : strong ds x.2 ↔ ∃ d ∈ ds, d.key = x.2 ∧ d.weak = false := by
    simp [strong]
  rw [← selected]
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := List.mem_map.mp h
    obtain ⟨yt,s⟩ := List.mem_filter.mp hy
    rwa [eq y yt e] at s
  · exact fun s => List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,s⟩,rfl⟩

structure Image where
  table : Table
  must : List Nat
  definitions : List NameBytes
  aliases : List (NameBytes × Version)
  deriving DecidableEq, Repr

def empty : Image := ⟨[],[],[],[]⟩

def Revision.keys (r : Revision) := r.imports.map Demand.key

def render (t : Table) (r : Revision) : Image :=
  let out := update t r.keys
  ⟨out,mandatory r.imports out,r.definitions,r.aliases⟩

def fresh := render []

/-- Include the legacy (index 2) choice in the ordered definitions.
An edit changing definition-side metadata takes the fresh branch. -/
def fast (p : Image) (r : Revision) : Bool :=
  r.reuse && p.definitions == r.definitions && p.aliases == r.aliases &&
    p.definitions.isEmpty && next (extend p.table r.keys) < 0x8000

def publish (p : Image) (r : Revision) : Image :=
  if fast p r then
    let t := update p.table r.keys
    ⟨t,mandatory r.imports t,p.definitions,p.aliases⟩
  else fresh r

def Observes (p : Image) (k : Key) (required : Bool) : Prop :=
  ∃ i, (i,k) ∈ p.table ∧ (i ∈ p.must ↔ required = true)

structure Correct (p : Image) (r : Revision) : Prop where
  valid : Valid p.table
  exact : ∀ k required, Observes p k required ↔ k ∈ r.keys ∧ required = strong r.imports k
  definitions : p.definitions = r.definitions
  aliases : p.aliases = r.aliases

theorem render_exact (t : Table) (ok : Valid t) (r : Revision) : Correct (render t r) r := by
  obtain ⟨valid,cover,_⟩ := update_exact t r.keys ok
  refine ⟨valid,?_,rfl,rfl⟩
  intro k req
  have marked (i : Nat) (h : (i,k) ∈ update t r.keys) :
      i ∈ (render t r).must ↔ strong r.imports k = true := by
    have := strength r.imports _ valid _ h
    simpa [render,strong] using this
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨(cover k).mp (List.mem_map.mpr ⟨(i,k),hi,rfl⟩),?_⟩
    exact Bool.eq_iff_iff.mpr (h.symm.trans (marked i hi))
  · rintro ⟨h,rfl⟩
    obtain ⟨⟨i,k⟩,hi,rfl⟩ := List.mem_map.mp ((cover k).mpr h)
    exact ⟨i,hi,marked i hi⟩

theorem published (p : Image) (ok : Valid p.table) (r : Revision) : Correct (publish p r) r := by
  unfold publish
  split
  · rename_i h
    simp only [fast, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.2,h.1.1.2]
    exact render_exact _ ok r
  · exact render_exact [] (by simp [Valid,keys]) r

def Equivalent (p q : Image) : Prop :=
  (∀ k required, Observes p k required ↔ Observes q k required) ∧
  p.definitions = q.definitions ∧ p.aliases = q.aliases

theorem agreement {p q : Image} {r : Revision} (a : Correct p r) (b : Correct q r) :
    Equivalent p q :=
  ⟨fun k req => (a.exact k req).trans (b.exact k req).symm,
    a.definitions.trans b.definitions.symm,a.aliases.trans b.aliases.symm⟩

/-- Compare the complete publication history pointwise, including every
prefix, even after switching between replacement and full construction. -/
def history (p : Image) : List Revision → List Image
  | [] => []
  | r :: rs => publish p r :: history (publish p r) rs

inductive Agrees : List Image → List Image → Prop where
  | nil : Agrees [] []
  | cons {p q : Image} {ps qs : List Image} :
    Equivalent p q → Agrees ps qs → Agrees (p::ps) (q::qs)

theorem history_exact (p : Image) (ok : Valid p.table) (rs : List Revision) :
    Agrees (history p rs) (rs.map fresh) := by
  induction rs generalizing p with
  | nil => exact .nil
  | cons r rs ih =>
    have out := published p ok r
    exact .cons (agreement out (render_exact [] (by simp [Valid, keys]) r)) (ih _ out.valid)

def indexOf (t : Table) (k : Key) := (t.map (fun e => (e.2,e.1))).lookup k

private theorem lookup_at {α β : Type} [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β)
    (ok : (xs.map Prod.fst).Nodup) (h : (k,v) ∈ xs) : xs.lookup k = some v := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.lookup]
    · have ne : k ≠ a.1 := fun e => miss (List.mem_map.mpr ⟨(k,v),h,e⟩)
      simp only [List.lookup,(beq_eq_false_iff_ne _ _).mpr ne]
      exact ih rest h

/-- Every active key has a representable non-reserved VERSYM index,
and following that index yields the same provider and spelling. -/
theorem index_exact {p : Image} {r : Revision} (valid : Valid p.table)
    (accepted : fast p r) {k : Key} (live : k ∈ r.keys) :
    ∃ i, 2 ≤ i ∧ i < 0x8000 ∧ indexOf (publish p r).table k = some i ∧
      (publish p r).table.lookup i = some k := by
  rw [publish, if_pos accepted]
  obtain ⟨ok,cover,_⟩ := update_exact p.table r.keys valid
  obtain ⟨⟨i,k⟩,h,rfl⟩ := List.mem_map.mp ((cover k).mpr live)
  have top : next (extend p.table r.keys) < 0x8000 :=
    of_decide_eq_true (Bool.and_eq_true _ _ |>.mp accepted).2
  have lt := (bound (extend p.table r.keys)).2 _ (List.mem_filter.mp h).1
  refine ⟨i,ok.1 _ h,Nat.lt_trans lt top,?_,lookup_at _ _ _ ok.2.1 h⟩
  apply lookup_at
  · rw [List.map_map]
    exact ok.2.2
  · exact List.mem_map.mpr ⟨(i,k),h,rfl⟩

end Relr.Dynamic.Incremental
