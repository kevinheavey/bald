import RunLoop

/-! Each run holds sections of one file. Opened, the runs put every section where the serial binner puts it: the parallel and
the serial binner agree. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open OutputLookup (insert' inserts_dups)
open StoreInput StoreLink
namespace RunMembers

/-- A run and its members, in their order. -/
structure Packs (r : Lookup) (c : Item) (ms : List Item) : Prop where
  run : RunPacking.Run (ms.map Item.item)
  align : ms.head?.map (·.align.val) = some c.align.val
  room : c.room.val = (RunPacking.pack 0 (ms.map Item.item)).2
  key : ∀ m ∈ ms, r.key m = r.key c
  empty : c.kind = 8#u32 → ∀ m ∈ ms, m.kind = 8#u32
  /-- The run has the permissions that its members ask for. -/
  gives : ∀ m ∈ ms, ∀ i, (m.flags.bv &&& spread.bv).getLsbD i = true → (c.flags.bv &&& spread.bv).getLsbD i = true

/-- The runs of files. A run that follows another one starts with its flags and type. So what a run has and none of its members
asks for comes from another section with the same key. -/
structure Runs (r : Lookup) (all : List (Item × List Item)) : Prop where
  packs : ∀ p ∈ all, Packs r p.1 p.2
  stored : ∀ p ∈ all, r.kind p.1 ≠ 8#u32 → ∃ q ∈ all, ∃ m ∈ q.2, r.key m = r.key p.1 ∧ r.kind m ≠ 8#u32
  flags : ∀ p ∈ all, ∀ i, (p.1.flags.bv &&& spread.bv).getLsbD i = true →
    ∃ q ∈ all, ∃ m ∈ q.2, r.key m = r.key p.1 ∧ (m.flags.bv &&& spread.bv).getLsbD i = true

/-- The files can be taken one by one. -/
theorem runs_append {r : Lookup} {a b : List (Item × List Item)} (ha : Runs r a) (hb : Runs r b) : Runs r (a ++ b) := by
  refine ⟨fun p h => (List.mem_append.mp h).elim (ha.packs p) (hb.packs p),fun p h k => ?_,fun p h i k => ?_⟩ <;>
    rcases List.mem_append.mp h with h | h
  · obtain ⟨q,m,rest⟩ := ha.stored p h k; exact ⟨q,by simp [m],rest⟩
  · obtain ⟨q,m,rest⟩ := hb.stored p h k; exact ⟨q,by simp [m],rest⟩
  · obtain ⟨q,m,rest⟩ := ha.flags p h i k; exact ⟨q,by simp [m],rest⟩
  · obtain ⟨q,m,rest⟩ := hb.flags p h i k; exact ⟨q,by simp [m],rest⟩

/-- The places of a run's members. -/
def opened (p : Place × List Item) : List Place :=
  (p.2.zip (RunPacking.pack 0 (p.2.map Item.item)).1).map fun e => (e.1,p.1.2.1,p.1.2.2 + e.2)

private theorem opened_items (p : Place × List Item) : (opened p).map (·.1) = p.2 := by
  unfold opened
  rw [List.map_map]
  exact List.map_fst_zip (by rw [RunPacking.pack_length]; simp)

private theorem opened_offsets (p : Place × List Item) :
    (opened p).map (·.2.2) = (RunPacking.pack 0 (p.2.map Item.item)).1.map (p.1.2.2 + ·) := by
  unfold opened
  rw [List.map_map]
  conv => rhs; rw [← List.map_snd_zip (l₁ := p.2) (l₂ := (RunPacking.pack 0 (p.2.map Item.item)).1) (by rw [RunPacking.pack_length]; simp),List.map_map]
  rfl

private theorem opened_home {p : Place × List Item} {m : Place} (h : m ∈ opened p) : m.2.1 = p.1.2.1 ∧ m.1 ∈ p.2 := by
  refine ⟨?_,by rw [← opened_items p]; exact List.mem_map_of_mem h⟩
  unfold opened at h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  rfl

private theorem opened_filter (k : Nat) (all : List (Place × List Item)) :
    (all.flatMap opened).filter (·.2.1 == k) = (all.filter (·.1.2.1 == k)).flatMap opened := by
  induction all with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,List.filter_append,ih,List.filter_cons]
    cases h : p.1.2.1 == k with
    | true =>
      rw [List.filter_eq_self.mpr fun m mem => by rw [(opened_home mem).1]; exact h]
      simp
    | false =>
      rw [List.filter_eq_nil_iff.mpr fun m mem => by rw [(opened_home mem).1,h]; simp]
      simp

variable {r : Lookup}

/-- The first place in a run is the run's own. -/
private theorem pack_run (n : Nat) {c : Item} {ms : List Item} (h : Packs r c ms) :
    RunPacking.pack n (ms.map Item.item) =
      ((RunPacking.pack 0 (ms.map Item.item)).1.map (RunPacking.up c.align.val n + ·),RunPacking.up c.align.val n + c.room.val) := by
  rw [← RunPacking.place_run n h.run,RunPacking.place]
  have head : (ms.map Item.item).head?.elim 1 RunPacking.Item.align = c.align.val := by
    have a := h.align
    cases ms with
    | nil => simp at a
    | cons m ms => simpa [Item.item] using a
  rw [head,h.room]

private theorem opened_pack (n e : Nat) (mine : List (Place × List Item)) (packs : ∀ p ∈ mine, Packs r p.1.1 p.2)
    (h : (mine.map (·.1.2.2),e) = RunPacking.pack n (mine.map (·.1.1.item))) :
    ((mine.flatMap opened).map (·.2.2),e) = RunPacking.pack n ((mine.flatMap opened).map (·.1.item)) := by
  induction mine generalizing n with
  | nil => simpa using h
  | cons p ps ih =>
    have one := packs p (by simp)
    simp only [List.map_cons,RunPacking.pack] at h
    obtain ⟨offs,stop⟩ := Prod.mk.inj h
    obtain ⟨first,rest⟩ := List.cons.inj offs
    have next := ih (RunPacking.up p.1.1.align.val n + p.1.1.room.val) (fun q m => packs q (by simp [m])) (Prod.ext rest stop)
    have items : (opened p).map (·.1.item) = p.2.map Item.item := by
      conv => rhs; rw [← opened_items p,List.map_map]
      rfl
    rw [List.flatMap_cons,List.map_append,List.map_append,RunPacking.pack_append,items,pack_run n one,← next,opened_offsets,first]
    rfl

private theorem max_run {ms : List Item} {c : Item} (h : Packs r c ms) (a : Nat) : (ms.map (·.align.val)).foldl max a = max a c.align.val := by
  obtain ⟨x,ys,e,all⟩ := h.run
  have head := h.align
  cases ms with
  | nil => simp at head
  | cons m ms =>
    have first : m.align.val = c.align.val := by simpa using head
    have xs : m.item = x := by simpa using (List.cons.inj (show m.item :: ms.map Item.item = x :: ys from by simpa using e)).1
    have low : ∀ y ∈ ms, y.align.val ≤ c.align.val := fun y mem => by
      have d := (all y.item (by simp; exact Or.inr ⟨y,mem,rfl⟩)).2
      rw [← xs] at d
      rw [← first]; exact Nat.le_of_dvd m.power.pos d
    rw [List.map_cons,List.foldl_cons,first]
    have : ∀ (l : List Item) (b : Nat), c.align.val ≤ b → (∀ y ∈ l, y.align.val ≤ c.align.val) → (l.map (·.align.val)).foldl max b = b := by
      intro l
      induction l with
      | nil => intro b _ _; rfl
      | cons y l ih =>
        intro b hb hy
        rw [List.map_cons,List.foldl_cons,Nat.max_eq_left ((hy y (by simp)).trans hb)]
        exact ih b hb fun z m => hy z (by simp [m])
    exact this ms _ (Nat.le_max_right _ _) low

private theorem or_bit (l : List (BitVec 64)) (a : BitVec 64) (i : Nat) :
    (l.foldl (· ||| ·) a).getLsbD i = true ↔ a.getLsbD i = true ∨ ∃ x ∈ l, x.getLsbD i = true := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons,ih,BitVec.getLsbD_or]; simp [or_assoc]

private theorem insert_run {α : Type} [DecidableEq α] (k : α) : ∀ (l : List α) (ks : List α), l ≠ [] → (∀ x ∈ l, x = k) →
    l.foldl insert' ks = insert' ks k
  | [], _, h, _ => absurd rfl h
  | x :: l, ks, _, all => by
    rw [List.foldl_cons,all x (by simp)]
    have again : insert' (insert' ks k) k = insert' ks k := by unfold insert'; split <;> simp_all
    cases l with
    | nil => rfl
    | cons y l => rw [insert_run k (y :: l) _ (by simp) (fun z m => all z (by simp [m])),again]

theorem runs_open {last : OutSecs} (all : List (Place × List Item)) (runs : Runs r (all.map fun p => (p.1.1,p.2)))
    (h : Laid r last (all.map (·.1))) : Laid r last (all.flatMap opened) := by
  have packs : ∀ p ∈ all, Packs r p.1.1 p.2 := fun p m => runs.packs _ (List.mem_map_of_mem m)
  have some_ : ∀ p ∈ all, p.2 ≠ [] := fun p m e => by
    have := (packs p m).align
    rw [e] at this; simp at this
  apply laid_of_holds
  · rw [h.keys,← inserts_dups,← inserts_dups]
    have : ∀ (l : List (Place × List Item)) (ks : List r.Key), (∀ p ∈ l, p ∈ all) →
        ((l.map (·.1)).map (r.key ·.1)).foldl insert' ks = ((l.flatMap opened).map (r.key ·.1)).foldl insert' ks := by
      intro l
      induction l with
      | nil => intro ks _; rfl
      | cons p l ih =>
        intro ks sub
        have mem := sub p (by simp)
        rw [List.flatMap_cons,List.map_append,List.foldl_append,insert_run (r.key p.1.1) ((opened p).map (r.key ·.1)) ks]
        · exact ih _ fun q m => sub q (by simp [m])
        · intro e
          have none_ : opened p = [] := List.map_eq_nil_iff.mp e
          exact some_ p mem (by rw [← opened_items p,none_]; rfl)
        · intro k mk
          obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mk
          exact (packs p mem).key _ (opened_home mm).2
    exact this all [] fun _ m => m
  · intro m mem
    obtain ⟨p,mp,mm⟩ := List.mem_flatMap.mp mem
    obtain ⟨home,inside⟩ := opened_home mm
    rw [home,(packs p mp).key _ inside]
    exact h.homes p.1 (List.mem_map_of_mem mp)
  · intro k s at_
    have hold := h.holds k s at_
    rw [List.filter_map] at hold
    rw [opened_filter]
    let mine := all.filter (·.1.2.1 == k)
    have sub : ∀ p ∈ mine, Packs r p.1.1 p.2 := fun p m => packs p (List.mem_filter.mp m).1
    have of : ∀ {m : Place}, m ∈ mine.flatMap opened → ∃ p ∈ mine, m.1 ∈ p.2 := fun mem => by
      obtain ⟨p,mp,mm⟩ := List.mem_flatMap.mp mem
      exact ⟨p,mp,(opened_home mm).2⟩
    -- A section with the key of a run in this output section is in it too.
    have found : ∀ p ∈ mine, ∀ (P : Item → Prop),
        (∃ q ∈ all.map (fun p => (p.1.1,p.2)), ∃ m ∈ q.2, r.key m = r.key p.1.1 ∧ P m) → ∃ x ∈ mine.flatMap opened, P x.1 := by
      rintro p mp P ⟨_,there,m,mm,key,ok_⟩
      obtain ⟨q,mq,rfl⟩ := List.mem_map.mp there
      obtain ⟨ma,home⟩ := List.mem_filter.mp mp
      have one := laid_together h (List.mem_map_of_mem mq) (List.mem_map_of_mem ma) (((packs q mq).key m mm).symm.trans key)
      have mm : m ∈ q.2 := mm
      rw [← opened_items q] at mm
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mm
      exact ⟨x,List.mem_flatMap.mpr ⟨q,List.mem_filter.mpr ⟨mq,by rw [one]; exact home⟩,mx⟩,ok_⟩
    change Holds r.kind s (mine.flatMap opened)
    change Holds r.kind s (mine.map (·.1)) at hold
    constructor
    · exact opened_pack 0 _ mine sub (by simpa [List.map_map,Function.comp_def] using hold.packed)
    · rw [hold.align]
      have : ∀ (l : List (Place × List Item)) (a : Nat), (∀ p ∈ l, Packs r p.1.1 p.2) →
          ((l.map (·.1)).map (·.1.align.val)).foldl max a = ((l.flatMap opened).map (·.1.align.val)).foldl max a := by
        intro l
        induction l with
        | nil => intro a _; rfl
        | cons p l ih =>
          intro a ok_
          have part : (opened p).map (·.1.align.val) = p.2.map (·.align.val) := by
            conv => rhs; rw [← opened_items p,List.map_map]
            rfl
          rw [List.flatMap_cons,List.map_append,List.foldl_append,part,max_run (ok_ p (by simp)) a]
          exact ih _ fun q m => ok_ q (by simp [m])
      exact this mine 1 sub
    · intro e m mem
      obtain ⟨p,mp,mm⟩ := of mem
      exact (sub p mp).empty (hold.empty e p.1 (List.mem_map_of_mem mp)) _ mm
    · intro ne zero
      refine hold.stored ?_ fun q mq => ?_
      · intro e; apply ne; rw [List.map_eq_nil_iff.mp e]; rfl
      · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mq
        by_contra no
        obtain ⟨x,mx,nx⟩ := found p mp (r.kind · ≠ 8#u32) (runs.stored _ (List.mem_map_of_mem (List.mem_filter.mp mp).1) no)
        exact nx (zero x mx)
    · rw [hold.flags]
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [Bool.eq_iff_iff,or_bit,or_bit]
      simp only [BitVec.getLsbD_zero,Bool.false_eq_true,false_or,List.mem_map]
      constructor
      · rintro ⟨_,⟨_,⟨p,mp,rfl⟩,rfl⟩,bit⟩
        obtain ⟨x,mx,ok_⟩ := found p mp (fun m => (m.flags.bv &&& spread.bv).getLsbD i = true)
          (runs.flags _ (List.mem_map_of_mem (List.mem_filter.mp mp).1) i bit)
        exact ⟨_,⟨x,mx,rfl⟩,ok_⟩
      · rintro ⟨_,⟨x,mx,rfl⟩,bit⟩
        obtain ⟨p,mp,mm⟩ := of mx
        exact ⟨_,⟨_,⟨p,mp,rfl⟩,rfl⟩,(sub p mp).gives _ mm i bit⟩

/-- The parallel and the serial binner give each section the same inputs at the same offsets. The runs of a file may group its
sections, but they keep the order of the keys, and the order of the sections of each key. -/
theorem binners_agree {last last' : OutSecs} (all : List (Place × List Item)) (serial : List Place)
    (runs : Runs r (all.map fun p => (p.1.1,p.2))) (h : Laid r last (all.map (·.1))) (h' : Laid r last' serial)
    (order : ((all.flatMap (·.2)).map r.key).eraseDups = (serial.map (r.key ·.1)).eraseDups)
    (items : ∀ k, (all.flatMap (·.2)).filter (r.key · = k) = (serial.map (·.1)).filter (r.key · = k)) :
    r.keys last = r.keys last' ∧ ∀ k, (all.flatMap opened).filter (·.2.1 == k) = serial.filter (·.2.1 == k) := by
  have members : (all.flatMap opened).map (·.1) = all.flatMap (·.2) := by
    rw [List.map_flatMap]; congr 1; funext p; exact opened_items p
  refine laid_unique (runs_open all runs h) h' ?_ fun k => ?_
  · rw [← members,List.map_map] at order; exact order
  · have := items k
    rw [← members,List.filter_map,List.filter_map] at this; exact this

#print axioms runs_append
#print axioms runs_open
#print axioms binners_agree
end RunMembers
