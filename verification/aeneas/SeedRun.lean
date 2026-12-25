import DrainRun

/-! The start of the drain. Bald lists the strong references of the named
files, and queues those that `keeps_seed` keeps once every named file is in
the table. From there the drain loads the members that the reference linker
loads. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_worklist
open LinkResolve (Object Demand Served Lazy Links Owners Shelf Place demands demands_of)
namespace SeedRun

open DrainRun (Archives At Built Seated Slot Stands Drain Command chosen)
open SeedNeeds (Table Entry)
open ProviderPick (number)

private theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- What a file's strong reference puts into the list. It notes whether the file comes after the provider, and whether the scan comes back to it.
Bald then notes whether the file hides the reference. -/
theorem reference_exact {a : Archives} {us : List (List Shelf)} {place : Object → Place} (s : Seated a us place) (b : Built a a.base)
    {start : List Object} {p : Object} {d : Demand} (plain : d.upgrade = false) {e : DrainRun.Name} {i : Std.Usize}
    (entry : a.entry d.ref.key = some e) (here : a.file i.val = some p) (out : p ∉ start)
    (alone : ∀ m o, a.base.pick e i = ok m → a.member (number m) = some o → chosen a p d = o)
    (clear : a.base.order.skip_backward = false ∨ ∃ q, bald_resolve_extract_queue.QueueEntry.reference_from a.base e i = ok q ∧ (q.after_provider = true → q.in_group = true)) :
    ∃ q, bald_resolve_extract_queue.QueueEntry.reference_from a.base e i = ok q ∧ (∀ l, l = false ∨ SeedNeeds.Unshared a.base e → Stands a start place ⟨p,d,{ q with «local» := l }⟩) ∧
      ((place (chosen a p d)).Lt (place p) → q.after_provider = true) ∧ ((q.after_provider = true → q.in_group = true) → (place p).unit ≤ (place (chosen a p d)).unit) := by
  obtain ⟨m,o,pick,place_,_,_⟩ := b.pick s entry here
  have chose := alone m o pick place_
  obtain ⟨j,index,ej⟩ := ProviderPick.index_exact m
  have back := s.back b (i := j) (j := i) (by rw [ej]; exact b.sub _ _ place_) here
  obtain ⟨g,group,late,again⟩ : ∃ g, (if i > j then (do
      let so ← bald_resolve_lazy_table.LazyTable.impl.order a.base
      let c ← bald_resolve_extract_pipeline.bald_resolve_scan_order.ScanOrder.backward so j i
      ok (¬c)) else ok false : Result Bool) = ok g ∧ (decide (i > j) = true → g = false → (place o).unit < (place p).unit) ∧ (g = true → (place p).unit ≤ (place o).unit) := by
    by_cases late : i > j
    · refine ⟨_,(ite_eq_left late).trans ((Straight.pass (x := a.base.order) rfl _).trans (Straight.pass back _)),fun _ h => ?_,fun h => ?_⟩
      · simpa using h
      · simpa using h
    · exact ⟨_,ite_eq_right late,fun h => by simp [late] at h,by simp⟩
  have open_ : a.base.order.blocks j i = ok false := by
    rcases clear with free | ⟨q,run,kept⟩
    · exact MemberReference.blocks_free free j i
    refine MemberReference.blocks_near b.ready.gnu (back.trans (congrArg ok (decide_eq_false fun far => ?_)))
    -- Then the file would be a late reference outside of the group.
    have after : i > j := by
      have := (s.index (number m) i.val o p (b.sub _ _ place_) here).mpr (.inl far)
      show j.val < i.val
      omega
    have none_ : g = false := by
      cases g with
      | false => rfl
      | true => have := again rfl; omega
    subst none_
    unfold bald_resolve_extract_queue.QueueEntry.reference_from at run
    obtain ⟨_,h1,run⟩ := bound run
    cases ok_same (pick.symm.trans h1)
    obtain ⟨_,h2,run⟩ := bound run
    cases ok_same (index.symm.trans h2)
    obtain ⟨_,h3,run⟩ := bound run
    cases ok_same (group.symm.trans h3)
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    cases ok_same run
    have := kept (decide_eq_true after)
    cases this
  let base : Entry := ⟨e,some m,m,false,false,false,false,false,false,false,false⟩
  refine ⟨{base with after_provider := decide (i > j), in_group := g},?_,fun l seen => ⟨.inr ⟨i,here⟩,plain,entry,rfl,seen,⟨rfl,rfl⟩,⟨m,rfl,?_⟩,?_⟩,?_,?_⟩
  · unfold bald_resolve_extract_queue.QueueEntry.reference_from
    refine (Straight.pass pick _).trans ((Straight.pass index _).trans ((Straight.pass group _).trans ?_))
    refine (Straight.pass (x := a.base.order) rfl _).trans ((Straight.pass open_ _).trans ?_)
    exact Straight.pass (x := base) rfl _
  · rw [chose]; exact place_
  · intro h1 h2
    refine ⟨out,?_⟩
    rw [chose]; exact late h1 h2
  · intro before
    rw [chose] at before
    have lt := (s.index (number m) i.val o p (b.sub _ _ place_) here).mpr before
    exact decide_eq_true (show j.val < i.val by omega)
  · intro kept
    rw [chose]
    by_cases after : i > j
    · exact again (kept (decide_eq_true after))
    · have le : i.val ≤ number m := by have : ¬j.val < i.val := after; omega
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · have := (s.index i.val (number m) p o here (b.sub _ _ place_)).mp lt
        unfold Place.Lt at this
        omega
      · have := b.sub _ _ place_
        rw [← eq,here] at this; cases this
        exact Nat.le_refl _

/-- The entries that `keeps_seed` keeps. -/
inductive Kept (t : Table) : List Slot → List Slot → Prop
  | nil : Kept t [] []
  | keep {q qs ks} : keeps_seed t q.entry = ok true → Kept t qs ks → Kept t (q :: qs) (q :: ks)
  | skip {q qs ks} : keeps_seed t q.entry = ok false → Kept t qs ks → Kept t (q :: qs) ks

/-- They are the references that the named files leave open. -/
theorem kept_exact {a : Archives} {t : Table} {start reg : List Object} {place : Object → Place} {flags : Slice Bool} (at_ : At a t reg flags)
    {qs ks : List Slot} (kept : Kept t qs ks) (seeds : ∀ q ∈ qs, Stands a start place q) :
    ∀ q, q ∈ ks ↔ q ∈ qs ∧ ¬Served reg q.demand := by
  induction kept with
  | nil => simp
  | @keep q qs ks run _ ih | @skip q qs ks run _ ih =>
    have st := seeds q (by simp)
    obtain ⟨b,run',why⟩ := SeedNeeds.keeps_exact (at_.bytes _ q.entry st.entry) (st.plain.trans st.kind.symm) (fun _ => st.kind) (fun h => (st.seen at_.toBuilt).resolve_left (by simpa [st.kind] using h))
    rw [run] at run'
    simp only [ok.injEq] at run'
    subst run'
    have rest := ih fun q m => seeds q (by simp [m])
    intro r
    by_cases h : r = q
    · subst h
      simp at why
      simp [rest,why]
    · simp [rest,h]

/-- From the named files to the loaded members, if no name is contested. -/
theorem link_exact {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg xs linked : List Object}
    (c : Command a start us reg xs place) (s : Seated a us place) (once : DrainRun.Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false) {t : Table} {flags : Slice Bool} (at_ : At a t reg flags)
    {qs ks : List Slot} (seeds : ∀ q ∈ qs, Stands a start place q ∧ q.user ∈ reg ∧ q.demand ∈ demands .gnu [q.user] ∧ q.demand.ref.weak = false)
    (every : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → a.entry d.ref.key ≠ none → ∃ q ∈ qs, q.user = p ∧ q.demand = d)
    (kept : Kept t qs ks) {own : Owners} (empty : ∀ k, own k = none) (run : Drain a start reg ks own (reg ++ xs))
    (reference : Links start us linked) (o : Object) : o ∈ linked ↔ o ∈ reg ++ xs := by
  have exact_ := kept_exact at_ kept fun q m => (seeds q m).1
  refine DrainRun.drain_exact c s once base free empty run (fun q m => ?_) (fun p mp d ask hard open_ known => ?_) reference o
  · obtain ⟨mem,open_⟩ := (exact_ q).mp m
    obtain ⟨h1,h2,h3,h4⟩ := seeds q mem
    exact ⟨h1,h2,h3,h4,open_⟩
  · obtain ⟨q,mq,e1,e2⟩ := every p mp d ask hard known
    exact ⟨q,(exact_ q).mpr ⟨mq,by rw [e2]; exact open_⟩,e1,e2⟩

#print axioms reference_exact
#print axioms link_exact
end SeedRun
