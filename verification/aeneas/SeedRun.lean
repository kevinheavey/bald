import DrainRun

/-! The start of the drain. Bald lists the strong references and tentative
definitions of the named files, and queues those that `keeps_seed` keeps
once every named file is in the table. From there the drain loads the
members that the reference linker loads. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist
open LinkResolve (Object Demand Served Offers Agrees Links demands demands_of)
namespace SeedRun

open DrainRun (Archives At Built Stands Drain)
open SeedNeeds (Table Entry)
open ProviderPick (number)

/-- What a file's strong reference puts into the list. -/
theorem reference_exact {a : Archives} {t : Table} (b : Built a t) {k : Nat} {e : DrainRun.Name} {i : Std.Usize}
    (entry : a.entry k = some e) (here : i.val < t.order.rank.val.length) :
    ∃ q m p, bald_resolve_extract_queue.QueueEntry.reference_from t e i = ok q ∧ q.entry = e ∧ q.member = some m ∧
      q.upgrade_common = false ∧ q.blocked = false ∧ q.local = false ∧
      a.member (number m) = some p ∧ ∃ x ∈ p.defs, x.key = k := by
  obtain ⟨m,p,pick,place,x⟩ := b.pick entry here
  obtain ⟨j,index,ej⟩ := ProviderPick.index_exact m
  have open_ : t.order.blocks j i = ok false := by
    unfold bald_resolve_extract_worklist.bald_resolve_scan_order.ScanOrder.blocks
    simp only [b.free,Bool.false_eq_true,ite_false]
  have back : ∃ c, t.order.backward j i = ok c :=
    ⟨_,ScanReach.backward_exact (ProviderPick.scan t.order) b.ready.gnu j i (by rw [ej]; exact b.within _ p place) here⟩
  obtain ⟨c,back⟩ := back
  have group : ∃ g, (if i > j then (do
      let so ← bald_resolve_lazy_table.LazyTable.impl.order t
      let c ← bald_resolve_extract_worklist.bald_resolve_scan_order.ScanOrder.backward so j i
      ok (¬c)) else ok false : Result Bool) = ok g := by
    by_cases late : i > j
    · exact ⟨_,(ite_eq_left late).trans ((Straight.pass (x := t.order) rfl _).trans (Straight.pass back _))⟩
    · exact ⟨_,ite_eq_right late⟩
  obtain ⟨g,group⟩ := group
  let base : Entry := ⟨e,some m,m,false,false,false,false,false,false,false,false⟩
  refine ⟨{base with after_provider := decide (i > j), in_group := g},m,p,?_,rfl,rfl,rfl,rfl,rfl,place,x⟩
  unfold bald_resolve_extract_queue.QueueEntry.reference_from
  refine (Straight.pass pick _).trans ((Straight.pass index _).trans ((Straight.pass group _).trans ?_))
  refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass open_ _).trans ?_)
  exact Straight.pass (x := base) rfl _

/-- An entry of the list is for this demand of a named file. -/
structure Seed (a : Archives) (reg : List Object) (q : Entry) (d : Demand) : Prop where
  ask : d ∈ demands .gnu reg
  hard : d.ref.weak = false
  entry : a.entry d.ref.key = some q.entry
  kind : q.upgrade_common = d.upgrade
  waits : (d.upgrade = false → q.blocked = false) ∧ (d.upgrade = true → q.local = false)
  provider : match q.member with
    | none => d.upgrade = true ∧ ∀ o ∈ a.pool, ¬Offers .gnu d o
    | some m => ∃ o, a.member (number m) = some o ∧ Offers .gnu d o

/-- The entries that `keeps_seed` keeps. -/
inductive Kept (t : Table) : List Entry → List Entry → Prop
  | nil : Kept t [] []
  | keep {q qs ks} : keeps_seed t q = ok true → Kept t qs ks → Kept t (q :: qs) (q :: ks)
  | skip {q qs ks} : keeps_seed t q = ok false → Kept t qs ks → Kept t (q :: qs) ks

theorem kept_exact {a : Archives} {t : Table} {reg : List Object} {flags : Slice Bool} (at_ : At a t reg flags)
    {qs ks : List Entry} (kept : Kept t qs ks) {ds : List Demand} (seeds : List.Forall₂ (Seed a reg) qs ds) :
    ∃ es, List.Forall₂ (Stands a reg reg) ks es ∧ ∀ d ∈ ds, Served reg d ∨ d ∈ es := by
  have needs {q d} (s : Seed a reg q d) : ∃ b, keeps_seed t q = ok b ∧ (b = true ↔ ¬Served reg d) :=
    SeedNeeds.keeps_exact (at_.bytes _ q s.entry) s.kind.symm fun l => by
      cases up : d.upgrade
      · exact s.kind.trans up
      · rw [s.waits.2 up] at l; cases l
  induction kept generalizing ds with
  | nil => cases seeds; exact ⟨[],.nil,by simp⟩
  | keep run _ ih =>
    cases seeds with
    | cons s rest =>
      obtain ⟨es,f,all⟩ := ih rest
      obtain ⟨b,run',why⟩ := needs s
      rw [run] at run'
      simp only [ok.injEq] at run'
      refine ⟨_ :: es,.cons ⟨s.ask,s.hard,fun _ => why.mp run'.symm,s.entry,s.kind,s.waits,s.provider⟩ f,fun d m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · exact .inr (by simp)
      · exact (all d m).imp id (by simp +contextual)
  | skip run _ ih =>
    cases seeds with
    | cons s rest =>
      obtain ⟨es,f,all⟩ := ih rest
      obtain ⟨b,run',why⟩ := needs s
      rw [run] at run'
      simp only [ok.injEq] at run'
      refine ⟨es,f,fun d m => ?_⟩
      rcases List.mem_cons.mp m with rfl | m
      · refine .inl ?_
        by_contra h
        rw [← run'] at why
        cases why.mpr h
      · exact all d m

/-- From the named files to the loaded members, if these agree with GNU ld's visits. -/
theorem link_exact {a : Archives} {t : Table} {start reg xs linked : List Object} {us : List (List LinkResolve.Shelf)}
    {flags : Slice Bool} (agrees : Agrees start us reg xs) (reference : Links start us linked) (apart : ∀ o ∈ reg, o ∉ a.pool) (at_ : At a t reg flags) {qs ks : List Entry} {ds : List Demand}
    (seeds : List.Forall₂ (Seed a reg) qs ds)
    (every : ∀ d ∈ demands .gnu reg, d.ref.weak = false → a.entry d.ref.key ≠ none → d ∈ ds)
    (kept : Kept t qs ks) (run : Drain a reg ks (reg ++ xs)) (o : Object) :
    o ∈ linked ↔ o ∈ reg ++ xs := by
  obtain ⟨es,stands,all⟩ := kept_exact at_ kept seeds
  refine DrainRun.drain_exact agrees reference apart run stands (fun d ask hard => ?_) o
  by_cases known : a.entry d.ref.key = none
  · refine .inr (.inr fun p mem offer => ?_)
    obtain ⟨x,row,hit⟩ := offer.answers
    exact at_.missing _ known p mem x row hit.1
  · exact (all d (every d ask hard known)).imp id .inl

#print axioms reference_exact
#print axioms link_exact
end SeedRun
