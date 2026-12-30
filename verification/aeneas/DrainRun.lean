import DrainChoice
import LinkResolveReplay

/-! The drain as a whole. Each step takes a reference from the queue. It
drops the reference or loads its member, and then queues what that member
needs. The decisions are those of the Rust functions. The steps around them
(`Drain`) are written by hand after `serial_step`, `append_rows` and the
claims in `bald-resolve-extract-chosen`, for a drain that reports no
contested name. They assume that the table was built from the archives
(`Built`), and that the table and the flags record the loaded files at each
step (`At`). The drain then loads the members that the reference linker loads
as it goes through the archives (`Links`), whatever the order of the queue.
Tentative definitions, and archives with a name in two members, are left out. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Offers Lazy Links Owners Claims Provides Shelf Place demands demands_of)
namespace DrainRun

open SeedNeeds (Table Entry Records)
open ProviderPick (number)
abbrev Name := bald_resolve_lazy_table.EntryRef

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The inputs of a link. `file` has each input, and `member` those of the
archives. `entry` is the entry of each name that a member defines, and `base`
the table before the drain. -/
structure Archives where
  base : Table
  file : Nat → Option Object
  member : Nat → Option Object
  entry : Nat → Option Name

/-- Input `i` is a member that defines the name. -/
def Gives (a : Archives) (k : Nat) (i : Nat) : Prop := ∃ p, a.member i = some p ∧ ∃ x ∈ p.defs, x.key = k

/-- The first member of the archive of input `i`. -/
def starts (a : Archives) (i : Nat) : Nat := ScanReach.startOf (ProviderPick.scan a.base.order) i

/-- The first member of its archive that defines the name. -/
def Heads (a : Archives) (k : Nat) (i : Nat) : Prop := Gives a k i ∧ ∀ j < i, starts a j = starts a i → ¬Gives a k j

theorem Gives.head {a : Archives} {k i : Nat} (h : Gives a k i) : ∃ j, j ≤ i ∧ starts a j = starts a i ∧ Heads a k j := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases first : ∀ j < i, starts a j = starts a i → ¬Gives a k j
    · exact ⟨i,Nat.le_refl _,rfl,h,first⟩
    · push Not at first
      obtain ⟨j,lt,same,gives⟩ := first
      obtain ⟨m,le,e,head⟩ := ih j lt gives
      exact ⟨m,by omega,e.trans same,head⟩

/-- The table lists the providers of a name, one for each archive that has it: in the entry itself, or in a row if several archives have one. -/
def Listed (a : Archives) (t : Table) (k : Nat) (e : Name) : Prop :=
  0 < ProviderPick.label e ∧ ∃ one, ProviderPick.stored t e = some one ∧
    if ProviderPick.several e then
      ∃ ps, ProviderPick.row t (ProviderPick.label e) = some ps ∧ ps.val ≠ [] ∧
        (∀ p ∈ ps.val, Heads a k (number p.member)) ∧ ∀ i, Heads a k i → ∃ p ∈ ps.val, number p.member = i
    else Heads a k (number one.any_member) ∧ ∀ i, Heads a k i → i = number one.any_member

/-- The table was built from these archives, and the drain changes only the bytes. -/
structure Built (a : Archives) (t : Table) : Prop where
  plain : t.default_guards.entries = []
  /-- No name is the default version of another one. -/
  versions : t.default_plain.entries = []
  ready : ProviderPick.Ready t t.order.rank.val.length
  within : ∀ i o, a.file i = some o → i < t.order.rank.val.length
  sub : ∀ i o, a.member i = some o → a.file i = some o
  missing : ∀ k, a.entry k = none → ∀ i, ¬Gives a k i
  listed : ∀ k e, a.entry k = some e → Listed a t k e
  /-- A name's own entry has its first member. -/
  least : ∀ k e one, a.entry k = some e → ProviderPick.stored t e = some one → ∀ i, Gives a k i → number one.any_member ≤ i
  /-- `dup` marks a name that two members of one archive have. -/
  twins : ∀ k e, a.entry k = some e → e.dup = ok false → ∀ i j, Gives a k i → Gives a k j → starts a i = starts a j → i = j
  order : t.order = a.base.order
  /-- What the shared libraries define is known from the start. -/
  shared : ∀ k e, a.entry k = some e → (SeedNeeds.Unshared a.base e ↔ SeedNeeds.Unshared t e)
  steady : ∀ k e (i : Std.Usize) p, a.entry k = some e → a.file i.val = some p → t.pick e i = a.base.pick e i

/-- The ranks of the table give the places of the command. -/
structure Seated (a : Archives) (us : List (List Shelf)) (place : Object → Place) : Prop where
  members : ∀ o, Lazy us o ↔ ∃ i, a.member i = some o
  unit : ∀ i j p q, a.file i = some p → a.file j = some q →
    (ScanReach.rankOf (ProviderPick.scan a.base.order) i < ScanReach.rankOf (ProviderPick.scan a.base.order) j ↔ (place p).unit < (place q).unit)
  shelf : ∀ i j p q, a.file i = some p → a.file j = some q → (place p).unit = (place q).unit →
    (ScanReach.startOf (ProviderPick.scan a.base.order) i = ScanReach.startOf (ProviderPick.scan a.base.order) j ↔ (place p).shelf = (place q).shelf)
  index : ∀ i j p q, a.file i = some p → a.file j = some q → (i < j ↔ (place p).Lt (place q))
  /-- An archive lies in one unit. -/
  within : ∀ i j p q, a.file i = some p → a.file j = some q → starts a i = starts a j → (place p).unit = (place q).unit

section
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place}

theorem Seated.same (s : Seated a us place) {i j : Nat} {p : Object} (hi : a.file i = some p) (hj : a.file j = some p) : i = j := by
  have irr : ¬(place p).Lt (place p) := by unfold Place.Lt; omega
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (irr ((s.index i j p p hi hj).mp h)).elim
  · exact h
  · exact (irr ((s.index j i p p hj hi).mp h)).elim

/-- The key of the table is the order of the visits. -/
theorem Seated.sooner (s : Seated a us place) {r i j : Nat} {p x y : Object} (hr : a.file r = some p) (hi : a.file i = some x)
    (hj : a.file j = some y) (less : ScanReach.Less (ProviderPick.scan a.base.order) r i j) :
    LinkResolve.Sooner (some (place p)) (place x) (place y) := by
  have unitEq {m n u v} (hm : a.file m = some u) (hn : a.file n = some v) :
      ScanReach.rankOf (ProviderPick.scan a.base.order) m = ScanReach.rankOf (ProviderPick.scan a.base.order) n ↔ (place u).unit = (place v).unit := by
    have := s.unit m n u v hm hn
    have := s.unit n m v u hn hm
    omega
  have group_ {m u} (hm : a.file m = some u) : ScanReach.group (ProviderPick.scan a.base.order) m r = (place p).group (place u) := by
    unfold ScanReach.group ScanReach.Ahead Place.group
    have e := unitEq hm hr
    have l := s.unit r m p u hr hm
    have ix := s.index m r u p hm hr
    by_cases same : (place u).unit = (place p).unit
    · have sh := s.shelf m r u p hm hr same
      have ahead : (r ≤ m ∨ ScanReach.startOf (ProviderPick.scan a.base.order) m = ScanReach.startOf (ProviderPick.scan a.base.order) r) ↔
          (place p).shelf ≤ (place u).shelf := by
        rw [sh]
        unfold Place.Lt at ix
        omega
      simp only [e,same,true_and,ite_true,ahead]
    · simp only [e,same,false_and,ite_false,l]
  unfold LinkResolve.Sooner
  unfold ScanReach.Less at less
  rw [group_ hi,group_ hj,s.index i j x y hi hj] at less
  exact less

/-- The Rust test whether input `o` was read after the unit of `m`. -/
def Back (a : Archives) (m o : Object) : Prop :=
  ∃ i j : Std.Usize, a.file i.val = some m ∧ a.file j.val = some o ∧ a.base.order.backward i j = ok true

theorem Seated.back (s : Seated a us place) {t : Table} (b : Built a t) {m o : Object} {i j : Std.Usize} (hi : a.file i.val = some m)
    (hj : a.file j.val = some o) : a.base.order.backward i j = ok (decide ((place m).unit < (place o).unit)) := by
  have gnu := b.ready.gnu
  have low := b.within _ m hi
  have high := b.within _ o hj
  rw [b.order] at gnu low high
  have := ScanReach.backward_exact (ProviderPick.scan a.base.order) gnu i j low high
  refine Eq.trans this (congrArg ok ?_)
  exact decide_eq_decide.mpr (s.unit _ _ m o hi hj)

theorem Back.unit (s : Seated a us place) (b : Built a a.base) {m o : Object} (h : Back a m o) : (place m).unit < (place o).unit := by
  obtain ⟨i,j,hi,hj,run⟩ := h
  have := ok_same ((s.back b hi hj).symm.trans run)
  simpa using this

/-- Behind member `i`, the next member of the same archive with the name is `j`. -/
def Later (a : Archives) (k i j : Nat) : Prop :=
  (∃ o, a.member i = some o) ∧ Gives a k j ∧ i < j ∧ starts a j = starts a i ∧ ∀ n, i < n → n < j → starts a n = starts a i → ¬Gives a k n

theorem Later.same {k i j n : Nat} (h : Later a k i j) (g : Later a k i n) : j = n := by
  rcases Nat.lt_trichotomy j n with lt | e | lt
  · exact (g.2.2.2.2 j h.2.2.1 lt h.2.2.2.1 h.2.1).elim
  · exact e
  · exact (h.2.2.2.2 n g.2.2.1 lt g.2.2.2.1 g.2.1).elim

theorem Later.find {k i j : Nat} {o : Object} (here : a.member i = some o) (gives : Gives a k j) (lt : i < j) (same : starts a j = starts a i) :
    ∃ n, n ≤ j ∧ Later a k i n := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases first : ∀ n, i < n → n < j → starts a n = starts a i → ¬Gives a k n
    · exact ⟨j,Nat.le_refl _,⟨o,here⟩,gives,lt,same,first⟩
    · push Not at first
      obtain ⟨n,h1,h2,h3,h4⟩ := first
      obtain ⟨m,le,later⟩ := ih n h2 h4 h1 h3
      exact ⟨m,by omega,later⟩

open Classical in
/-- The member that a demand of a file leads to: the next one in its own archive, else the one that the table picks. -/
noncomputable def chosen (a : Archives) (p : Object) (d : Demand) : Object :=
  if h : ∃ o i j, a.file i = some p ∧ Later a d.ref.key i j ∧ a.member j = some o then h.choose
  else if h : ∃ o, ∃ (i : Std.Usize) (e : Name) (m : MemberReference.Member), a.file i.val = some p ∧ a.entry d.ref.key = some e ∧
      a.base.pick e i = ok m ∧ a.member (number m) = some o then h.choose else p

theorem chosen_later (s : Seated a us place) {p o : Object} {d : Demand} {i j : Nat} (hi : a.file i = some p) (later : Later a d.ref.key i j) (hj : a.member j = some o) :
    chosen a p d = o := by
  have h : ∃ o i j, a.file i = some p ∧ Later a d.ref.key i j ∧ a.member j = some o := ⟨o,i,j,hi,later,hj⟩
  unfold chosen
  rw [dite_eq_left h]
  obtain ⟨i',j',hi',later',hj'⟩ := h.choose_spec
  cases s.same hi' hi
  cases later'.same later
  exact Option.some.inj (hj'.symm.trans hj)

theorem chosen_eq (s : Seated a us place) {p o : Object} {d : Demand} {i : Std.Usize} {e : Name} {m : MemberReference.Member}
    (hi : a.file i.val = some p) (he : a.entry d.ref.key = some e) (run : a.base.pick e i = ok m) (hm : a.member (number m) = some o)
    (alone : ∀ j, ¬Later a d.ref.key i.val j) : chosen a p d = o := by
  have none_ : ¬∃ o i j, a.file i = some p ∧ Later a d.ref.key i j ∧ a.member j = some o := fun ⟨_,i',j,hi',later,_⟩ => by
    cases s.same hi' hi
    exact alone j later
  have h : ∃ o, ∃ (i : Std.Usize) (e : Name) (m : MemberReference.Member), a.file i.val = some p ∧ a.entry d.ref.key = some e ∧
      a.base.pick e i = ok m ∧ a.member (number m) = some o := ⟨o,i,e,m,hi,he,run,hm⟩
  unfold chosen
  rw [dite_eq_right none_,dite_eq_left h]
  obtain ⟨i',e',m',hi',he',run',hm'⟩ := h.choose_spec
  have same : i' = i := (UScalar.eq_equiv _ _).mpr (s.same hi' hi)
  subst same
  rw [he] at he'
  cases he'
  cases ok_same (run.symm.trans run')
  exact Option.some.inj (hm'.symm.trans hm)

/-- Another member of the archive comes at the same time from outside. -/
theorem _root_.LinkResolve.Sooner.slide {p : Option Place} {x y z : Place} (h : LinkResolve.Sooner p x y) (unit : y.unit = z.unit) (shelf : y.shelf = z.shelf)
    (apart : ¬(x.unit = y.unit ∧ x.shelf = y.shelf)) : LinkResolve.Sooner p x z := by
  cases p <;> simp only [LinkResolve.Sooner,Place.group,Place.Lt,unit,shelf] at * <;> omega

/-- A reference leads to a member that defines the name, the first of its archive. Any other is behind it there, or in an archive that comes later. -/
theorem Built.pick {t : Table} (b : Built a t) (s : Seated a us place) {k : Nat} {e : Name} {i : Std.Usize} {p : Object}
    (entry : a.entry k = some e) (here : a.file i.val = some p) :
    ∃ m o, t.pick e i = ok m ∧ a.member (number m) = some o ∧ (∃ x ∈ o.defs, x.key = k) ∧ Heads a k (number m) ∧
      ∀ j y, a.member j = some y → (∃ x ∈ y.defs, x.key = k) → y = o ∨ (starts a j = starts a (number m) ∧ number m < j) ∨
        (ProviderPick.several e = true ∧ starts a j ≠ starts a (number m) ∧ LinkResolve.Sooner (some (place p)) (place o) (place y)) := by
  obtain ⟨some_,one,stored,rest⟩ := b.listed k e entry
  cases many : ProviderPick.several e with
  | true =>
    rw [ite_eq_left many] at rest
    obtain ⟨ps,row,any,each,all⟩ := rest
    obtain ⟨m,run,⟨q,mem,eq⟩,first⟩ := ProviderPick.pick_first b.ready b.plain stored some_ many i (b.within _ p here) row any
      (fun q mem => by obtain ⟨⟨o,hq,_⟩,_⟩ := each q mem; exact b.within _ o (b.sub _ _ hq))
    have head := each q mem
    rw [eq] at head
    obtain ⟨o,hq,x⟩ := head.1
    refine ⟨m,o,run,hq,x,head,fun j y hj hy => ?_⟩
    obtain ⟨n,le,same,hn⟩ := Gives.head ⟨y,hj,hy⟩
    obtain ⟨z,hz,_⟩ := hn.1
    obtain ⟨q',mem',num⟩ := all n hn
    rcases first q' mem' with e | before
    · have e : n = number m := by rw [← num,e]
      subst e
      rcases Nat.lt_or_eq_of_le le with lt | e
      · exact .inr (.inl ⟨same.symm,lt⟩)
      · rw [← e,hq] at hj
        exact .inl (Option.some.inj hj).symm
    · by_cases beside : starts a j = starts a (number m)
      · have : n = number m := by
          rcases Nat.lt_trichotomy n (number m) with lt | e | lt
          · exact (head.2 n lt (same.trans beside) hn.1).elim
          · exact e
          · exact (hn.2 _ lt (beside.symm.trans same.symm) head.1).elim
        subst this
        rcases Nat.lt_or_eq_of_le le with lt | e
        · exact .inr (.inl ⟨same.symm,lt⟩)
        · rw [← e,hq] at hj
          exact .inl (Option.some.inj hj).symm
      · have soon : LinkResolve.Sooner (some (place p)) (place o) (place z) := s.sooner here (b.sub _ _ hq) (b.sub _ _ hz) (by
          rw [num] at before
          unfold ProviderPick.Sooner at before
          rw [b.order] at before
          have size : (ProviderPick.scan a.base.order).rank.val.length = t.order.rank.val.length := by rw [b.order]; rfl
          exact (ScanReach.less_before _ _ _ _ (by rw [size]; exact b.within _ _ (b.sub _ _ hq)) (by rw [size]; exact b.within _ _ (b.sub _ _ hz))).mpr before)
        have unit := s.within _ _ _ _ (b.sub _ _ hz) (b.sub _ _ hj) same
        refine .inr (.inr ⟨rfl,beside,soon.slide unit ((s.shelf _ _ _ _ (b.sub _ _ hz) (b.sub _ _ hj) unit).mp same) fun ⟨u,sh⟩ => ?_⟩)
        exact beside (same.symm.trans ((s.shelf _ _ _ _ (b.sub _ _ hq) (b.sub _ _ hz) u).mpr sh).symm)
  | false =>
    rw [ite_eq_right (by simp [many])] at rest
    obtain ⟨head,all⟩ := rest
    obtain ⟨o,hq,x⟩ := head.1
    refine ⟨_,o,(ProviderPick.pick_only stored some_ many i).1,hq,x,head,fun j y hj hy => ?_⟩
    obtain ⟨n,le,same,hn⟩ := Gives.head ⟨y,hj,hy⟩
    rw [all n hn] at le same
    rcases Nat.lt_or_eq_of_le le with lt | e
    · exact .inr (.inl ⟨same.symm,lt⟩)
    · rw [← e,hq] at hj
      exact .inl (Option.some.inj hj).symm

/-- From a member with another one behind it, the pick stays in the archive. -/
theorem own_archive {t : Table} (b : Built a t) (s : Seated a us place) {k i m j : Nat} {p o : Object} (here : a.file i = some p) (there : a.member m = some o)
    (first : ∀ j y, a.member j = some y → (∃ x ∈ y.defs, x.key = k) → y = o ∨ (starts a j = starts a m ∧ m < j) ∨
      (starts a j ≠ starts a m ∧ LinkResolve.Sooner (some (place p)) (place o) (place y))) (later : Later a k i j) : starts a m = starts a i := by
  obtain ⟨_,⟨y,hj,hy⟩,_,same,_⟩ := later
  rcases first j y hj hy with rfl | ⟨e,_⟩ | ⟨apart,soon⟩
  · cases s.same (b.sub _ _ hj) (b.sub _ _ there); exact same
  · exact e.symm.trans same
  · refine (apart ?_).elim
    have hy := b.sub _ _ hj
    have ho := b.sub _ _ there
    have unit := s.within _ _ _ _ hy here same
    have shelf := (s.shelf _ _ _ _ hy here unit).mp same
    simp only [LinkResolve.Sooner,Place.group,Place.Lt] at soon
    have u : (place o).unit = (place y).unit := by split at soon <;> split at soon <;> split at soon <;> omega
    have sh : (place o).shelf = (place y).shelf := by split at soon <;> split at soon <;> split at soon <;> omega
    exact ((s.shelf _ _ _ _ ho hy u).mpr sh).symm

/-- Where a demand of a file leads: to the next member of its own archive, or else to the pick. -/
theorem Built.leads {t : Table} (b : Built a t) (s : Seated a us place) {d : Demand} {e : Name} {i : Std.Usize} {p : Object}
    (entry : a.entry d.ref.key = some e) (here : a.file i.val = some p) :
    ∃ m o j c, t.pick e i = ok m ∧ a.member (number m) = some o ∧ a.member j = some c ∧ chosen a p d = c ∧ Gives a d.ref.key (number m) ∧ Gives a d.ref.key j ∧
      ((Later a d.ref.key i.val j ∧ starts a (number m) = starts a i.val) ∨ ((∀ n, ¬Later a d.ref.key i.val n) ∧ j = number m)) ∧ Heads a d.ref.key (number m) ∧
      ∀ j y, a.member j = some y → (∃ x ∈ y.defs, x.key = d.ref.key) → y = o ∨ (starts a j = starts a (number m) ∧ number m < j) ∨
        (ProviderPick.several e = true ∧ starts a j ≠ starts a (number m) ∧ LinkResolve.Sooner (some (place p)) (place o) (place y)) := by
  obtain ⟨m,o,run,ho,has,head,first⟩ := b.pick s entry here
  by_cases later : ∃ j, Later a d.ref.key i.val j
  · obtain ⟨j,later⟩ := later
    obtain ⟨y,hj,_⟩ := later.2.1
    exact ⟨m,o,j,y,run,ho,hj,chosen_later s here later hj,⟨o,ho,has⟩,later.2.1,
      .inl ⟨later,own_archive b s here ho (fun j y hj hy => (first j y hj hy).imp id (Or.imp id (·.2))) later⟩,head,first⟩
  · have alone := fun j h => later ⟨j,h⟩
    exact ⟨m,o,number m,o,run,ho,ho,chosen_eq s here entry (by rw [← b.steady _ _ _ _ entry here]; exact run) ho alone,⟨o,ho,has⟩,⟨o,ho,has⟩,.inr ⟨alone,rfl⟩,head,first⟩

/-- No other member with the name comes sooner. If the file is no member, `out` says that no archive has its place. -/
theorem Built.ahead {t : Table} (b : Built a t) (s : Seated a us place) {d : Demand} {e : Name} {i : Std.Usize} {p : Object}
    (entry : a.entry d.ref.key = some e) (here : a.file i.val = some p)
    (out : a.member i.val = none → ∀ j y, a.member j = some y → ¬((place y).unit = (place p).unit ∧ (place y).shelf = (place p).shelf))
    {j : Nat} {y : Object} (hj : a.member j = some y) (hy : ∃ x ∈ y.defs, x.key = d.ref.key) :
    y = chosen a p d ∨ LinkResolve.Ahead (some (place p)) (place (chosen a p d)) (place y) := by
  obtain ⟨m,o,n,c,_,ho,hc,chose,_,_,which,_,first⟩ := b.leads s entry here
  have fy := b.sub _ _ hj
  have fo := b.sub _ _ ho
  have fc := b.sub _ _ hc
  -- Two files of one archive are on one shelf, in the order of their numbers.
  have shelf {i j p q} (hi : a.file i = some p) (hj : a.file j = some q) : starts a i = starts a j ↔ (place p).unit = (place q).unit ∧ (place p).shelf = (place q).shelf :=
    ⟨fun h => ⟨s.within _ _ _ _ hi hj h,(s.shelf _ _ _ _ hi hj (s.within _ _ _ _ hi hj h)).mp h⟩,fun ⟨u,h⟩ => (s.shelf _ _ _ _ hi hj u).mpr h⟩
  have row {i j p q} (hi : a.file i = some p) (hj : a.file j = some q) (h : starts a i = starts a j) : i < j ↔ (place p).row < (place q).row := by
    obtain ⟨u,v⟩ := (shelf hi hj).mp h
    rw [s.index _ _ _ _ hi hj]
    simp only [Place.Lt]; omega
  rw [chose]
  rcases which with ⟨later,own⟩ | ⟨alone,rfl⟩
  · by_cases same : starts a j = starts a i.val
    · have r1 := (row here fc later.2.2.2.1.symm).mp later.2.2.1
      obtain ⟨u1,v1⟩ := (shelf fc here).mp later.2.2.2.1
      obtain ⟨u2,v2⟩ := (shelf fy here).mp same
      rcases Nat.lt_trichotomy j n with lt | e | lt
      · refine .inr ?_
        unfold LinkResolve.Ahead LinkResolve.Place.Turn
        rw [ite_eq_left ⟨by omega,by omega⟩]
        dsimp only
        rw [ite_eq_left ⟨u1,v1⟩]
        have : ¬i.val < j := fun h => later.2.2.2.2 j h lt same ⟨y,hj,hy⟩
        have := row here fy same.symm
        exact .inl ⟨r1,.inl (by omega)⟩
      · subst e; exact .inl (Option.some.inj (hj.symm.trans hc))
      · refine .inr ?_
        unfold LinkResolve.Ahead LinkResolve.Place.Turn
        rw [ite_eq_left ⟨by omega,by omega⟩]
        dsimp only
        rw [ite_eq_left ⟨u1,v1⟩]
        exact .inl ⟨r1,.inr ((row fc fy (later.2.2.2.1.trans same.symm)).mp lt)⟩
    · refine .inr ?_
      obtain ⟨u1,v1⟩ := (shelf fc here).mp later.2.2.2.1
      have ne := mt (shelf fy here).mpr same
      unfold LinkResolve.Ahead
      rw [ite_eq_right (by omega)]
      simp only [LinkResolve.Sooner,Place.group,Place.Lt]
      split_ifs <;> omega
  · cases Option.some.inj (hc.symm.trans ho)
    rcases first j y hj hy with e | ⟨same,lt⟩ | ⟨_,apart,soon⟩
    · exact .inl e
    · refine .inr ?_
      obtain ⟨u1,v1⟩ := (shelf fy fo).mp same
      have r1 := (row fo fy same.symm).mp lt
      unfold LinkResolve.Ahead LinkResolve.Place.Turn
      rw [ite_eq_left ⟨u1.symm,v1.symm⟩]
      dsimp only
      split
      · rename_i own
        have own_ : starts a j = starts a i.val := (shelf fy here).mpr ⟨by omega,by omega⟩
        cases mem : a.member i.val with
        | none => exact (out mem j y hj ⟨by omega,by omega⟩).elim
        | some p' =>
          have : ¬i.val < j := fun h => by
            obtain ⟨n,_,l⟩ := Later.find mem ⟨y,hj,hy⟩ h own_
            exact alone n l
          have := row here fy own_.symm
          exact .inr ⟨by omega,by omega,r1⟩
      · exact r1
    · refine .inr ?_
      unfold LinkResolve.Ahead
      rw [ite_eq_right fun ⟨u,v⟩ => apart ((shelf fy fo).mpr ⟨u.symm,v.symm⟩)]
      exact soon

theorem dup_total (e : Name) : ∃ b, e.dup = ok b := by
  unfold bald_resolve_lazy_table.EntryRef.dup bald_resolve_lazy_buffers.NameOrdinal.dup
  simp only [core.num.nonzero.NonZero.get,bind_ok,lift]
  exact ⟨_,rfl⟩

/-- A name that the table has for one archive has all members there. -/
theorem Built.lone {t : Table} (b : Built a t) {k : Nat} {e : Name} (entry : a.entry k = some e) (one : ProviderPick.several e = false)
    {i j : Nat} (gi : Gives a k i) (gj : Gives a k j) : starts a i = starts a j := by
  obtain ⟨_,_,_,rest⟩ := b.listed k e entry
  rw [ite_eq_right (by simp [one])] at rest
  obtain ⟨n,_,h1,h2⟩ := gi.head
  obtain ⟨m,_,h3,h4⟩ := gj.head
  exact h1.symm.trans ((congrArg (starts a) ((rest.2 n h2).trans (rest.2 m h4).symm)).trans h3)

/-- A name that one archive has once has one member. -/
theorem Built.single {t : Table} (b : Built a t) {k : Nat} {e : Name} (entry : a.entry k = some e) (one : ProviderPick.several e = false) (single : e.dup = ok false)
    {i j : Nat} (gi : Gives a k i) (gj : Gives a k j) : i = j := by
  exact b.twins _ _ entry single i j gi gj (b.lone entry one gi gj)

/-- No archive has a name in two members. -/
def Once (a : Archives) : Prop := ∀ k e, a.entry k = some e → e.dup = ok false

/-- Then the pick is the chosen member, and any other one is in an archive that comes later. -/
theorem Built.once {t : Table} (b : Built a t) (s : Seated a us place) (once : Once a) {d : Demand} {e : Name} {i : Std.Usize} {p : Object}
    (entry : a.entry d.ref.key = some e) (here : a.file i.val = some p) :
    ∃ m o, t.pick e i = ok m ∧ a.member (number m) = some o ∧ (∃ x ∈ o.defs, x.key = d.ref.key) ∧ chosen a p d = o ∧
      ∀ j y, a.member j = some y → (∃ x ∈ y.defs, x.key = d.ref.key) → y = o ∨
        (ProviderPick.several e = true ∧ LinkResolve.Sooner (some (place p)) (place o) (place y)) := by
  obtain ⟨m,o,run,ho,has,_,first⟩ := b.pick s entry here
  have one {j y} (hj : a.member j = some y) (hy : ∃ x ∈ y.defs, x.key = d.ref.key) (same : starts a j = starts a (number m)) : y = o := by
    cases b.twins _ _ entry (once _ _ entry) j _ ⟨y,hj,hy⟩ ⟨o,ho,has⟩ same
    exact Option.some.inj (hj.symm.trans ho)
  refine ⟨m,o,run,ho,has,?_,fun j y hj hy => ?_⟩
  · by_cases later : ∃ j, Later a d.ref.key i.val j
    · obtain ⟨j,later⟩ := later
      obtain ⟨y,hj,hy⟩ := later.2.1
      rw [chosen_later s here later hj]
      exact one hj hy (later.2.2.2.1.trans (own_archive b s here ho (fun j y hj hy => (first j y hj hy).imp id (Or.imp id (·.2))) later).symm)
    · exact chosen_eq s here entry (by rw [← b.steady _ _ _ _ entry here]; exact run) ho fun j h => later ⟨j,h⟩
  · rcases first j y hj hy with h | ⟨same,_⟩ | ⟨many,_,soon⟩
    · exact .inl h
    · exact .inl (one hj hy same)
    · exact .inr ⟨many,soon⟩
end

/-- The table and the flags record that these files are loaded. The drain
writes both, the table through atomics. -/
structure At (a : Archives) (t : Table) (live : List Object) (flags : Slice Bool) : Prop extends Built a t where
  bytes : ∀ k (q : Entry), a.entry k = some q.entry → Records t q live k
  inside : ∀ i o, a.member i = some o → i < flags.val.length
  flag : ∀ i o, a.member i = some o → (flags.val[i]? = some true ↔ o ∈ live)

/-- An entry of the queue, with the file and the demand that it is for. The
Rust queue has only the entry. -/
structure Slot where
  user : Object
  demand : Demand
  entry : Entry

/-- Several archives have the name. -/
def Several (a : Archives) (k : Nat) : Prop := ∃ e, a.entry k = some e ∧ ProviderPick.several e = true

/-- What the drain queues for one name of the loaded input `i`, which is `o`. -/
def Appends (a : Archives) (t : Table) (flags : Slice Bool) (own : Owners) (i : Std.Usize) (o : Object) (d : Demand) (qs : List Slot) : Prop :=
  match a.entry d.ref.key with
  | none => qs = []
  | some e => ∃ F : Type, ∃ inst : core.ops.function.FnOnce F Unit Bool, ∃ hidden b, (SeedNeeds.Unshared t e ∨ inst.call_once hidden () = ok false) ∧
      bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok b ∧
        if b then ∃ r, bald_resolve_extract_queue.QueueEntry.from_member t e i flags false = ok r ∧ qs = r.toList.map (⟨o,d,·⟩)
        else qs = [] ∧ (ProviderPick.several e = true → ∀ m c, own d.ref.key = some (m,c) →
          (∃ n, t.pick e i = ok n ∧ a.member (number n) = some m) ∨ Back a m o)

/-- What it queues for all of them. -/
inductive Appended (a : Archives) (t : Table) (flags : Slice Bool) (own : Owners) (i : Std.Usize) (o : Object) : List Demand → List Slot → Prop
  | nil : Appended a t flags own i o [] []
  | cons {d ds qs more} : Appends a t flags own i o d qs → Appended a t flags own i o ds more →
      Appended a t flags own i o (d :: ds) (qs ++ more)

/-- The demands of an object, without those of weak references. -/
def hard (o : Object) : List Demand := (demands .gnu [o]).filter fun d => !d.ref.weak

/-- A drain that reports no contested name. -/
inductive Drain (a : Archives) (start : List Object) : List Object → List Slot → Owners → List Object → Prop
  | done {live own} : Drain a start live [] own live
  | order {live queue again own result} : queue.Perm again → Drain a start live again own result → Drain a start live queue own result
  /-- A settled reference that shares a group with the archive is reported. -/
  | drop {t live flags q queue own result} : At a t live flags → q.entry.wanted t flags = ok none →
      (q.entry.after_provider = true → q.entry.in_group = true → chosen a q.user q.demand ∈ live) →
      Drain a start live queue own result → Drain a start live (q :: queue) own result
  /-- `admits` finds another owner, in an earlier unit. -/
  | refuse {t live flags q queue own result} {i : Std.Usize} {o m c} : At a t live flags → q.entry.wanted t flags = ok (some i) →
      a.member i.val = some o → Several a q.demand.ref.key → own q.demand.ref.key = some (m,c) → m ≠ o → Back a m o →
      Drain a start live queue own result → Drain a start live (q :: queue) own result
  /-- The link needs no archive that GNU ld has passed for good. -/
  | load {t live flags q queue own mid next} {i : Std.Usize} {o later flags' more result} : At a t live flags →
      q.entry.wanted t flags = ok (some i) → a.member i.val = some o → (q.user ∈ start ∨ ¬Back a o q.user) →
      (Several a q.demand.ref.key → (∀ m c, own q.demand.ref.key = some (m,c) → m = o) ∧ mid q.demand.ref.key = some (o,true)) →
      (∀ k, (k ≠ q.demand.ref.key ∨ ¬Several a k) → mid k = own k) → LinkResolve.Claimed mid o next →
      (∀ k, Several a k → Provides k o → next k ≠ none ∧ ∀ m, mid k = some (m,true) → m = o ∨ Back a m o) →
      At a later (live ++ [o]) flags' → Appended a later flags' next i o (hard o) more →
      Drain a start (live ++ [o]) (queue ++ more) next result → Drain a start live (q :: queue) own result

/-- The entry of the queue is for its demand. -/
structure Stands (a : Archives) (start : List Object) (place : Object → Place) (s : Slot) : Prop where
  user : s.user ∈ start ∨ ∃ i : Std.Usize, a.file i.val = some s.user
  plain : s.demand.upgrade = false
  entry : a.entry s.demand.ref.key = some s.entry.entry
  kind : s.entry.upgrade_common = false
  /-- If the file hides the reference, no shared library defines the name. -/
  visible : s.entry.local = false ∨ SeedNeeds.Unshared a.base s.entry.entry
  waits : s.entry.blocked = false ∧ s.entry.expression = false
  provider : ∃ m, s.entry.member = some m ∧ a.member (number m) = some (chosen a s.user s.demand)
  late : s.entry.after_provider = true → s.entry.in_group = false →
    s.user ∉ start ∧ (place (chosen a s.user s.demand)).unit < (place s.user).unit

theorem Stands.seen {a : Archives} {start : List Object} {place : Object → Place} {s : Slot} (st : Stands a start place s) {t : Table} (b : Built a t) :
    s.entry.local = false ∨ SeedNeeds.Unshared t s.entry.entry := st.visible.imp_right (b.shared _ _ st.entry).mp

noncomputable def Slot.wait (a : Archives) (s : Slot) : LinkResolve.Wait := ⟨s.user,s.demand,chosen a s.user s.demand⟩

section
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg : List Object}

/-- The table of names, as `LinkResolveClaims` sees it. -/
noncomputable def table (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) : LinkResolve.Table :=
  ⟨start,reg,us,place,Several a,chosen a⟩

theorem appends_exact {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (once : Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {d : Demand} (plain : d.upgrade = false) {qs : List Slot}
    (run : Appends a t flags own i o d qs) :
    LinkResolve.Asks (table a start reg us place) live own o d (qs.map (Slot.wait a)) ∧ ∀ q ∈ qs, Stands a start place q := by
  have file := at_.sub _ _ here
  unfold Appends at run
  cases e : a.entry d.ref.key with
  | none =>
    rw [e] at run
    subst run
    refine ⟨.absent fun y z offer => ?_,by simp⟩
    obtain ⟨j,hj⟩ := (s.members y).mp z
    obtain ⟨x,row,hit⟩ := offer.answers
    exact at_.missing _ e j ⟨y,hj,x,row,hit.1⟩
  | some n =>
    rw [e] at run
    obtain ⟨F,inst,hidden,b,own_,test,rest⟩ := run
    let q : Entry := ⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
    obtain ⟨b',test',why⟩ := DrainChoice.unmet_exact inst hidden (at_.bytes _ q e) plain own_
    cases ok_same (test'.symm.trans test)
    obtain ⟨m,p,pick,place_,offer,chose,_⟩ := at_.once s once e file
    cases b with
    | false =>
      rw [ite_eq_right (by decide)] at rest
      obtain ⟨rfl,said⟩ := rest
      refine ⟨.defined (by by_contra h; cases why.mpr h) fun many m' c own_ => ?_,by simp⟩
      obtain ⟨n',en,many⟩ := many
      rw [e] at en
      cases en
      rcases said many m' c own_ with ⟨k,run,hk⟩ | back
      · cases ok_same (pick.symm.trans run)
        exact .inl (chose.trans (Option.some.inj (place_.symm.trans hk)))
      · exact .inr (back.unit s base)
    | true =>
      rw [ite_eq_left rfl] at rest
      obtain ⟨r,made,rfl⟩ := rest
      have open_ := why.mp rfl
      obtain ⟨r',made',shape⟩ := MemberReference.queued flags false pick (at_.inside _ p place_) fun j _ => MemberReference.blocks_free (by rw [at_.order]; exact free) j i
      cases ok_same (made'.symm.trans made)
      rcases shape with ⟨on,rfl⟩ | ⟨_,q,rfl,new⟩
      · refine ⟨.loaded open_ ?_,by simp⟩
        change chosen a o d ∈ live
        rw [chose]; exact (at_.flag _ p place_).mp on
      · obtain ⟨x,row,key⟩ := offer
        refine ⟨.queued open_ ⟨p,(s.members p).mpr ⟨_,place_⟩,.inl (by decide),x,row,⟨key,.inl plain⟩,.inl plain⟩,fun q' mem => ?_⟩
        cases List.mem_singleton.mp mem
        refine ⟨.inr ⟨i,file⟩,plain,by rw [e,new.entry],new.ordinary,.inl new.visible,⟨new.waits.1,new.waits.2.2⟩,⟨m,new.member,?_⟩,fun h => ?_⟩
        · rw [chose]; exact place_
        · rw [new.waits.2.1] at h; cases h

theorem appended_exact {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (once : Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds : List Demand} {qs : List Slot}
    (run : Appended a t flags own i o ds qs) (plain : ∀ d ∈ ds, d.upgrade = false) :
    LinkResolve.AsksAll (table a start reg us place) live own o ds (qs.map (Slot.wait a)) ∧ ∀ q ∈ qs, Stands a start place q := by
  induction run with
  | nil => exact ⟨.nil,by simp⟩
  | cons one _ ih =>
    obtain ⟨a1,s1⟩ := appends_exact (start := start) (reg := reg) s once base free at_ here (plain _ (by simp)) one
    obtain ⟨a2,s2⟩ := ih fun d m => plain d (by simp [m])
    refine ⟨by rw [List.map_append]; exact .cons a1 a2,fun q m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact s1 q m
    · exact s2 q m

/-- The drain claims names as `LinkResolveClaims` describes. -/
theorem run_exact (s : Seated a us place) (once : Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false) {live result : List Object} {queue : List Slot} {own : Owners}
    (run : Drain a start live queue own result) (plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false)
    (stands : ∀ q ∈ queue, Stands a start place q) :
    Claims (table a start reg us place) live (queue.map (Slot.wait a)) own result := by
  -- What a decision says about the provider.
  have decide_ {t live flags} (at_ : At a t live flags) {q : Slot} (st : Stands a start place q) : ∃ res, q.entry.wanted t flags = ok res ∧
      (res = none → chosen a q.user q.demand ∈ live ∨ (q.entry.after_provider = true ∧ Served live q.demand)) ∧
      ∀ i, res = some i → ∀ o, a.member i.val = some o → o = chosen a q.user q.demand ∧ o ∉ live := by
    obtain ⟨m,hm,place_⟩ := st.provider
    obtain ⟨res,run,shape,why⟩ := DrainChoice.wanted_exact (at_.bytes _ q.entry st.entry) at_.plain st.plain st.kind (st.seen at_.toBuilt) hm flags (at_.inside _ _ place_)
    refine ⟨res,run,fun none_ => ?_,fun i some_ o ho => ?_⟩
    · rcases why.mp none_ with (h | ⟨h | h,served⟩) | h
      · rw [st.waits.1] at h; cases h
      · exact .inr ⟨h,served⟩
      · rw [st.waits.2] at h; cases h
      · exact .inl ((at_.flag _ _ place_).mp h)
    · subst some_
      obtain ⟨j,e,num⟩ := shape.resolve_left (by simp)
      cases e
      rw [num,place_] at ho
      cases ho
      exact ⟨rfl,fun h => by cases why.mpr (.inr ((at_.flag _ _ place_).mpr h))⟩
  induction run with
  | done => exact .done
  | order same _ ih => exact .order (same.map _) (ih fun q m => stands q (same.mem_iff.mpr m))
  | @drop t live flags q queue own result at_ gone quiet _ ih =>
    have st := stands q (by simp)
    have rest := ih fun q m => stands q (by simp [m])
    obtain ⟨res,run,none_,_⟩ := decide_ at_ st
    cases ok_same (run.symm.trans gone)
    rcases none_ rfl with h | ⟨after,served⟩
    · exact .drop h rest
    · cases g : q.entry.in_group with
      | true => exact .drop (quiet after g) rest
      | false =>
        obtain ⟨out,back⟩ := st.late after g
        exact .late out back served rest
  | @refuse t live flags q queue own result i o m c at_ want here many owned other back _ ih =>
    have rest := ih fun q m => stands q (by simp [m])
    obtain ⟨res,run,_,some_⟩ := decide_ at_ (stands q (by simp))
    cases ok_same (run.symm.trans want)
    obtain ⟨rfl,_⟩ := some_ i rfl o here
    exact .refuse many owned other (back.unit s base) rest
  | @load t live flags q queue own mid next i o later flags' more result at_ want here onward granted keep claimed claims at' grown _ ih =>
    have st := stands q (by simp)
    obtain ⟨res,run,_,some_⟩ := decide_ at_ st
    cases ok_same (run.symm.trans want)
    obtain ⟨rfl,fresh⟩ := some_ i rfl o here
    have z : Lazy us (chosen a q.user q.demand) := (s.members _).mpr ⟨_,here⟩
    obtain ⟨asks,new⟩ := appended_exact (start := start) (reg := reg) s once base free at' here grown fun d m => by
      obtain ⟨ask,_⟩ : d ∈ demands .gnu [chosen a q.user q.demand] ∧ d.ref.weak = false := by simpa [hard] using m
      exact plain _ z d ask
    have rest := ih fun q' m => by
      rcases List.mem_append.mp m with m | m
      · exact stands q' (by simp [m])
      · exact new q' m
    rw [List.map_append] at rest
    refine .load fresh ?_ granted keep claimed (fun k many has => ⟨(claims k many has).1,fun m h => ((claims k many has).2 m h).imp id (·.unit s base)⟩) asks rest
    rcases onward with h | h
    · exact .inl h
    · rcases st.user with u | ⟨j,hj⟩
      · exact .inl u
      · refine .inr (Nat.le_of_not_lt fun lt => h ⟨i,j,at_.sub _ _ here,hj,?_⟩)
        rw [s.back base (at_.sub _ _ here) hj]
        exact congrArg ok (decide_eq_true lt)

/-- The command around the drain: its named files `reg`, for names without a
tentative definition. No name comes from the command line alone. -/
structure Command (a : Archives) (start : List Object) (us : List (List Shelf)) (reg xs : List Object) (place : Object → Place) : Prop where
  distinct : (us.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ us.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ reg ↔ o ∈ start ∨ ∃ u ∈ us, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  placed : ∀ (k : Nat) u (j : Nat) (b : Shelf) (r : Nat) o, us[k]? = some u → u[j]? = some b → b.rows[r]? = some o → place o = ⟨k,j,r⟩
  files : ∀ o ∈ reg ++ xs, o ∉ start → ∃ i : Std.Usize, a.file i.val = some o
  plain : ∀ o, o ∈ reg ∨ Lazy us o ∨ o ∈ xs → ∀ d ∈ demands .gnu [o], d.upgrade = false
  quiet : ∀ p ∈ start, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d → ∀ y, Lazy us y → ¬Offers .gnu d y
  early : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → Served reg d → ∃ g ∈ reg, (∃ x ∈ g.defs, LinkResolve.Answers d x) ∧
    (g ∈ start ∨ ∀ y, Lazy us y → Offers .gnu d y → (place g).Lt (place y))

/-- A shelf of the command has the files with its place. -/
theorem Command.spot {xs : List Object} (c : Command a start us reg xs place) {u : List Shelf} {b : Shelf} {o : Object} (mu : u ∈ us) (mb : b ∈ u) (mo : o ∈ b.rows) :
    ∃ v, us[(place o).unit]? = some v ∧ v[(place o).shelf]? = some b := by
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mu
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mb
  obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp mo
  rw [c.placed k u j b r o hk hj hr]
  exact ⟨u,hk,hj⟩

/-- No archive has the place of a named file. -/
theorem Command.outside {xs : List Object} (c : Command a start us reg xs place) {p y : Object} (mp : p ∈ reg) (out : p ∉ start) (z : Lazy us y) :
    ¬((place y).unit = (place p).unit ∧ (place y).shelf = (place p).shelf) := by
  rintro ⟨u,v⟩
  obtain ⟨w,mw,b,mb,kind,mo⟩ := ((c.named p).mp mp).resolve_left out
  obtain ⟨w',mw',b',mb',kind',mo'⟩ := z
  obtain ⟨x,h1,h2⟩ := c.spot mw mb mo
  obtain ⟨x',h3,h4⟩ := c.spot mw' mb' mo'
  rw [u,h1] at h3; cases h3
  rw [v,h2] at h4; cases h4
  rw [kind] at kind'; cases kind'

/-- Two members of one archive are the same if they have a name that the table does not mark. -/
theorem Command.alone {xs : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (base : Built a a.base) {d : Demand}
    {u : List Shelf} {b : Shelf} (mu : u ∈ us) (mb : b ∈ u) (kind : b.required = false) {o y : Object} (mo : o ∈ b.rows) (my : y ∈ b.rows)
    (go : Offers .gnu d o) (gy : Offers .gnu d y) (single : ∀ e, a.entry d.ref.key = some e → e.dup = ok false) : o = y := by
  obtain ⟨i,hi⟩ := (s.members o).mp ⟨u,mu,b,mb,kind,mo⟩
  obtain ⟨j,hj⟩ := (s.members y).mp ⟨u,mu,b,mb,kind,my⟩
  obtain ⟨x,rx,kx⟩ := go.answers
  obtain ⟨w,rw_,kw⟩ := gy.answers
  cases e : a.entry d.ref.key with
  | none => exact (base.missing _ e i ⟨o,hi,x,rx,kx.1⟩).elim
  | some n =>
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mu
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp mb
    obtain ⟨r,hr⟩ := List.mem_iff_getElem?.mp mo
    obtain ⟨q,hq⟩ := List.mem_iff_getElem?.mp my
    have po := c.placed k u l b r o hk hl hr
    have py := c.placed k u l b q y hk hl hq
    have same := (s.shelf i j o y (base.sub _ _ hi) (base.sub _ _ hj) (by rw [po,py])).mpr (by rw [po,py])
    cases base.twins _ _ e (single n e) i j ⟨o,hi,x,rx,kx.1⟩ ⟨y,hj,w,rw_,kw.1⟩ same
    exact Option.some.inj (hi.symm.trans hj)

theorem Command.right {xs : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (once : Once a) (base : Built a a.base) :
    (table a start reg us place).Right xs := by
  have picks {p} (mp : p ∈ reg ++ xs) {d} (ask : d ∈ demands .gnu [p]) (hard : d.ref.weak = false) (open_ : ¬Served reg d) {y} (z : Lazy us y)
      (offer : Offers .gnu d y) : p ∉ start ∧ Lazy us (chosen a p d) ∧ Offers .gnu d (chosen a p d) ∧
        (y = chosen a p d ∨ (Several a d.ref.key ∧ LinkResolve.Sooner (some (place p)) (place (chosen a p d)) (place y))) := by
    have out : p ∉ start := fun st => c.quiet p st d ask hard open_ y z offer
    have plain := c.plain p ((List.mem_append.mp mp).imp id .inr) d ask
    obtain ⟨i,hi⟩ := c.files p mp out
    obtain ⟨j,hj⟩ := (s.members y).mp z
    obtain ⟨x,row,hit⟩ := offer.answers
    cases e : a.entry d.ref.key with
    | none => exact (base.missing _ e j ⟨y,hj,x,row,hit.1⟩).elim
    | some n =>
      obtain ⟨m,o,run,ho,⟨w,rw_,key⟩,chose,first⟩ := base.once s once e hi
      rw [chose]
      refine ⟨out,(s.members o).mpr ⟨_,ho⟩,⟨.inl (by decide),w,rw_,⟨key,.inl plain⟩,.inl plain⟩,?_⟩
      exact (first j y hj ⟨x,row,hit.1⟩).imp id fun ⟨many,soon⟩ => ⟨⟨n,e,many⟩,soon⟩
  refine ⟨c.distinct,c.named,c.placed,fun p mp => c.plain p ((List.mem_append.mp mp).imp id .inr),?_,c.early,?_,?_⟩
  · intro u mu b mb kind p mp d ask y my offer o mo offer'
    exact c.alone s base mu mb kind mo my offer' offer (once _)
  · intro p mp d ask hard open_ y z offer
    obtain ⟨out,pz,po,which⟩ := picks mp ask hard open_ z offer
    exact ⟨pz,po,which.imp id fun h => .inr ⟨out,h.2⟩⟩
  · intro p mp d ask hard open_ one y z offer
    exact (picks mp ask hard open_ z offer).2.2.2.resolve_right fun h => one h.1

/-- More than one member has the name. -/
def Shared (a : Archives) (k : Nat) : Prop := ∃ e, a.entry k = some e ∧ (ProviderPick.several e = true ∨ e.dup = ok true)

/-- The table of names for the scan. Members of one archive can have the same name. -/
noncomputable def wide (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) : LinkResolve.Table :=
  ⟨start,reg,us,place,Shared a,chosen a⟩

theorem Command.ordered {xs : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (base : Built a a.base) (own : ∀ y ∈ xs, Lazy us y) :
    (wide a start reg us place).Ordered xs := by
  have picks {p} (mp : p ∈ reg ++ xs) {d} (ask : d ∈ demands .gnu [p]) (hard : d.ref.weak = false) (open_ : ¬Served reg d) {y} (z : Lazy us y)
      (offer : Offers .gnu d y) : p ∉ start ∧ Lazy us (chosen a p d) ∧ Offers .gnu d (chosen a p d) ∧
        (y = chosen a p d ∨ LinkResolve.Ahead (some (place p)) (place (chosen a p d)) (place y)) ∧ (¬Shared a d.ref.key → y = chosen a p d) := by
    have out : p ∉ start := fun st => c.quiet p st d ask hard open_ y z offer
    have plain := c.plain p ((List.mem_append.mp mp).imp id .inr) d ask
    obtain ⟨i,hi⟩ := c.files p mp out
    obtain ⟨j,hj⟩ := (s.members y).mp z
    obtain ⟨x,row,hit⟩ := offer.answers
    cases e : a.entry d.ref.key with
    | none => exact (base.missing _ e j ⟨y,hj,x,row,hit.1⟩).elim
    | some n =>
      obtain ⟨m,o,r,g,run,ho,hr,chose,_,⟨g',hg',w,rw_,key⟩,_⟩ := base.leads s e hi
      cases Option.some.inj (hr.symm.trans hg')
      have outside (none_ : a.member i.val = none) (j y) (hj : a.member j = some y) : ¬((place y).unit = (place p).unit ∧ (place y).shelf = (place p).shelf) := by
        have notLazy : ¬Lazy us p := fun z => by
          obtain ⟨i',h⟩ := (s.members p).mp z
          cases s.same (base.sub _ _ h) hi
          rw [h] at none_; cases none_
        rcases List.mem_append.mp mp with mr | mx
        · exact c.outside mr out ((s.members y).mpr ⟨j,hj⟩)
        · exact (notLazy (own p mx)).elim
      have ahead := base.ahead s e hi outside hj ⟨x,row,hit.1⟩
      refine ⟨out,(s.members _).mpr ⟨r,by rw [chose]; exact hr⟩,?_,ahead,fun one => ?_⟩
      · rw [chose]; exact ⟨.inl (by decide),w,rw_,⟨key,.inl plain⟩,.inl plain⟩
      · rw [chose]
        have no (h) := one ⟨n,e,h⟩
        have flag : n.dup = ok false := by
          obtain ⟨b,hb⟩ := dup_total n
          cases b with
          | false => exact hb
          | true => exact (no (.inr hb)).elim
        cases base.single e (by cases h : ProviderPick.several n with | false => rfl | true => exact (no (.inl h)).elim) flag ⟨y,hj,x,row,hit.1⟩ ⟨g,hr,w,rw_,key⟩
        exact Option.some.inj (hj.symm.trans hr)
  have open_ {p} (mp : p ∈ reg ++ xs) {d} (ask : d ∈ demands .gnu [p]) (hard : d.ref.weak = false) (late : ¬LinkResolve.Early (wide a start reg us place) d) :
      ¬Served reg d := fun served => late (c.early p mp d ask hard served)
  refine ⟨c.distinct,c.named,c.placed,?_,?_⟩
  · intro p mp d ask hard late y z offer
    obtain ⟨out,pz,po,which,_⟩ := picks mp ask hard (open_ mp ask hard late) z offer
    exact ⟨pz,po,which.imp id fun h => .inr ⟨out,h⟩⟩
  · intro p mp d ask hard late _ one y z offer
    exact (picks mp ask hard (open_ mp ask hard late) z offer).2.2.2.2 one

/-- A drain that reports no contested name loads the members that the
reference linker loads as it goes through the archives and groups of the
command. The queue starts with every open reference of the named files. -/
theorem drain_exact {xs linked : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (once : Once a) (base : Built a a.base) (free : a.base.order.skip_backward = false)
    {queue : List Slot} {own : Owners} (empty : ∀ k, own k = none) (run : Drain a start reg queue own (reg ++ xs))
    (stands : ∀ q ∈ queue, Stands a start place q ∧ q.user ∈ reg ∧ q.demand ∈ demands .gnu [q.user] ∧ q.demand.ref.weak = false ∧ ¬Served reg q.demand)
    (covers : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d → a.entry d.ref.key ≠ none →
      ∃ q ∈ queue, q.user = p ∧ q.demand = d) (reference : Links start us linked) (o : Object) : o ∈ linked ↔ o ∈ reg ++ xs := by
  have right := c.right s once base
  refine (run_exact (reg := reg) s once base free run (fun o z => c.plain o (.inr (.inl z))) fun q m => (stands q m).1).exact right empty ?_ ?_ reference o
  · intro w m
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨st,user,ask,hard,open_⟩ := stands q mq
    obtain ⟨m,_,hm⟩ := st.provider
    have z : Lazy us (chosen a q.user q.demand) := (s.members _).mpr ⟨_,hm⟩
    refine ⟨user,ask,hard,open_,rfl,z,?_⟩
    obtain ⟨_,one,_,rest⟩ := base.listed _ _ st.entry
    obtain ⟨j,y,hj,x,row,key⟩ : ∃ j, Gives a q.demand.ref.key j := by
      by_cases many : ProviderPick.several q.entry.entry
      · rw [ite_eq_left many] at rest
        obtain ⟨ps,_,any,each,_⟩ := rest
        obtain ⟨p,mp⟩ := List.exists_mem_of_ne_nil _ any
        exact ⟨_,(each p mp).1⟩
      · rw [ite_eq_right many] at rest
        exact ⟨_,rest.1.1⟩
    exact (right.sooner _ (by exact List.mem_append_left _ user) _ ask hard open_ y ((s.members y).mpr ⟨j,hj⟩)
      ⟨.inl (by decide),x,row,⟨key,.inl st.plain⟩,.inl st.plain⟩).2.1
  · intro p mp d ask hard open_ ⟨y,z,offer⟩
    have known : a.entry d.ref.key ≠ none := fun e => by
      obtain ⟨j,hj⟩ := (s.members y).mp z
      obtain ⟨x,row,hit⟩ := offer.answers
      exact base.missing _ e j ⟨y,hj,x,row,hit.1⟩
    obtain ⟨q,mq,e1,e2⟩ := covers p mp d ask hard open_ known
    exact ⟨_,List.mem_map.mpr ⟨q,mq,rfl⟩,e1,e2⟩
end

#print axioms run_exact
#print axioms drain_exact
end DrainRun
