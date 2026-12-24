import DrainChoice
import LinkResolveClaims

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
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist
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

/-- The table lists the providers of a name: the only one in the entry
itself, or all of them in a row if several archives have one. -/
def Listed (a : Archives) (t : Table) (k : Nat) (e : Name) : Prop :=
  0 < ProviderPick.label e ∧ ∃ one, ProviderPick.stored t e = some one ∧
    if ProviderPick.several e then
      ∃ ps, ProviderPick.row t (ProviderPick.label e) = some ps ∧ ps.val ≠ [] ∧
        (∀ p ∈ ps.val, Gives a k (number p.member)) ∧ ∀ i, Gives a k i → ∃ p ∈ ps.val, number p.member = i
    else Gives a k (number one.any_member) ∧ ∀ i, Gives a k i → i = number one.any_member

/-- The table was built from these archives, and the drain changes only the bytes. -/
structure Built (a : Archives) (t : Table) : Prop where
  plain : t.default_guards.entries = []
  free : t.order.skip_backward = false
  ready : ProviderPick.Ready t t.order.rank.val.length
  within : ∀ i o, a.file i = some o → i < t.order.rank.val.length
  sub : ∀ i o, a.member i = some o → a.file i = some o
  missing : ∀ k, a.entry k = none → ∀ i, ¬Gives a k i
  listed : ∀ k e, a.entry k = some e → Listed a t k e
  order : t.order = a.base.order
  steady : ∀ e i, t.pick e i = a.base.pick e i

/-- The ranks of the table give the places of the command. -/
structure Seated (a : Archives) (us : List (List Shelf)) (place : Object → Place) : Prop where
  members : ∀ o, Lazy us o ↔ ∃ i, a.member i = some o
  unit : ∀ i j p q, a.file i = some p → a.file j = some q →
    (ScanReach.rankOf (ProviderPick.scan a.base.order) i < ScanReach.rankOf (ProviderPick.scan a.base.order) j ↔ (place p).unit < (place q).unit)
  shelf : ∀ i j p q, a.file i = some p → a.file j = some q → (place p).unit = (place q).unit →
    (ScanReach.startOf (ProviderPick.scan a.base.order) i = ScanReach.startOf (ProviderPick.scan a.base.order) j ↔ (place p).shelf = (place q).shelf)
  index : ∀ i j p q, a.file i = some p → a.file j = some q → (i < j ↔ (place p).Lt (place q))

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

theorem Seated.back (s : Seated a us place) (b : Built a a.base) {m o : Object} {i j : Std.Usize} (hi : a.file i.val = some m)
    (hj : a.file j.val = some o) : a.base.order.backward i j = ok (decide ((place m).unit < (place o).unit)) := by
  have := ScanReach.backward_exact (ProviderPick.scan a.base.order) b.ready.gnu i j (b.within _ m hi) (b.within _ o hj)
  refine Eq.trans this (congrArg ok ?_)
  exact decide_eq_decide.mpr (s.unit _ _ m o hi hj)

theorem Back.unit (s : Seated a us place) (b : Built a a.base) {m o : Object} (h : Back a m o) : (place m).unit < (place o).unit := by
  obtain ⟨i,j,hi,hj,run⟩ := h
  have := ok_same ((s.back b hi hj).symm.trans run)
  simpa using this

open Classical in
/-- The member that the table picks for a demand of a file. -/
noncomputable def chosen (a : Archives) (p : Object) (d : Demand) : Object :=
  if h : ∃ o, ∃ (i : Std.Usize) (e : Name) (m : MemberReference.Member), a.file i.val = some p ∧ a.entry d.ref.key = some e ∧
      a.base.pick e i = ok m ∧ a.member (number m) = some o then h.choose else p

theorem chosen_eq (s : Seated a us place) {p o : Object} {d : Demand} {i : Std.Usize} {e : Name} {m : MemberReference.Member}
    (hi : a.file i.val = some p) (he : a.entry d.ref.key = some e) (run : a.base.pick e i = ok m) (hm : a.member (number m) = some o) :
    chosen a p d = o := by
  have h : ∃ o, ∃ (i : Std.Usize) (e : Name) (m : MemberReference.Member), a.file i.val = some p ∧ a.entry d.ref.key = some e ∧
      a.base.pick e i = ok m ∧ a.member (number m) = some o := ⟨o,i,e,m,hi,he,run,hm⟩
  unfold chosen
  rw [dite_eq_left h]
  obtain ⟨i',e',m',hi',he',run',hm'⟩ := h.choose_spec
  have same : i' = i := (UScalar.eq_equiv _ _).mpr (s.same hi' hi)
  subst same
  rw [he] at he'
  cases he'
  cases ok_same (run.symm.trans run')
  exact Option.some.inj (hm'.symm.trans hm)

/-- A reference leads to a member that defines the name, and no other member comes sooner. -/
theorem Built.pick {t : Table} (b : Built a t) (s : Seated a us place) {k : Nat} {e : Name} {i : Std.Usize} {p : Object}
    (entry : a.entry k = some e) (here : a.file i.val = some p) :
    ∃ m o, t.pick e i = ok m ∧ a.member (number m) = some o ∧ (∃ x ∈ o.defs, x.key = k) ∧
      ∀ j y, a.member j = some y → (∃ x ∈ y.defs, x.key = k) → y = o ∨
        (ProviderPick.several e = true ∧ LinkResolve.Sooner (some (place p)) (place o) (place y)) := by
  obtain ⟨some_,one,stored,rest⟩ := b.listed k e entry
  cases many : ProviderPick.several e with
  | true =>
    rw [ite_eq_left many] at rest
    obtain ⟨ps,row,any,each,all⟩ := rest
    obtain ⟨m,run,⟨q,mem,eq⟩,first⟩ := ProviderPick.pick_first b.ready b.plain stored some_ many i (b.within _ p here) row any
      (fun q mem => by obtain ⟨o,hq,_⟩ := each q mem; exact b.within _ o (b.sub _ _ hq))
    obtain ⟨o,hq,x⟩ := each q mem
    rw [eq] at hq
    refine ⟨m,o,run,hq,x,fun j y hj hy => ?_⟩
    obtain ⟨q',mem',num⟩ := all j ⟨y,hj,hy⟩
    rcases first q' mem' with e | before
    · rw [← num,e,hq] at hj
      exact .inl (Option.some.inj hj).symm
    · refine .inr ⟨rfl,s.sooner here (b.sub _ _ hq) (b.sub _ _ hj) ?_⟩
      rw [num] at before
      unfold ProviderPick.Sooner at before
      rw [b.order] at before
      have size : (ProviderPick.scan a.base.order).rank.val.length = t.order.rank.val.length := by rw [b.order]; rfl
      exact (ScanReach.less_before _ _ _ _ (by rw [size]; exact b.within _ _ (b.sub _ _ hq)) (by rw [size]; exact b.within _ _ (b.sub _ _ hj))).mpr before
  | false =>
    rw [ite_eq_right (by simp [many])] at rest
    obtain ⟨⟨o,hq,x⟩,all⟩ := rest
    refine ⟨_,o,(ProviderPick.pick_only stored some_ many i).1,hq,x,fun j y hj hy => .inl ?_⟩
    rw [all j ⟨y,hj,hy⟩,hq] at hj
    exact (Option.some.inj hj).symm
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
  | some e => ∃ F : Type, ∃ inst : core.ops.function.FnOnce F Unit Bool, ∃ hidden b,
      bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok b ∧
        if b then ∃ l r, bald_resolve_extract_queue.QueueEntry.from_member t e i flags l = ok r ∧ qs = r.toList.map (⟨o,d,·⟩)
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
  waits : s.entry.blocked = false ∧ s.entry.expression = false
  provider : ∃ m, s.entry.member = some m ∧ a.member (number m) = some (chosen a s.user s.demand)
  late : s.entry.after_provider = true → s.entry.in_group = false →
    s.user ∉ start ∧ (place (chosen a s.user s.demand)).unit < (place s.user).unit

noncomputable def Slot.wait (a : Archives) (s : Slot) : LinkResolve.Wait := ⟨s.user,s.demand,chosen a s.user s.demand⟩

section
variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg : List Object}

/-- The table of names, as `LinkResolveClaims` sees it. -/
noncomputable def table (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) : LinkResolve.Table :=
  ⟨start,reg,us,place,Several a,chosen a⟩

private theorem appends_exact {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (base : Built a a.base)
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
    obtain ⟨F,inst,hidden,b,test,rest⟩ := run
    let q : Entry := ⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
    obtain ⟨b',test',why⟩ := DrainChoice.unmet_exact inst hidden (at_.bytes _ q e) plain
    cases ok_same (test'.symm.trans test)
    obtain ⟨m,p,pick,place_,offer,_⟩ := at_.pick s e file
    have pick_ := pick
    rw [at_.steady] at pick_
    have chose : chosen a o d = p := chosen_eq s file e pick_ place_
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
      obtain ⟨l,r,made,rfl⟩ := rest
      have open_ := why.mp rfl
      obtain ⟨r',made',shape⟩ := MemberReference.queued flags l pick (at_.inside _ p place_) at_.free
      cases ok_same (made'.symm.trans made)
      rcases shape with ⟨on,rfl⟩ | ⟨_,q,rfl,new⟩
      · refine ⟨.loaded open_ ?_,by simp⟩
        change chosen a o d ∈ live
        rw [chose]; exact (at_.flag _ p place_).mp on
      · obtain ⟨x,row,key⟩ := offer
        refine ⟨.queued open_ ⟨p,(s.members p).mpr ⟨_,place_⟩,.inl (by decide),x,row,⟨key,.inl plain⟩,.inl plain⟩,fun q' mem => ?_⟩
        cases List.mem_singleton.mp mem
        refine ⟨.inr ⟨i,file⟩,plain,by rw [e,new.entry],new.ordinary,⟨new.waits.1,new.waits.2.2⟩,⟨m,new.member,?_⟩,fun h => ?_⟩
        · rw [chose]; exact place_
        · rw [new.waits.2.1] at h; cases h

private theorem appended_exact {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (base : Built a a.base)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds : List Demand} {qs : List Slot}
    (run : Appended a t flags own i o ds qs) (plain : ∀ d ∈ ds, d.upgrade = false) :
    LinkResolve.AsksAll (table a start reg us place) live own o ds (qs.map (Slot.wait a)) ∧ ∀ q ∈ qs, Stands a start place q := by
  induction run with
  | nil => exact ⟨.nil,by simp⟩
  | cons one _ ih =>
    obtain ⟨a1,s1⟩ := appends_exact (start := start) (reg := reg) s base at_ here (plain _ (by simp)) one
    obtain ⟨a2,s2⟩ := ih fun d m => plain d (by simp [m])
    refine ⟨by rw [List.map_append]; exact .cons a1 a2,fun q m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · exact s1 q m
    · exact s2 q m

/-- The drain claims names as `LinkResolveClaims` describes. -/
theorem run_exact (s : Seated a us place) (base : Built a a.base) {live result : List Object} {queue : List Slot} {own : Owners}
    (run : Drain a start live queue own result) (plain : ∀ o, Lazy us o → ∀ d ∈ demands .gnu [o], d.upgrade = false)
    (stands : ∀ q ∈ queue, Stands a start place q) :
    Claims (table a start reg us place) live (queue.map (Slot.wait a)) own result := by
  -- What a decision says about the provider.
  have decide_ {t live flags} (at_ : At a t live flags) {q : Slot} (st : Stands a start place q) : ∃ res, q.entry.wanted t flags = ok res ∧
      (res = none → chosen a q.user q.demand ∈ live ∨ (q.entry.after_provider = true ∧ Served live q.demand)) ∧
      ∀ i, res = some i → ∀ o, a.member i.val = some o → o = chosen a q.user q.demand ∧ o ∉ live := by
    obtain ⟨m,hm,place_⟩ := st.provider
    obtain ⟨res,run,shape,why⟩ := DrainChoice.wanted_exact (at_.bytes _ q.entry st.entry) at_.plain st.plain st.kind hm flags (at_.inside _ _ place_)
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
    obtain ⟨asks,new⟩ := appended_exact (start := start) (reg := reg) s base at' here grown fun d m => by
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
  lone : ∀ u ∈ us, ∀ b ∈ u, b.required = false → ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], ∀ y ∈ b.rows, Offers .gnu d y →
    ∀ o ∈ b.rows, Offers .gnu d o → o = y
  early : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → Served reg d → ∃ g ∈ reg, (∃ x ∈ g.defs, LinkResolve.Answers d x) ∧
    (g ∈ start ∨ ∀ y, Lazy us y → Offers .gnu d y → (place g).Lt (place y))

theorem Command.right {xs : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (base : Built a a.base) :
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
      obtain ⟨m,o,run,ho,⟨w,rw_,key⟩,first⟩ := base.pick s e hi
      rw [chosen_eq s hi e run ho]
      refine ⟨out,(s.members o).mpr ⟨_,ho⟩,⟨.inl (by decide),w,rw_,⟨key,.inl plain⟩,.inl plain⟩,?_⟩
      exact (first j y hj ⟨x,row,hit.1⟩).imp id fun ⟨many,soon⟩ => ⟨⟨n,e,many⟩,soon⟩
  refine ⟨c.distinct,c.named,c.placed,fun p mp => c.plain p ((List.mem_append.mp mp).imp id .inr),c.lone,c.early,?_,?_⟩
  · intro p mp d ask hard open_ y z offer
    obtain ⟨out,pz,po,which⟩ := picks mp ask hard open_ z offer
    exact ⟨pz,po,which.imp id fun h => .inr ⟨out,h.2⟩⟩
  · intro p mp d ask hard open_ one y z offer
    exact (picks mp ask hard open_ z offer).2.2.2.resolve_right fun h => one h.1

/-- A drain that reports no contested name loads the members that the
reference linker loads as it goes through the archives and groups of the
command. The queue starts with every open reference of the named files. -/
theorem drain_exact {xs linked : List Object} (c : Command a start us reg xs place) (s : Seated a us place) (base : Built a a.base)
    {queue : List Slot} {own : Owners} (empty : ∀ k, own k = none) (run : Drain a start reg queue own (reg ++ xs))
    (stands : ∀ q ∈ queue, Stands a start place q ∧ q.user ∈ reg ∧ q.demand ∈ demands .gnu [q.user] ∧ q.demand.ref.weak = false ∧ ¬Served reg q.demand)
    (covers : ∀ p ∈ reg, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d → a.entry d.ref.key ≠ none →
      ∃ q ∈ queue, q.user = p ∧ q.demand = d) (reference : Links start us linked) (o : Object) : o ∈ linked ↔ o ∈ reg ++ xs := by
  have right := c.right s base
  refine (run_exact (reg := reg) s base run (fun o z => c.plain o (.inr (.inl z))) fun q m => (stands q m).1).exact right empty ?_ ?_ reference o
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
        exact ⟨_,each p mp⟩
      · rw [ite_eq_right many] at rest
        exact ⟨_,rest.1⟩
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
