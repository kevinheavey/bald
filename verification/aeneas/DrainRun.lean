import DrainChoice
import LinkResolveAgreed

/-! The drain as a whole. Each step takes a reference from the queue. It
drops the reference or loads its member, and then queues what that member
needs. The decisions are those of the Rust functions. The steps around them
(`Drain`) are written by hand after `serial_step` and `append_rows`, for a
link in which no name is contested. They assume that the table was built
from the archives (`Built`), and that the table and the flags record the
loaded files at each step (`At`). The drain then loads the members that one
search of the reference linker loads (`select`), whatever the order of the
queue, if these agree with GNU ld's scan: each name that a loaded file wants has one loaded provider,
and the scan reaches that one first (`Agreed`). The reference searches each
archive on its own, so this is its result for a link with one archive. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_worklist
open LinkResolve (Object Demand Served Offers Agreed Queued demands demands_of)
namespace DrainRun

open SeedNeeds (Table Entry Records state strongest strongest_le state_exact served_iff)
open ProviderPick (number)
abbrev Name := bald_resolve_lazy_table.EntryRef

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- The archives of a link: the members, the object that each input is, and
the entry of each name that a member defines. -/
structure Archives where
  pool : List Object
  member : Nat → Option Object
  entry : Nat → Option Name

/-- A definition that can replace a tentative one. GNU ld does not load a
member for a function (type 2). -/
def Replaces (k : Nat) (o : Object) : Prop := ∃ x ∈ o.defs, x.key = k ∧ x.weak = false ∧ x.common = none ∧ x.kind ≠ 2

/-- Input `m` is a member that defines the name. -/
def Gives (a : Archives) (k : Nat) (m : MemberReference.Member) : Prop :=
  ∃ p, a.member (number m) = some p ∧ ∃ x ∈ p.defs, x.key = k

/-- Input `m` is a member with a strong definition of the name. -/
def Strong (a : Archives) (k : Nat) (m : MemberReference.Member) : Prop :=
  ∃ p, a.member (number m) = some p ∧ Replaces k p

/-- The table lists the providers of a name: the first one in the entry
itself, and one for each archive in a row if several archives have one. -/
def Listed (a : Archives) (t : Table) (k : Nat) (e : Name) : Prop :=
  0 < ProviderPick.label e ∧ ∃ one, ProviderPick.stored t e = some one ∧
    if ProviderPick.several e then
      ∃ ps, ProviderPick.row t (ProviderPick.label e) = some ps ∧ ps.val ≠ [] ∧
        (∀ p ∈ ps.val, Gives a k p.member ∧ ∀ m, p.strong = some m → Strong a k m) ∧
        ((∃ o ∈ a.pool, Replaces k o) → ∃ p ∈ ps.val, p.strong ≠ none)
    else Gives a k one.any_member ∧ (∀ m, one.real_member = some m → Strong a k m) ∧
      ((∃ o ∈ a.pool, Replaces k o) → one.real_member ≠ none)

/-- The table was built from these archives. -/
structure Built (a : Archives) (t : Table) : Prop where
  plain : t.default_guards.entries = []
  free : t.order.skip_backward = false
  source : ∀ i o, a.member i = some o → o ∈ a.pool
  ready : ProviderPick.Ready t t.order.rank.val.length
  within : ∀ i o, a.member i = some o → i < t.order.rank.val.length
  missing : ∀ k, a.entry k = none → ∀ o ∈ a.pool, ∀ x ∈ o.defs, x.key ≠ k
  listed : ∀ k e, a.entry k = some e → Listed a t k e
  /-- No archive that the scan has passed has a strong definition for a tentative one. -/
  ahead : ∀ k e i o m j, a.entry k = some e → a.member i.val = some o → (∃ x ∈ o.defs, x.key = k ∧ x.common.isSome) →
    t.pick_strong e i = ok (some m) → m.index = ok j → t.order.common_backward j i = ok false

/-- A reference of a member leads to a member that defines the name. -/
theorem Built.pick {a : Archives} {t : Table} (b : Built a t) {k : Nat} {e : Name} {i : Std.Usize}
    (entry : a.entry k = some e) (here : i.val < t.order.rank.val.length) :
    ∃ m p, t.pick e i = ok m ∧ a.member (number m) = some p ∧ ∃ x ∈ p.defs, x.key = k := by
  have ready := b.ready
  have within := b.within
  obtain ⟨some_,one,stored,rest⟩ := b.listed k e entry
  cases many : ProviderPick.several e with
  | true =>
    rw [ite_eq_left many] at rest
    obtain ⟨ps,row,any,each,_⟩ := rest
    obtain ⟨m,run,⟨p,mem,eq⟩,_⟩ := ProviderPick.pick_first ready b.plain stored some_ many i here row any
      (fun p mem => by obtain ⟨o,place,_⟩ := (each p mem).1; exact within _ _ place)
    obtain ⟨o,place,x⟩ := (each p mem).1
    rw [eq] at place
    exact ⟨m,o,run,place,x⟩
  | false =>
    rw [ite_eq_right (by simp [many])] at rest
    obtain ⟨⟨o,place,x⟩,_⟩ := rest
    exact ⟨_,o,(ProviderPick.pick_only stored some_ many i).1,place,x⟩

/-- A tentative definition leads to a strong one, if a member has one. -/
theorem Built.strong {a : Archives} {t : Table} (b : Built a t) {k : Nat} {e : Name} {i : Std.Usize}
    (entry : a.entry k = some e) (here : i.val < t.order.rank.val.length) :
    (t.pick_strong e i = ok none ∧ ∀ p ∈ a.pool, ¬Replaces k p) ∨
      ∃ m p, t.pick_strong e i = ok (some m) ∧ a.member (number m) = some p ∧ Replaces k p := by
  have ready := b.ready
  have within := b.within
  obtain ⟨some_,one,stored,rest⟩ := b.listed k e entry
  cases many : ProviderPick.several e with
  | true =>
    rw [ite_eq_left many] at rest
    obtain ⟨ps,row,_,each,all⟩ := rest
    obtain ⟨res,run,best⟩ := ProviderPick.pick_upgrade ready many i here row
      (fun p mem m eq => by obtain ⟨o,place,_⟩ := (each p mem).2 m eq; exact within _ _ place)
    cases res with
    | none =>
      refine .inl ⟨run,fun p mem has => ?_⟩
      obtain ⟨q,row,some_⟩ := all ⟨p,mem,has⟩
      exact some_ (best q row)
    | some m =>
      obtain ⟨⟨p,mem,eq⟩,_⟩ := best
      obtain ⟨o,place,has⟩ := (each p mem).2 m eq
      exact .inr ⟨m,o,run,place,has⟩
  | false =>
    rw [ite_eq_right (by simp [many])] at rest
    obtain ⟨_,real,all⟩ := rest
    have run := (ProviderPick.pick_only stored some_ many i).2
    cases m : one.real_member with
    | none => exact .inl ⟨m ▸ run,fun p mem has => all ⟨p,mem,has⟩ m⟩
    | some m' =>
      obtain ⟨o,place,has⟩ := real m' m
      exact .inr ⟨m',o,m ▸ run,place,has⟩

/-- The table and the flags record that these files are loaded. The drain
writes both, the table through atomics. -/
structure At (a : Archives) (t : Table) (live : List Object) (flags : Slice Bool) : Prop extends Built a t where
  bytes : ∀ k (q : Entry), a.entry k = some q.entry → Records t q live k
  inside : ∀ i o, a.member i = some o → i < flags.val.length
  flag : ∀ i o, a.member i = some o → (flags.val[i]? = some true ↔ o ∈ live)

/-- What the drain does with a reference: `none` drops it. -/
def Chooses (t : Table) (flags : Slice Bool) (q : Entry) (res : Option Nat) : Prop :=
  if q.upgrade_common then
    ∃ s, q.definition_state t = ok s ∧
      res = if s = .Common then (q.member.map number).filter (fun n => flags.val[n]? != some true) else none
  else ∃ r, q.wanted t flags = ok r ∧ res = r.map (·.val)

/-- The entry for a tentative definition. -/
structure Upgrade (q : Entry) (e : Name) (m : Option MemberReference.Member) : Prop where
  entry : q.entry = e
  member : q.member = m
  kind : q.upgrade_common = true
  waits : q.blocked = false ∧ q.local = false

/-- What the drain queues for one name of the loaded input `i`. -/
def Appends (a : Archives) (t : Table) (flags : Slice Bool) (i : Std.Usize) (d : Demand) (qs : List Entry) : Prop :=
  match a.entry d.ref.key with
  | none => qs = []
  | some e =>
    if d.upgrade then
      ∃ u m q, t.pick_strong e i = ok u ∧ qs = [q] ∧ Upgrade q e m ∧
        match u with
        | none => m = none
        | some p => ∃ j b, p.index = ok j ∧ t.order.common_backward j i = ok b ∧ m = if b then none else some p
    else ∃ F : Type, ∃ inst : core.ops.function.FnOnce F Unit Bool, ∃ hidden b,
      bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok b ∧
        if b then ∃ l r, bald_resolve_extract_queue.QueueEntry.from_member t e i flags l = ok r ∧ qs = r.toList else qs = []

/-- What it queues for all of them. -/
inductive Appended (a : Archives) (t : Table) (flags : Slice Bool) (i : Std.Usize) : List Demand → List Entry → Prop
  | nil : Appended a t flags i [] []
  | cons {d ds qs more} : Appends a t flags i d qs → Appended a t flags i ds more → Appended a t flags i (d :: ds) (qs ++ more)

/-- The demands of an object, without those of weak references. -/
def hard (o : Object) : List Demand := (demands .gnu [o]).filter fun d => !d.ref.weak

inductive Drain (a : Archives) : List Object → List Entry → List Object → Prop
  | done {live} : Drain a live [] live
  | order {live queue again result} : queue.Perm again → Drain a live again result → Drain a live queue result
  | drop {t live flags q queue result} : At a t live flags → Chooses t flags q none →
      Drain a live queue result → Drain a live (q :: queue) result
  | load {t live flags q queue} {i : Std.Usize} {o later flags' more result} : At a t live flags →
      Chooses t flags q (some i.val) → a.member i.val = some o → At a later (live ++ [o]) flags' →
      Appended a later flags' i (hard o) more → Drain a (live ++ [o]) (queue ++ more) result → Drain a live (q :: queue) result

/-- The entry of the queue is for this demand of a loaded file. -/
structure Stands (a : Archives) (reg live : List Object) (q : Entry) (d : Demand) : Prop where
  ask : d ∈ demands .gnu live
  hard : d.ref.weak = false
  missing : d.upgrade = false → ¬Served reg d
  entry : a.entry d.ref.key = some q.entry
  kind : q.upgrade_common = d.upgrade
  waits : (d.upgrade = false → q.blocked = false) ∧ (d.upgrade = true → q.local = false)
  provider : match q.member with
    | none => d.upgrade = true ∧ ∀ o ∈ a.pool, ¬Offers .gnu d o
    | some m => ∃ o, a.member (number m) = some o ∧ Offers .gnu d o

theorem Stands.mono {a reg live more q d} (h : Stands a reg live q d) (sub : ∀ o ∈ live, o ∈ more) :
    Stands a reg more q d := by
  obtain ⟨p,mem,one⟩ := demands_of.mp h.ask
  exact { h with ask := demands_of.mpr ⟨p,sub p mem,one⟩ }

theorem offers_plain {d : Demand} {o : Object} (up : d.upgrade = false) :
    Offers .gnu d o ↔ ∃ x ∈ o.defs, x.key = d.ref.key := by
  simp [Offers,LinkResolve.Answers,up]

theorem offers_upgrade {d : Demand} {o : Object} (up : d.upgrade = true) :
    Offers .gnu d o ↔ Replaces d.ref.key o := by
  simp [Offers,LinkResolve.Answers,up,Replaces,and_assoc]

/-- A tentative definition of a loaded file makes the byte at least 2. -/
theorem tentative {live : List Object} {d : Demand} (ask : d ∈ demands .gnu live) (up : d.upgrade = true) :
    2 ≤ strongest live d.ref.key ∧ ∃ o ∈ live, ∃ x ∈ o.defs, x.key = d.ref.key ∧ x.common.isSome := by
  obtain ⟨p,mem,one⟩ := demands_of.mp ask
  have : ∃ x ∈ p.defs, x.key = d.ref.key ∧ x.common.isSome := by
    simp only [demands,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,List.mem_map,List.mem_filterMap,
      show (LinkResolve.ArchiveMode.gnu == .lazy) = false from rfl,Bool.false_eq_true,ite_false] at one
    rcases one with ⟨r,_,rfl⟩ | ⟨x,row,eq⟩
    · cases up
    · split at eq
      · cases eq; exact ⟨x,row,rfl,by assumption⟩
      · cases eq
  obtain ⟨x,row,key,common⟩ := this
  refine ⟨?_,p,mem,x,row,key,common⟩
  exact SeedNeeds.strongest_ge mem row key (by simp [SeedNeeds.level,common])

section
variable {a : Archives} {t : Table} {reg live : List Object} {flags : Slice Bool} {q : Entry} {d : Demand}

/-- A dropped reference is served, or nothing can serve it. -/
theorem drop_exact (at_ : At a t live flags) (s : Stands a reg live q d) (res : Chooses t flags q none) :
    Served live d ∨ ∀ o ∈ a.pool, ¬Offers .gnu d o := by
  have records := at_.bytes _ q s.entry
  have small := strongest_le live d.ref.key
  have offered := s.provider
  unfold Chooses at res
  cases up : d.upgrade with
  | true =>
    rw [s.kind,up,ite_eq_left rfl] at res
    obtain ⟨st,run,res⟩ := res
    obtain ⟨regular,both⟩ := state_exact records
    have here : q.definition_state t = ok (state (strongest live d.ref.key)) := by
      unfold bald_resolve_extract_queue.QueueEntry.definition_state
      rw [s.waits.2 up,s.kind,up]
      refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass (x := t.order.lld) rfl _).trans ?_)
      cases t.order.lld
      · exact both
      · exact regular
    cases ok_same (here.symm.trans run)
    obtain ⟨some_,_⟩ := tentative s.ask up
    by_cases full : strongest live d.ref.key = 3
    · exact .inl ((served_iff live d).mpr (by rw [up,full]; decide))
    · have two : strongest live d.ref.key = 2 := by omega
      rw [two] at res
      cases m : q.member with
      | none => rw [m] at offered; exact .inr offered.2
      | some m' =>
        rw [m] at offered res
        obtain ⟨o,place,offer⟩ := offered
        have on : flags.val[number m']? = some true := by
          by_contra off
          simp [state,Option.filter,off] at res
        obtain ⟨x,row,hit⟩ := offer.answers
        exact .inl ⟨o,(at_.flag _ o place).mp on,x,row,hit⟩
  | false =>
    rw [s.kind,up,ite_eq_right (by decide)] at res
    cases m : q.member with
    | none => rw [m] at offered; exact absurd offered.1 (by simp [up])
    | some m' =>
      rw [m] at offered
      obtain ⟨o,place,offer⟩ := offered
      obtain ⟨r,run,res⟩ := res
      obtain ⟨r',run',_,why⟩ := DrainChoice.wanted_exact records at_.plain up (s.kind.trans up) m flags (at_.inside _ o place)
      cases ok_same (run'.symm.trans run)
      have : r = none := by cases r <;> simp_all
      rcases why.mp this with (h | h) | h
      · rw [s.waits.1 up] at h; cases h
      · exact .inl h.2
      · obtain ⟨x,row,hit⟩ := offer.answers
        exact .inl ⟨o,(at_.flag _ o place).mp h,x,row,hit⟩

/-- A reference that loads a member is open, and the member serves it. -/
theorem load_exact {xs : List Object} (agreed : Agreed reg a.pool xs) (inside : ∀ o ∈ live, o ∈ reg ++ xs) (at_ : At a t live flags) (s : Stands a reg live q d)
    {i : Nat} (res : Chooses t flags q (some i)) {o : Object} (here : a.member i = some o) (chosen : o ∈ xs) :
    ¬Served live d ∧ Offers .gnu d o := by
  have records := at_.bytes _ q s.entry
  have offered := s.provider
  unfold Chooses at res
  cases up : d.upgrade with
  | true =>
    rw [s.kind,up,ite_eq_left rfl] at res
    obtain ⟨st,run,res⟩ := res
    obtain ⟨regular,both⟩ := state_exact records
    have value : q.definition_state t = ok (state (strongest live d.ref.key)) := by
      unfold bald_resolve_extract_queue.QueueEntry.definition_state
      rw [s.waits.2 up,s.kind,up]
      refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass (x := t.order.lld) rfl _).trans ?_)
      cases t.order.lld
      · exact both
      · exact regular
    cases ok_same (value.symm.trans run)
    have common : state (strongest live d.ref.key) = .Common := by
      by_contra other
      rw [ite_eq_right other] at res
      cases res
    rw [ite_eq_left common] at res
    refine ⟨fun served => ?_,?_⟩
    · have := (served_iff live d).mp served
      have small := strongest_le live d.ref.key
      rw [up,ite_eq_left rfl] at this
      have full : strongest live d.ref.key = 3 := by omega
      rw [full] at common
      cases common
    · cases m : q.member with
      | none => rw [m] at res; cases res
      | some m' =>
        rw [m] at offered res
        obtain ⟨p,place,offer⟩ := offered
        have : i = number m' := by
          have := (Option.filter_eq_some_iff.mp res.symm).1
          exact (Option.some.inj this).symm
        rw [this,place] at here
        cases here
        exact offer
  | false =>
    rw [s.kind,up,ite_eq_right (by decide)] at res
    cases m : q.member with
    | none => rw [m] at offered; exact absurd offered.1 (by simp [up])
    | some m' =>
      rw [m] at offered
      obtain ⟨p,place,offer⟩ := offered
      obtain ⟨r,run,res⟩ := res
      obtain ⟨r',run',shape,why⟩ := DrainChoice.wanted_exact records at_.plain up (s.kind.trans up) m flags (at_.inside _ p place)
      cases ok_same (run'.symm.trans run)
      obtain ⟨j,rj,ej⟩ : ∃ j, r = some j ∧ j.val = i := by
        cases r with
        | none => cases res
        | some j => exact ⟨j,rfl,(Option.some.inj res).symm⟩
      have num : i = number m' := by
        rcases shape with h | ⟨k,h,e⟩
        · rw [rj] at h; cases h
        · rw [rj] at h; cases h; omega
      rw [num,place] at here
      cases here
      refine ⟨fun served => ?_,offer⟩
      obtain ⟨w,mem,x,row,hit⟩ := served
      obtain ⟨p',owner,one⟩ := demands_of.mp s.ask
      have loaded : o ∈ live := by
        rcases List.mem_append.mp (inside w mem) with h | h
        · exact (s.missing up ⟨w,h,x,row,hit⟩).elim
        · exact agreed.once p' (inside p' owner) d one s.hard (s.missing up) o chosen offer.answers w h ⟨x,row,hit⟩ ▸ mem
      have : r = none := why.mpr (.inr ((at_.flag _ o place).mpr loaded))
      rw [rj] at this
      cases this

/-- What the drain queues for one name of a loaded member. -/
theorem appends_exact (at_ : At a t live flags) (first : ∀ o ∈ reg, o ∈ live) {i : Std.Usize} {o : Object}
    (here : a.member i.val = some o) (loaded : o ∈ live) (mine : d ∈ demands .gnu [o]) (hard : d.ref.weak = false)
    {qs : List Entry} (run : Appends a t flags i d qs) :
    ∃ ds, List.Forall₂ (Stands a reg live) qs ds ∧ (∀ e ∈ ds, e = d) ∧
      (Served live d ∨ d ∈ ds ∨ ∀ p ∈ a.pool, ¬Offers .gnu d p) := by
  have ask : d ∈ demands .gnu live := demands_of.mpr ⟨o,loaded,mine⟩
  unfold Appends at run
  cases e : a.entry d.ref.key with
  | none =>
    rw [e] at run
    subst run
    refine ⟨[],.nil,by simp,.inr (.inr fun p mem offer => ?_)⟩
    obtain ⟨x,row,hit⟩ := offer.answers
    exact at_.missing _ e p mem x row hit.1
  | some n =>
    rw [e] at run
    simp only at run
    cases up : d.upgrade with
    | true =>
      rw [up,ite_eq_left rfl] at run
      obtain ⟨u,m,q,pick,rfl,new,rest⟩ := run
      have own : ∃ x ∈ o.defs, x.key = d.ref.key ∧ x.common.isSome := by
        obtain ⟨_,p,mem,x⟩ := tentative mine up
        cases List.mem_singleton.mp mem
        exact x
      refine ⟨[d],.cons ⟨ask,hard,(fun h => by rw [up] at h; cases h),by rw [e,new.entry],new.kind.trans up.symm,⟨fun _ => new.waits.1,fun _ => new.waits.2⟩,?_⟩ .nil,
        by simp,.inr (.inl (by simp))⟩
      rw [new.member]
      rcases at_.strong e (at_.within _ o here) with ⟨no,none_⟩ | ⟨m',p,yes,place,strong⟩
      · cases ok_same (no.symm.trans pick)
        cases rest
        exact ⟨up,fun p mem offer => none_ p mem ((offers_upgrade up).mp offer)⟩
      · cases ok_same (yes.symm.trans pick)
        obtain ⟨j,b,index,back,rfl⟩ := rest
        cases ok_same ((at_.ahead _ n i o m' j e here own yes index).symm.trans back)
        exact ⟨p,place,(offers_upgrade up).mpr strong⟩
    | false =>
      rw [up,ite_eq_right (by decide)] at run
      obtain ⟨F,inst,hidden,b,test,rest⟩ := run
      let q : Entry := ⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
      obtain ⟨b',test',why⟩ := DrainChoice.unmet_exact inst hidden (at_.bytes _ q e) up
      cases ok_same (test'.symm.trans test)
      cases b with
      | false =>
        rw [ite_eq_right (by decide)] at rest
        subst rest
        exact ⟨[],.nil,by simp,.inl (by by_contra h; cases why.mpr h)⟩
      | true =>
        rw [ite_eq_left rfl] at rest
        obtain ⟨l,r,made,rfl⟩ := rest
        have open_ := why.mp rfl
        obtain ⟨m,p,pick,place,offer⟩ := at_.pick e (at_.within _ o here)
        obtain ⟨r',made',shape⟩ := MemberReference.queued flags l pick (at_.inside _ p place) at_.free
        cases ok_same (made'.symm.trans made)
        rcases shape with ⟨on,rfl⟩ | ⟨_,q,rfl,new⟩
        · obtain ⟨x,row,key⟩ := offer
          exact (open_ ⟨p,(at_.flag _ p place).mp on,x,row,key,.inl up⟩).elim
        · refine ⟨[d],.cons ⟨ask,hard,fun _ h => open_ (h.mono first),by rw [e,new.entry],new.ordinary.trans up.symm,
            ⟨fun _ => new.waits.1,fun h => by rw [up] at h; cases h⟩,?_⟩ .nil,by simp,.inr (.inl (by simp))⟩
          rw [new.member]
          exact ⟨p,place,(offers_plain up).mpr offer⟩

theorem appended_exact (at_ : At a t live flags) (first : ∀ o ∈ reg, o ∈ live) {i : Std.Usize} {o : Object}
    (here : a.member i.val = some o) (loaded : o ∈ live) {ds : List Demand} {qs : List Entry}
    (run : Appended a t flags i ds qs) (mine : ∀ d ∈ ds, d ∈ demands .gnu [o] ∧ d.ref.weak = false) :
    ∃ es, List.Forall₂ (Stands a reg live) qs es ∧ (∀ e ∈ es, e ∈ ds) ∧
      ∀ d ∈ ds, Served live d ∨ d ∈ es ∨ ∀ p ∈ a.pool, ¬Offers .gnu d p := by
  induction run with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | @cons d ds qs more one _ ih =>
    obtain ⟨es,f1,sub1,all1⟩ := appends_exact at_ first here loaded (mine d (by simp)).1 (mine d (by simp)).2 one
    obtain ⟨es',f2,sub2,all2⟩ := ih fun e m => mine e (by simp [m])
    refine ⟨es ++ es',List.rel_append f1 f2,fun e m => ?_,fun e m => ?_⟩
    · rcases List.mem_append.mp m with h | h
      · simp [sub1 e h]
      · simp [sub2 e h]
    · rcases List.mem_cons.mp m with rfl | h
      · exact all1.imp id (Or.imp (by simp +contextual) id)
      · exact (all2 e h).imp id (Or.imp (by simp +contextual) id)
end

theorem Drain.keeps {a : Archives} {live result : List Object} {queue : List Entry} (t : Drain a live queue result) :
    ∀ o ∈ live, o ∈ result := by
  induction t with
  | done => exact fun _ h => h
  | order _ _ ih => exact ih
  | drop _ _ _ ih => exact ih
  | load _ _ _ _ _ _ ih => exact fun o h => ih o (by simp [h])

/-- The drain is a queue of demands. -/
theorem run_exact {a : Archives} {reg xs live result : List Object} {queue : List Entry} (agreed : Agreed reg a.pool xs)
    (apart : ∀ o ∈ reg, o ∉ a.pool) (t : Drain a live queue result) (all : result = reg ++ xs) (first : ∀ o ∈ reg, o ∈ live)
    {ds : List Demand} (stands : List.Forall₂ (Stands a reg live) queue ds) : Queued .gnu a.pool live ds result := by
  induction t generalizing ds with
  | done => cases stands; exact .done
  | order same _ ih =>
    obtain ⟨es,f,p⟩ := (List.perm_comp_forall₂ same.symm stands : _)
    exact .order p.symm (ih all first f)
  | drop at_ res _ ih =>
    cases stands with
    | cons s rest => exact .drop (drop_exact at_ s res) (ih all first rest)
  | @load t live flags q queue i o later flags' more result at_ res here next grown go ih =>
    cases stands with
    | @cons _ d _ ds s rest =>
      have member := at_.source _ o here
      have chosen : o ∈ xs := (List.mem_append.mp (all ▸ go.keeps o (by simp))).resolve_left fun h => apart o h member
      obtain ⟨missing,offer⟩ := load_exact agreed (fun x h => all ▸ go.keeps x (by simp [h])) at_ s res here chosen
      have grow : ∀ x ∈ live, x ∈ live ++ [o] := by simp +contextual
      obtain ⟨es,f,sub,every⟩ := appended_exact (reg := reg) next (fun x h => grow x (first x h)) here (by simp) grown
        (fun e m => by simpa [hard] using m)
      exact .load s.ask s.hard missing member offer (fun e m => by simpa [hard] using sub e m)
        (fun e m h => every e (by simp [hard,m,h]))
        (ih all (fun x h => grow x (first x h)) (List.rel_append (rest.imp fun _ _ s => s.mono grow) f))

/-- The drain loads the members that one search of the reference linker
loads, if they agree with GNU ld's scan. The queue starts with every open reference of the
named files. -/
theorem drain_exact {a : Archives} {reg xs : List Object} {queue : List Entry} (agreed : Agreed reg a.pool xs)
    (distinct : a.pool.Nodup) (apart : ∀ o ∈ reg, o ∉ a.pool) (t : Drain a reg queue (reg ++ xs)) {ds : List Demand}
    (stands : List.Forall₂ (Stands a reg reg) queue ds)
    (covers : ∀ d ∈ demands .gnu reg, d.ref.weak = false → Served reg d ∨ d ∈ ds ∨ ∀ o ∈ a.pool, ¬Offers .gnu d o) (o : Object) :
    o ∈ reg ++ xs ↔ o ∈ LinkResolve.select ⟨reg,a.pool,.gnu⟩ := by
  classical
  have run := (run_exact agreed apart t rfl (fun _ h => h) stands).run covers
  rw [List.filter_eq_self.mpr fun x h => by simpa using fun r => apart x r h] at run
  exact agreed.same distinct apart run o

#print axioms run_exact
#print axioms drain_exact
end DrainRun
