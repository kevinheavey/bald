import ScanTwins
import AppendRows
import LinkResolveShadows

/-! What Rust queues for a loaded member, as the replay in scan order sees it. The table of names knows the named files in its own way (`Named`):
of a file behind an archive that has the name, too, it doesn't record the definition. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Offers Lazy Owners Provides Shelf Place Due Item Then ThenAll Early Met Answers demands)
namespace ScanAsks
open DrainRun
open ScanTwins (Fresh)
open SeedNeeds (Table Entry)
open ProviderPick (number)

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg told : List Object}

/-- The reference of a slot, with its turn after the look at the member that makes it. -/
noncomputable def later (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (now : Due) (q : Slot) : Item :=
  ⟨q.wait a,now.next ((wide a start reg us place).size (place (chosen a q.user q.demand)).unit) (place (chosen a q.user q.demand))⟩

/-- `told` are the named files as the table of names has them. If they define a name that is asked for, a named file does so before all archives
with the name. Not every such definition is in the table: that of a library for `--as-needed` isn't. -/
structure Named (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (told : List Object) : Prop where
  sound : ∀ d : Demand, d.upgrade = false → (∃ y, Lazy us y ∧ Offers .gnu d y) → Served told d → Early (wide a start reg us place) d
  start_ : ∀ g ∈ start, ∀ d : Demand, d.upgrade = false → (∃ x ∈ g.defs, Answers d x) → Served told d
  apart : ∀ o ∈ told, ¬Lazy us o

open Classical in
/-- The loaded files as the table has them. -/
noncomputable def tab (told reg live : List Object) : List Object := told ++ live.filter (· ∉ reg)

theorem tab_mem {live : List Object} {o : Object} : o ∈ tab told reg live ↔ o ∈ told ∨ (o ∈ live ∧ o ∉ reg) := by simp [tab]

theorem tab_add {live : List Object} {o : Object} (out : o ∉ reg) : tab told reg (live ++ [o]) = tab told reg live ++ [o] := by simp [tab,List.filter_append,out]

theorem tab_served {live : List Object} {d : Demand} : Served (tab told reg live) d ↔ Served told d ∨ ∃ o ∈ live, o ∉ reg ∧ ∃ x ∈ o.defs, Answers d x := by
  constructor
  · rintro ⟨o,mo,has⟩
    exact (tab_mem.mp mo).imp (fun m => ⟨o,m,has⟩) fun m => ⟨o,m.1,m.2,has⟩
  · rintro (⟨o,mo,has⟩ | ⟨o,mo,out,has⟩)
    · exact ⟨o,tab_mem.mpr (.inl mo),has⟩
    · exact ⟨o,tab_mem.mpr (.inr ⟨mo,out⟩),has⟩

/-- What is open for the table is open in the link now, if no named file behind an archive is read by now. -/
theorem open_now {live : List Object} {d : Demand} (open_ : ¬Served (tab told reg live) d) (now : Due) (unread : ¬Met (wide a start reg us place) now reg d) :
    ¬Met (wide a start reg us place) now live d := by
  rw [tab_served] at open_
  rintro ⟨o,mo,here,has⟩
  by_cases r : o ∈ reg
  · exact unread ⟨o,r,here,has⟩
  · exact open_ (.inr ⟨o,mo,r,has⟩)

/-- `late` and `unread` say that no named file defines the name before the provider has its turn. -/
theorem appends_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (named : Named a start reg us place told)
    (at_ : At a t (tab told reg live) flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {d : Demand} (plain : d.upgrade = false) {qs : List Slot}
    (up : ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due) (reach : now.unit = (place o).unit)
    (late : ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) → ¬Early (wide a start reg us place) d)
    (unread : ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) →
      ¬Met (wide a start reg us place) (now.next ((wide a start reg us place).size (place (chosen a o d)).unit) (place (chosen a o d))) reg d)
    (run : Appends a t flags own i o d qs) : ∃ more, Then (wide a start reg us place) live now o d more ∧
      more.Perm (qs.map (later a start reg us place now)) ∧ ∀ q ∈ qs, Fresh a i o q ∧ q.demand = d ∧ ¬Served (tab told reg live) d := by
  have file := at_.sub _ _ here
  unfold Appends at run
  cases e : a.entry d.ref.key with
  | none =>
    rw [e] at run
    subst run
    refine ⟨[],.absent fun y z offer => ?_,by simp,by simp⟩
    obtain ⟨j,hj⟩ := (s.members y).mp z
    obtain ⟨x,row,hit⟩ := offer.answers
    exact at_.missing _ e j ⟨y,hj,x,row,hit.1⟩
  | some n =>
    rw [e] at run
    obtain ⟨F,inst,hidden,b,own_,test,rest⟩ := run
    let q : Entry := ⟨n,none,⟨⟨1#u32,by scalar_tac⟩⟩,false,false,false,false,false,false,false,false⟩
    obtain ⟨b',test',why⟩ := DrainChoice.unmet_exact inst hidden (at_.bytes _ q e) plain own_
    cases ok_same (test'.symm.trans test)
    obtain ⟨m,p,n',c,pick,place_,there,chose,⟨p',hp',x,row,key⟩,_,which,_⟩ := at_.leads s e file
    cases Option.some.inj (hp'.symm.trans place_)
    have some_ : ∃ y, Lazy us y ∧ Offers .gnu d y := ⟨p,(s.members p).mpr ⟨_,place_⟩,.inl (by decide),x,row,⟨key,.inl plain⟩,.inl plain⟩
    cases b with
    | false =>
      rw [ite_eq_right (by decide)] at rest
      obtain ⟨rfl,_⟩ := rest
      refine ⟨[],?_,by simp,by simp⟩
      rcases tab_served.mp (by by_contra h; cases why.mpr h) with first | ⟨y,my,out,has⟩
      · exact .early (named.sound d plain some_ first)
      · exact .defined ⟨y,my,fun m => (out m).elim,has⟩
    | true =>
      rw [ite_eq_left rfl] at rest
      obtain ⟨r,made,rfl⟩ := rest
      have open_ := why.mp rfl
      -- What is not read by the turn is not read now.
      have before : ¬Met (wide a start reg us place) now reg d := fun met => unread open_ some_ (met.mono (fun _ m => m) (by
        have near := up open_ some_
        unfold Due.next
        split
        · rename_i u
          split
          · exact .inr ⟨u.symm,Nat.le_refl _⟩
          · exact .inr ⟨u.symm,Nat.le_add_right _ _⟩
        · rename_i u; left; dsimp only; omega))
      have one := Then.queued (t := wide a start reg us place) (now := now) (open_now open_ now before) (late open_ some_) some_ (up open_ some_)
      obtain ⟨r',made',shape⟩ := MemberReference.queued flags false pick (at_.inside _ p place_) fun j ej => by
        rw [at_.order]
        refine MemberReference.blocks_near (by have := at_.ready.gnu; rwa [at_.order] at this) ((s.back at_.toBuilt (by rw [ej]; exact at_.sub _ _ place_) file).trans (congrArg ok (decide_eq_false fun far => ?_)))
        -- The scan still comes to the archive of an open reference.
        have near := up open_ some_
        rw [chose] at near
        rcases which with ⟨_,own⟩ | ⟨_,rfl⟩
        · have := s.within _ _ _ _ (at_.sub _ _ place_) file own
          omega
        · cases Option.some.inj (there.symm.trans place_)
          omega
      cases ok_same (made'.symm.trans made)
      rcases shape with ⟨on,rfl⟩ | ⟨_,q,rfl,new⟩
      · exact (open_ ⟨p,(at_.flag _ p place_).mp on,x,row,key,.inl plain⟩).elim
      · refine ⟨_,one,.refl _,fun q' m' => ?_⟩
        cases List.mem_singleton.mp m'
        rw [at_.steady _ _ _ _ e file] at pick
        exact ⟨⟨rfl,plain,by rw [e,new.entry],new.ordinary,new.visible,⟨new.waits.1,new.waits.2.2⟩,new.waits.2.1,m,new.member,by rw [new.entry]; exact pick⟩,rfl,open_⟩

/-- All names of the member. `H` says why Bald leaves one out, and then the replay does so too. -/
theorem appended_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place) (named : Named a start reg us place told)
    (at_ : At a t (tab told reg live) flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds es : List Demand} {K H : Demand → Prop} (thin : AppendRows.Thin K H ds es)
    (plain : ∀ d ∈ ds, d.upgrade = false) {qs : List Slot}
    (up : ∀ d ∈ ds, K d → ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due) (reach : now.unit = (place o).unit)
    (late : ∀ d ∈ ds, K d → ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) → ¬Early (wide a start reg us place) d)
    (unread : ∀ d ∈ ds, K d → ¬Served (tab told reg live) d → (∃ y, Lazy us y ∧ Offers .gnu d y) →
      ¬Met (wide a start reg us place) (now.next ((wide a start reg us place).size (place (chosen a o d)).unit) (place (chosen a o d))) reg d)
    (skip : ∀ d ∈ ds, H d → Then (wide a start reg us place) live now o d [])
    (run : Appended a t flags own i o es qs) : ∃ more, ThenAll (wide a start reg us place) live now o ds more ∧
      more.Perm (qs.map (later a start reg us place now)) ∧ ∀ q ∈ qs, Fresh a i o q ∧ q.demand ∈ ds ∧ K q.demand ∧ ¬Served (tab told reg live) q.demand := by
  induction thin generalizing qs with
  | nil => cases run; exact ⟨[],.nil,by simp,by simp⟩
  | @cut d ds es c _ ih =>
    obtain ⟨more,all,perm,new⟩ := ih (fun d m => plain d (by simp [m])) (fun d m => up d (by simp [m])) (fun d m => late d (by simp [m])) (fun d m => unread d (by simp [m])) (fun d m => skip d (by simp [m])) run
    exact ⟨more,.cons (ws := []) (skip d (by simp) c) all,perm,fun q m => let ⟨x,y,z⟩ := new q m; ⟨x,by simp [y],z⟩⟩
  | @keep d ds es k _ ih =>
    cases run with | @cons _ _ qs1 qs2 one rest =>
    obtain ⟨m1,t1,p1,q1⟩ := appends_then s named at_ here (plain _ (by simp)) (up _ (by simp) k) now reach (late _ (by simp) k) (unread _ (by simp) k) one
    obtain ⟨m2,t2,p2,q2⟩ := ih (fun d m => plain d (by simp [m])) (fun d m => up d (by simp [m])) (fun d m => late d (by simp [m])) (fun d m => unread d (by simp [m])) (fun d m => skip d (by simp [m])) rest
    refine ⟨m1 ++ m2,.cons t1 t2,by rw [List.map_append]; exact p1.append p2,fun q m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · obtain ⟨u,v,w⟩ := q1 q m; exact ⟨u,by simp [v],v ▸ k,v ▸ w⟩
    · obtain ⟨u,v,w⟩ := q2 q m; exact ⟨u,by simp [v],w⟩
#print axioms appended_then
end ScanAsks
