import ScanTwins

/-! What Rust queues for a loaded member, as the replay in scan order sees it. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Offers Lazy Owners Provides Shelf Place Due Item Then ThenAll Early demands)
namespace ScanAsks
open DrainRun
open ScanTwins (Fresh)
open SeedNeeds (Table Entry)
open ProviderPick (number)

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg : List Object}

/-- The reference of a slot, with its turn after the look at the member that makes it. -/
noncomputable def later (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (now : Due) (q : Slot) : Item :=
  ⟨q.wait a,now.next ((wide a start reg us place).size (place (chosen a q.user q.demand)).unit) (place (chosen a q.user q.demand))⟩

theorem appends_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {d : Demand} (plain : d.upgrade = false) {qs : List Slot}
    (up : ¬Served live d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due)
    (kept : ∀ o ∈ reg, o ∈ live) (early : Served reg d → Early (wide a start reg us place) d)
    (run : Appends a t flags own i o d qs) : ∃ more, Then (wide a start reg us place) live now o d more ∧
      more.Perm (qs.map (later a start reg us place now)) ∧ ∀ q ∈ qs, Fresh a i o q ∧ q.demand = d ∧ ¬Served live d := by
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
    cases b with
    | false =>
      rw [ite_eq_right (by decide)] at rest
      obtain ⟨rfl,_⟩ := rest
      have served : Served live d := by by_contra h; cases why.mpr h
      refine ⟨[],?_,by simp,by simp⟩
      by_cases named : Served reg d
      · exact .early (early named)
      · obtain ⟨o,mo,has⟩ := served
        exact .defined ⟨o,mo,fun m => (named ⟨o,m,has⟩).elim,has⟩
    | true =>
      rw [ite_eq_left rfl] at rest
      obtain ⟨r,made,rfl⟩ := rest
      have open_ := why.mp rfl
      have some_ : ∃ y, Lazy us y ∧ Offers .gnu d y := ⟨p,(s.members p).mpr ⟨_,place_⟩,.inl (by decide),x,row,⟨key,.inl plain⟩,.inl plain⟩
      have one := Then.queued (t := wide a start reg us place) (now := now) (fun ⟨o,m,_,has⟩ => open_ ⟨o,m,has⟩) (fun ⟨g,m,has,_⟩ => open_ ⟨g,kept g m,has⟩)
        some_ (up open_ some_)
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

/-- All names of the member. -/
theorem appended_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds : List Demand} (plain : ∀ d ∈ ds, d.upgrade = false) {qs : List Slot}
    (up : ∀ d ∈ ds, ¬Served live d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due)
    (kept : ∀ o ∈ reg, o ∈ live) (early : ∀ d ∈ ds, Served reg d → Early (wide a start reg us place) d)
    (run : Appended a t flags own i o ds qs) : ∃ more, ThenAll (wide a start reg us place) live now o ds more ∧
      more.Perm (qs.map (later a start reg us place now)) ∧ ∀ q ∈ qs, Fresh a i o q ∧ q.demand ∈ ds ∧ ¬Served live q.demand := by
  induction run with
  | nil => exact ⟨[],.nil,by simp,by simp⟩
  | @cons d ds qs more one _ ih =>
    obtain ⟨m1,t1,p1,q1⟩ := appends_then (start := start) (reg := reg) s at_ here (plain _ (by simp)) (up _ (by simp)) now kept (early _ (by simp)) one
    obtain ⟨m2,t2,p2,q2⟩ := ih (fun d m => plain d (by simp [m])) (fun d m => up d (by simp [m])) fun d m => early d (by simp [m])
    refine ⟨m1 ++ m2,.cons t1 t2,by rw [List.map_append]; exact p1.append p2,fun q m => ?_⟩
    rcases List.mem_append.mp m with m | m
    · obtain ⟨u,v,w⟩ := q1 q m; exact ⟨u,by simp [v],v ▸ w⟩
    · obtain ⟨u,v,w⟩ := q2 q m; exact ⟨u,by simp [v],w⟩
#print axioms appended_then
end ScanAsks
