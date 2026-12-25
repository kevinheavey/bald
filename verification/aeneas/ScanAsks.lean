import DrainRun
import LinkResolveIdle

/-! What Rust queues for a loaded member, as the replay in scan order sees it. Rust queues nothing for a name whose provider is
loaded. The replay queues such a reference too, but it changes nothing there (`Replay.idle`). -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Served Offers Lazy Owners Provides Shelf Place Due Item Then ThenAll demands)
namespace ScanAsks
open DrainRun
open SeedNeeds (Table Entry)
open ProviderPick (number)

private theorem ok_same {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

variable {a : Archives} {us : List (List Shelf)} {place : Object → Place} {start reg : List Object}

/-- The reference of a slot, with its turn after the look at the member that makes it. -/
noncomputable def later (a : Archives) (start reg : List Object) (us : List (List Shelf)) (place : Object → Place) (now : Due) (q : Slot) : Item :=
  ⟨q.wait a,now.next ((table a start reg us place).size (place (chosen a q.user q.demand)).unit) (place (chosen a q.user q.demand))⟩

theorem appends_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {d : Demand} (plain : d.upgrade = false) {qs : List Slot}
    (up : ¬Served live d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due)
    (run : Appends a t flags own i o d qs) : ∃ more idle, Then (table a start reg us place) live now o d more ∧
      more.Perm (idle ++ qs.map (later a start reg us place now)) ∧ (∀ e ∈ idle, e.wait.provider ∈ live) ∧ ∀ q ∈ qs, q.user = o ∧ q.demand = d ∧ ¬Served live d ∧ Provides d.ref.key (chosen a o d) := by
  have file := at_.sub _ _ here
  unfold Appends at run
  cases e : a.entry d.ref.key with
  | none =>
    rw [e] at run
    subst run
    refine ⟨[],[],.absent fun y z offer => ?_,by simp,by simp,by simp⟩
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
      obtain ⟨rfl,_⟩ := rest
      exact ⟨[],[],.defined (by by_contra h; cases why.mpr h),by simp,by simp,by simp⟩
    | true =>
      rw [ite_eq_left rfl] at rest
      obtain ⟨l,r,made,rfl⟩ := rest
      have open_ := why.mp rfl
      obtain ⟨x,row,key⟩ := offer
      have some_ : ∃ y, Lazy us y ∧ Offers .gnu d y := ⟨p,(s.members p).mpr ⟨_,place_⟩,.inl (by decide),x,row,⟨key,.inl plain⟩,.inl plain⟩
      have one := Then.queued (t := table a start reg us place) (now := now) open_ some_ (up open_ some_)
      obtain ⟨r',made',shape⟩ := MemberReference.queued flags l pick (at_.inside _ p place_) at_.free
      cases ok_same (made'.symm.trans made)
      rcases shape with ⟨on,rfl⟩ | ⟨_,q,rfl,new⟩
      · refine ⟨_,[⟨⟨o,d,chosen a o d⟩,_⟩],one,.refl _,fun e m => ?_,by simp⟩
        cases List.mem_singleton.mp m
        change chosen a o d ∈ live
        rw [chose]; exact (at_.flag _ p place_).mp on
      · refine ⟨_,[],one,.refl _,by simp,fun q' m => ?_⟩
        cases List.mem_singleton.mp m
        exact ⟨rfl,rfl,open_,by rw [chose]; exact ⟨x,row,key⟩⟩

/-- All names of the member. -/
theorem appended_then {t : Table} {live : List Object} {flags : Slice Bool} {own : Owners} (s : Seated a us place)
    (at_ : At a t live flags) {i : Std.Usize} {o : Object} (here : a.member i.val = some o) {ds : List Demand} (plain : ∀ d ∈ ds, d.upgrade = false) {qs : List Slot}
    (up : ∀ d ∈ ds, ¬Served live d → (∃ y, Lazy us y ∧ Offers .gnu d y) → (place o).unit ≤ (place (chosen a o d)).unit) (now : Due)
    (run : Appended a t flags own i o ds qs) : ∃ more idle, ThenAll (table a start reg us place) live now o ds more ∧
      more.Perm (idle ++ qs.map (later a start reg us place now)) ∧ (∀ e ∈ idle, e.wait.provider ∈ live) ∧ ∀ q ∈ qs, q.user = o ∧ q.demand ∈ ds ∧ ¬Served live q.demand ∧ Provides q.demand.ref.key (chosen a q.user q.demand) := by
  induction run with
  | nil => exact ⟨[],[],.nil,by simp,by simp,by simp⟩
  | @cons d ds qs more one _ ih =>
    obtain ⟨m1,i1,t1,p1,l1,q1⟩ := appends_then (start := start) (reg := reg) s at_ here (plain _ (by simp)) (up _ (by simp)) now one
    obtain ⟨m2,i2,t2,p2,l2,q2⟩ := ih (fun d m => plain d (by simp [m])) fun d m => up d (by simp [m])
    refine ⟨m1 ++ m2,i1 ++ i2,.cons t1 t2,?_,fun e m => ?_,fun q m => ?_⟩
    · rw [List.map_append]
      refine (p1.append p2).trans ?_
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _
    · rcases List.mem_append.mp m with m | m
      · exact l1 e m
      · exact l2 e m
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨u,v,w,z⟩ := q1 q m; exact ⟨u,by simp [v],v ▸ w,by rw [u,v]; exact z⟩
      · obtain ⟨u,v,w,z⟩ := q2 q m; exact ⟨u,by simp [v],w,z⟩
#print axioms appended_then
end ScanAsks
