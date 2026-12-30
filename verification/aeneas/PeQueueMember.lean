import PeQueueLibrary

/-! What Bald does with a member before and after it is read (`begin_member`, `finish_member`). -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
variable {σ : Type} [Foreign σ] [Calls σ]
open PeQueue (State)

theorem plainly_inj {m n : Std.Usize × Std.U64} (h : plainly m = plainly n) : m = n := by
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := n
  obtain ⟨one,two⟩ := Prod.mk.inj h
  exact Prod.ext (UScalar.eq_of_val_eq one) (UScalar.eq_of_val_eq two)

theorem member_eq (x y : Std.Usize × Std.U64) :
    (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqU64).partialEqInst.eq x y = ok (decide (x = y)) := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  simp only [core.tuple.PartialEqPair.eq]
  by_cases e : a = c <;> by_cases f : b = d <;> simp [e,f]

/-- **`Selection::begin_member`** says whether the member is new, and then notes it. -/
theorem begin_ok {spot} {q : Queue} {sel : Selection} {s : State} {m : Std.Usize × Std.U64} {reason : Std.Usize} {banned} {b : Bool}
    (none_ : banned.keys = []) (h : Selection.begin_member q.selection m reason banned = ok (b,sel)) (shows : Shows spot q s) :
    b = !s.pulled (plainly m) ∧ Shows spot {q with selection := sel}
      (if s.pulled (plainly m) then s else {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]}) := by
  unfold Selection.begin_member at h
  obtain ⟨n,_,h⟩ := bind_ok.mp h
  obtain ⟨b0,found,h⟩ := bind_ok.mp h
  have : b0 = false := by
    unfold std.collections.hash.set.HashSet.contains at found
    rw [none_] at found
    exact (same found).symm
  subst this
  obtain ⟨⟨b1,hs⟩,ins,h⟩ := bind_ok.mp h
  rw [std.collections.hash.set.HashSet.insert.spec _ _ _ fun y => member_eq y m] at ins
  have pulled := shows.pulled m
  by_cases old : m ∈ q.selection.pulled.keys
  · rw [ite_eq_left old] at ins
    obtain ⟨one,rfl⟩ := Prod.mk.inj (same ins)
    have : b1 = false := by rw [← one]; simp [old]
    subst this
    rw [decide_eq_true old] at pulled
    rw [pulled]
    obtain ⟨b2,_,h⟩ := bind_ok.mp h
    cases b2 with
    | true =>
      cases same h
      exact ⟨rfl,shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
    | false =>
      obtain ⟨is,claim,h⟩ := bind_ok.mp h
      cases same h
      unfold bald_archive_extract.IdState.claim at claim
      obtain ⟨_,_,claim⟩ := bind_ok.mp claim
      cases same claim
      exact ⟨rfl,shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩
  · rw [ite_eq_right old] at ins
    obtain ⟨one,rfl⟩ := Prod.mk.inj (same ins)
    have : b1 = true := by rw [← one]; simp [old]
    subst this
    rw [decide_eq_false old] at pulled
    rw [pulled]
    obtain ⟨v,push,h⟩ := bind_ok.mp h
    have push := PartialLoop.pushed _ push
    have marked : ∀ n, PeQueue.mark s.pulled (plainly m) (plainly n) = decide (n ∈ m :: q.selection.pulled.keys) := fun n => by
      simp only [PeQueue.mark,shows.pulled,List.mem_cons,Bool.decide_or]
      congr 1
      exact decide_eq_decide.mpr ⟨plainly_inj,fun e => by rw [e]⟩
    have order : v.val.map plainly = (s.loaded ++ [PeQueue.Job.member (plainly m) reason.val]).filterMap spot.member := by
      rw [push,List.map_append,shows.order,List.filterMap_append]; rfl
    -- Whatever is noted about the name.
    have all : ∀ suspects, Shows spot {q with selection := {q.selection with pulled := ⟨m :: q.selection.pulled.keys⟩, order := v, fetched := n, suspects}}
        {s with pulled := PeQueue.mark s.pulled (plainly m), loaded := s.loaded ++ [.member (plainly m) reason.val]} := fun _ =>
      ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,marked,order,shows.anti,shows.noted⟩
    obtain ⟨b2,_,h⟩ := bind_ok.mp h
    cases b2 with
    | false => cases same h; exact ⟨rfl,all _⟩
    | true =>
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨b3,_,h⟩ := bind_ok.mp h
      cases b3 with
      | false => cases same h; exact ⟨rfl,all _⟩
      | true =>
        obtain ⟨_,_,h⟩ := bind_ok.mp h
        cases same h; exact ⟨rfl,all _⟩

/-- **`Queue::finish_member`** reads the member. -/
theorem finish_ok (wide : System.Platform.numBits = 64) {spot} {q r : Queue} {s : State} {p : bald_pe_extract_steps.Parsed}
    {fresh : Option bald_pe_extract_fresh.Fresh} {reason : Std.Usize} {u} (plain : p.anti_dependencies.val = [])
    (spelt : ∀ x ∈ p.alternates.val, x.1.val.map (·.val) = spot.key x.2.1.val) (h : Queue.finish_member q p fresh reason = ok (.Ok u,r))
    (shows : Shows spot q s) : Shows spot r (s.take (readsOf p fresh)) := by
  unfold Queue.finish_member at h
  obtain ⟨⟨r1,q1⟩,parse,h⟩ := bind_ok.mp h
  cases r1 with
  | Err e => obtain ⟨_,b,h⟩ := bind_ok.mp h; cases same b; exact (failed h).elim
  | Ok _ =>
  obtain ⟨_,b,h⟩ := bind_ok.mp h
  cases same b
  have shows := parse_ok wide plain spelt parse shows
  obtain ⟨b2,_,h⟩ := bind_ok.mp h
  cases b2 with
  | true => cases same h; exact shows
  | false =>
    obtain ⟨is,claim,h⟩ := bind_ok.mp h
    cases same h
    unfold bald_archive_extract.IdState.claim at claim
    obtain ⟨_,_,claim⟩ := bind_ok.mp claim
    cases same claim
    exact ⟨shows.defined,shows.needed,shows.provider,shows.settled,shows.queue,shows.read,shows.sound,shows.plain,shows.pulled,shows.order,shows.anti,shows.noted⟩

#print axioms begin_ok

end PeQueueRust
