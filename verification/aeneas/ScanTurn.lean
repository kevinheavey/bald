import ScanVisits

/-! One turn of the loop over GNU ld's scan. The references that wait are a list of
`Spot`s, and `pop`, `push` and `discard_current` change that list as the hand-written
scan does: the earliest reference has its turn. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline bald_resolve_extract_waiting.scan
open LinkResolve
open ScanVisits
namespace ScanTurn

/-- The reference at `position` of the queue waits for this visit and sweep, for the member with this number. -/
structure Spot where
  position : Nat
  member : Nat
  visit : Visit
  sweep : Std.U32

def Spot.key (x : Spot) : Nat × Nat := (ScanQueue.code x.visit x.sweep.val,x.member * 2^32 + x.position)

/-- When the hand-written scan looks at the member. -/
def Spot.time (size : Nat → Nat) (place : Nat → Place) (x : Spot) : Due := due size x.visit.pass.val x.sweep.val (place x.member)

/-- The queue holds these references, each for a visit to the archive of its member. -/
structure Held (o : ScanOrder) (w : Waiting) (spots : List Spot) : Prop where
  good : ScanQueue.Good w
  same : (ScanQueue.waits w).Perm (spots.map Spot.key)
  fits : ∀ x ∈ spots, x.position < 2^32 ∧ x.member < 2^32 ∧ x.member < o.rank.val.length ∧ To o x.visit x.member

theorem code_inj {v w : Visit} {s t : Std.U32} (e : ScanQueue.code v s.val = ScanQueue.code w t.val) : v = w ∧ s = t := by
  have word (x : Std.U32) : x.val < 2^32 := x.bv.isLt
  obtain ⟨a,b,c⟩ := v
  obtain ⟨d,e',f⟩ := w
  have := word a; have := word b; have := word c; have := word s
  have := word d; have := word e'; have := word f; have := word t
  unfold ScanQueue.code at e
  dsimp only at e
  have h1 : a = d := UScalar.eq_of_val_eq (by omega)
  have h2 : b = e' := UScalar.eq_of_val_eq (by omega)
  have h3 : c = f := UScalar.eq_of_val_eq (by omega)
  have h4 : s = t := UScalar.eq_of_val_eq (by omega)
  exact ⟨by rw [h1,h2,h3],h4⟩

private theorem pick {l : List Spot} {k : Nat × Nat} {r : List (Nat × Nat)} (h : (l.map Spot.key).Perm (k :: r)) :
    ∃ x rest, l.Perm (x :: rest) ∧ x.key = k ∧ r.Perm (rest.map Spot.key) := by
  obtain ⟨x,mx,ex⟩ := List.mem_map.mp (h.symm.subset List.mem_cons_self)
  obtain ⟨a,b,rfl⟩ := List.append_of_mem mx
  refine ⟨x,a ++ b,List.perm_middle,ex,?_⟩
  have := (List.perm_middle.map Spot.key).symm.trans h
  rw [List.map_cons,ex] at this
  exact (List.perm_cons k).mp this.symm

variable {o : ScanOrder} {size : Nat → Nat} {place : Nat → Place}

/-- If nothing waits, the loop ends. Otherwise the reference that the hand-written scan looks at first has its turn. -/
theorem turn_exact (b : Placed o size place) {w : Waiting} {spots : List Spot} (held : Held o w spots) :
    (spots = [] → ∃ u, w.pop = ok (none,u)) ∧ (spots ≠ [] → ∃ x rest i u, w.pop = ok (some (x.visit,x.sweep,i),u) ∧ i.val = x.position ∧
      spots.Perm (x :: rest) ∧ Held o u rest ∧ (∀ y ∈ rest, ¬(y.time size place).Lt (x.time size place)) ∧
      u.priority.val = ScanQueue.code x.visit x.sweep.val ∧ u.buckets.val.length = w.buckets.val.length) := by
  obtain ⟨stop,go⟩ := ScanQueue.pop_exact w held.good
  constructor
  · intro e
    subst e
    obtain ⟨u,run,_⟩ := stop held.same.eq_nil
    exact ⟨u,run⟩
  · intro ne
    obtain ⟨v,s,i,t,u,run,good,perm,low,least,now,len⟩ := go fun e => ne (by have := held.same; rw [e] at this; exact List.map_eq_nil_iff.mp this.nil_eq.symm)
    obtain ⟨x,rest,split_,kx,same⟩ := pick (held.same.symm.trans perm)
    obtain ⟨kv,kt⟩ := Prod.mk.inj kx
    obtain ⟨rfl,rfl⟩ := code_inj kv
    have mx : x ∈ spots := split_.symm.subset List.mem_cons_self
    obtain ⟨px,sx,hx,tx⟩ := held.fits x mx
    have sub (y) (m : y ∈ rest) : y ∈ spots := split_.symm.subset (List.mem_cons_of_mem _ m)
    refine ⟨x,rest,i,u,run,by omega,split_,⟨good,same,fun y m => held.fits y (sub y m)⟩,fun y m lt => ?_,now,len⟩
    obtain ⟨py,sy,hy,ty⟩ := held.fits y (sub y m)
    have order := (code_order b hy hx ty tx y.sweep x.sweep).mpr lt
    have := least y.key (held.same.symm.subset (List.mem_map_of_mem (sub y m)))
    unfold ScanQueue.Before Spot.key at this
    dsimp only at this
    omega

/-- One more reference waits. -/
theorem push_spot {w : Waiting} {spots : List Spot} (held : Held o w spots) (v : Visit) (s : Std.U32) (m i : Std.Usize)
    (hm : m.val < 2^32) (hi : i.val < 2^32) (within : m.val < o.rank.val.length) (at_ : To o v m.val)
    (room : spots.length < Usize.max) {u : Waiting} (run : w.push (v,s) m i = ok u) : Held o u (⟨i.val,m.val,v,s⟩ :: spots) := by
  obtain ⟨u',run',good,perm,_⟩ := ScanQueue.push_exact w held.good v s m i hm hi (by rw [held.same.length_eq,List.length_map]; exact room) (.inr ⟨u,run⟩)
  have same : u' = u := by simpa using run'.symm.trans run
  subst same
  refine ⟨good,perm.trans (List.Perm.cons _ held.same),fun x mx => ?_⟩
  rcases List.mem_cons.mp mx with e | mx
  · subst e; exact ⟨hi,hm,within,at_⟩
  · exact held.fits x mx

/-- `discard_current` drops only references to that member. -/
theorem discard_spots {w : Waiting} {spots : List Spot} (held : Held o w spots) (m : Std.Usize) :
    ∃ u gone rest, w.discard_current m = ok u ∧ spots.Perm (gone ++ rest) ∧ Held o u rest ∧ (∀ x ∈ gone, x.member = m.val) ∧
      u.buckets.val.length = w.buckets.val.length := by
  obtain ⟨u,gone,run,good,perm,are,_,len⟩ := ScanQueue.discard_exact w held.good m
  have take (l : List Nat) : ∀ {spots : List Spot} {r : List (Nat × Nat)} {k : Nat}, (spots.map Spot.key).Perm (l.map (fun t => (k,t)) ++ r) →
      ∃ a rest, spots.Perm (a ++ rest) ∧ r.Perm (rest.map Spot.key) ∧ ∀ x ∈ a, x.member * 2^32 + x.position ∈ l := by
    induction l with
    | nil => intro spots r k h; exact ⟨[],spots,.refl _,h.symm,by simp⟩
    | cons t l ih =>
      intro spots r k h
      obtain ⟨x,rest,split_,kx,same⟩ := pick h
      obtain ⟨a,rest',split',same',in_⟩ := ih same.symm
      refine ⟨x :: a,rest',split_.trans (List.Perm.cons _ split'),same',fun y m => ?_⟩
      rcases List.mem_cons.mp m with e | m
      · subst e; rw [(Prod.mk.inj kx).2]; simp
      · exact List.mem_cons_of_mem _ (in_ y m)
  obtain ⟨a,rest,split_,same,in_⟩ := take gone (held.same.symm.trans perm)
  refine ⟨u,a,rest,run,split_,⟨good,same,fun x m => held.fits x (split_.symm.subset (by simp [m]))⟩,fun x m => ?_,len⟩
  have := are _ (in_ x m)
  have := (held.fits x (split_.symm.subset (by simp [m]))).1
  omega

#print axioms turn_exact
#print axioms push_spot
#print axioms discard_spots
end ScanTurn
