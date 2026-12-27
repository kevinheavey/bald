import DynPlaceLoad
import CoreLinkLayout

/-! Page bounds for the default LOAD walk. Charge section alignment and
RELRO padding to the inputs, independent of the resulting addresses. -/
namespace DriverLoadPages
open Relr.Dynamic.Place Relr.Dynamic.Place.Mir CoreLink.Layout

def sectionCost (x : Input) := 4096 + x.align + x.size

def cost (g : Group) :=
  (match g.start with
    | .after _ a => 4096 + a
    | _ => reserve g.start) + (g.sections.map sectionCost).sum + 4096

private theorem roundBound (v a : Nat) : up v a ≤ v+a := by
  by_cases h : a = 0
  · simp [h,up,skew]
  exact Nat.le_of_lt (skew_min v 0 a (by omega)).2.2.1

private theorem stepBound (v f : Nat) (s : State) (x : Input) :
    (advanceState ⟨4096,v,f,false⟩ s x).v ≤ s.v + sectionCost x := by
  let c : Config := ⟨4096,v,f,false⟩
  have init : initial c s x ≤ s.v+4096 := by
    simp only [initial,extra,c,gap,Bool.false_eq_true,ite_false,Nat.add_zero]
    split
    · exact roundBound ..
    · omega
  unfold advanceState
  dsimp only
  split
  · omega
  split
  · exact Nat.le_add_right ..
  next h =>
    change addr c s x + x.size ≤ _
    rw [addr,ite_eq_right h]
    unfold sectionCost
    have := roundBound (initial c s x) x.align
    omega

private theorem walkBound {v f : Nat} {s t : State} {xs : List Input} {rs}
    (ok : walk ⟨4096,v,f,false⟩ s xs = some (rs,t)) :
    t.v ≤ s.v + (xs.map sectionCost).sum := by
  induction xs generalizing s rs with
  | nil => simp [walk] at ok; simp [ok.2]
  | cons x xs ih =>
    let c : Config := ⟨4096,v,f,false⟩
    change walk c s (x::xs) = _ at ok
    cases check : checked c s x with
    | false => simp [walk,check,guard] at ok; contradiction
    | true =>
      cases rest : walk c (advanceState c s x) xs with
      | none => simp [walk,check,guard,rest] at ok
      | some pair =>
        obtain ⟨out,u⟩ := pair
        simp [walk,check,guard,rest] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have := ih rest
        have := stepBound v f s x
        simp only [List.map_cons,List.sum_cons]
        unfold c at *
        omega

/-- Only the first group can reserve headers. Both file-padding policies
are allowed for subsequent groups. -/
def Ordinary (first : Bool) (gs : List Group) : Prop :=
  match gs with
  | [] => True
  | g::rest => (match g.start with
      | .headers _ => first = true
      | .after .. => True
      | .declared .. => False) ∧ Ordinary false rest

private theorem startBound {first : Bool} {cur : Cursor} {g : Group} {gs}
    (ordinary : Ordinary first (g::gs)) (ok : acceptStart 4096 cur g.start) :
    let o := origin 4096 cur g.start
    (first = false → alignUp cur.v 4096 ≤ o.v/4096*4096) ∧
    o.v + reserve g.start + (g.sections.map sectionCost).sum + 4096 ≤ cur.v + cost g := by
  rw [Ordinary] at ordinary
  have rule := ordinary.1
  unfold cost
  cases h : g.start with
  | declared v p => rw [h] at rule; contradiction
  | headers n =>
    rw [h] at rule
    change first = true at rule
    simp [origin,rule,Nat.add_assoc]
  | after pad a =>
    rw [h] at ok
    let v := (segment cur.v cur.f 4096 pad).1
    have lo : up cur.v 4096 ≤ v :=
      (segment_start cur.v cur.f 4096 pad (by decide)).2.2.2.1
    have hi : v ≤ cur.v + 4096 := by
      have := roundBound cur.v 4096
      cases pad <;> simp only [v,segment,Bool.false_eq_true,ite_false,ite_true]
      · split <;> omega
      · exact this
    have := aligned cur.v 4096 (by decide)
    have := (aligned v a (valid_pos ok)).1
    have := roundBound v a
    change (first = false → alignUp cur.v 4096 ≤ up v a / 4096 * 4096) ∧
      up v a + 0 + _ + 4096 ≤ cur.v + (4096 + a + _ + 4096)
    simp only [alignUp,show (4096 : Nat) ≠ 0 by decide,ite_false]
    omega

private theorem oneBound {first : Bool} {cur : Cursor} {g : Group} {gs} {l : Load}
    (ordinary : Ordinary first (g::gs)) (ok : one 4096 cur g = some l) :
    (first = false → alignUp cur.v 4096 ≤ l.v/4096*4096) ∧
    l.v + l.mem ≤ cur.v + cost g := by
  simp only [one,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at ok
  obtain ⟨_,pre,⟨rs,t⟩,walked,_,_,done⟩ := ok
  split at pre
  · rename_i h
    cases done
    simp only [Bool.and_eq_true] at h
    obtain ⟨lo,hi⟩ := startBound ordinary h.1.1.2
    have steps := walkBound walked
    have := roundBound t.v 4096
    refine ⟨lo,?_⟩
    dsimp only [seed] at steps ⊢
    split <;> omega
  · contradiction

private theorem sequence {first : Bool} {cur : Cursor} {gs : List Group} {ls : List Load}
    (ordinary : Ordinary first gs) (ok : loads 4096 cur gs = some ls)
    (small : cur.v + (gs.map cost).sum ≤ 2^47) :
    (first = false → ∀ l ∈ ls.head?, alignUp cur.v 4096 ≤ l.v/4096*4096) ∧
    (∀ l ∈ ls, l.f % 4096 = l.v % 4096 ∧ l.v+l.mem ≤ 2^47) ∧
    ∀ p ∈ ls.zip (ls.drop 1), alignUp (p.1.v+p.1.mem) 4096 ≤ p.2.v/4096*4096 := by
  induction gs generalizing first cur ls with
  | nil => simp [loads] at ok; simp [ok]
  | cons g gs ih =>
    simp only [loads,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨l,start,rest,tail,done⟩ := ok
    cases done
    obtain ⟨lo,hi⟩ := oneBound ordinary start
    have same := (one_sound start).2.2.1
    rw [Ordinary] at ordinary
    simp only [List.map_cons,List.sum_cons] at small
    obtain ⟨next,each,pairs⟩ := ih ordinary.2 tail (by dsimp only [Load.endPos]; omega)
    refine ⟨by simpa using lo, List.forall_mem_cons.mpr ⟨⟨same.symm,by omega⟩,each⟩,?_⟩
    cases rest with
    | nil => simp
    | cons r rs =>
      rw [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.forall_mem_cons]
      exact ⟨next rfl r (by simp),pairs⟩

/-- The per-load and consecutive-load facts needed by the system reader. -/
theorem placedPages {cur : Cursor} {gs : List Group} {ls : List Load}
    (ordinary : Ordinary true gs) (ok : loads 4096 cur gs = some ls)
    (small : cur.v + (gs.map cost).sum ≤ 2^47) :
    (∀ l ∈ ls, l.f % 4096 = l.v % 4096 ∧ l.v+l.mem ≤ 2^47) ∧
    ∀ p ∈ ls.zip (ls.drop 1), alignUp (p.1.v+p.1.mem) 4096 ≤ p.2.v/4096*4096 :=
  (sequence ordinary ok small).2

#print axioms placedPages
end DriverLoadPages
