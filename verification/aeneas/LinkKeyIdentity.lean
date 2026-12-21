import LinkKeyRegions

/-! In the combined table, equal global IDs identify the same shard
and the same original key or unkeyed name comparison. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3500000

structure Label where
  shard : Nat
  symbol : Name
  deriving DecidableEq

def Admits (ss : List Shard) (q : Label) :=
  ∃ s, ss[q.shard]? = some s ∧ s.Occurs q.symbol

def Routed (ss : List Shard) (bs : Bases) (q : Label) (x : Occurrence) :=
  ∃ s, ss[q.shard]? = some s ∧ s.Occurs q.symbol ∧ bs.val[q.shard]? = some x.base ∧
    x.source = s.source q.symbol

variable {ss : List Shard} {total : Std.U32} {bs : Bases} {t : Table}

private theorem later {i j : Nat} (le : i ≤ j) : startOf ss i ≤ startOf ss j := by
  have split : ss.take j = ss.take i ++ (ss.drop i).take (j-i) := by
    rw [← List.take_add,Nat.add_sub_of_le le]
  rw [startOf,startOf,split,capacity,capacity,List.map_append,List.sum_append]
  omega

private theorem after {i : Nat} {s : Shard} (hit : ss[i]? = some s) :
    startOf ss (i+1) = startOf ss i + s.size := by
  obtain ⟨inRange,read⟩ := List.getElem?_eq_some_iff.mp hit
  rw [startOf,startOf,List.take_succ_eq_append_getElem inRange,read,
    capacity,capacity,List.map_append,List.sum_append]
  simp

theorem Allocated.route (h : Allocated ss total bs t) {q : Label} (present : Admits ss q) :
    ∃ x, Routed ss bs q x := by
  obtain ⟨s,hit,occ⟩ := present
  obtain ⟨b,read,_,_⟩ := h.loaded _ _ hit
  exact ⟨⟨b,s.source q.symbol⟩,s,hit,occ,read,rfl⟩

theorem Allocated.number (h : Allocated ss total bs t) {q : Label} {x : Occurrence}
    (route : Routed ss bs q x) :
    ∃ s id, ss[q.shard]? = some s ∧ s.Occurs q.symbol ∧ Numbered t x id ∧
      id.val = startOf ss q.shard + s.ordinal q.symbol ∧ id.val < total.val := by
  obtain ⟨b,source⟩ := x
  obtain ⟨s,hit,occ,read,rfl⟩ := route
  obtain ⟨base,get,origin,ok⟩ := h.loaded _ _ hit
  have eq : base = b := Option.some.inj (get.symm.trans read)
  subst base
  have lt := Shard.bound occ
  have fit := ok.fit
  have endAt := later (ss := ss) (show q.shard+1 ≤ ss.length from (List.getElem?_eq_some_iff.mp hit).1)
  rw [after hit,show startOf ss ss.length = capacity ss by simp [startOf],← h.count] at endAt
  refine ⟨s,_,hit,occ,Shard.native ok occ,?_,?_⟩ <;>
    rw [narrow_val (by omega)] <;> omega

private theorem identify {i j : Nat} {a b : Shard} {x y : Name}
    (hi : ss[i]? = some a) (hj : ss[j]? = some b)
    (ax : a.Occurs x) (by' : b.Occurs y)
    (eq : startOf ss i + a.ordinal x = startOf ss j + b.ordinal y) :
    i = j ∧ x = y := by
  rcases Nat.lt_trichotomy i j with lt | same | gt
  · have start := later (ss := ss) (i := i+1) (j := j) lt
    rw [after hi] at start
    have endAt := Shard.bound ax
    omega
  · subst j
    have sameShard := Option.some.inj (hi.symm.trans hj)
    subst b
    exact ⟨rfl,Shard.injective ax by' (Nat.add_left_cancel eq)⟩
  · have start := later (ss := ss) (i := j+1) (j := i) gt
    rw [after hj] at start
    have endAt := Shard.bound by'
    omega

theorem Allocated.identity (h : Allocated ss total bs t) {p q : Label} {x y : Occurrence}
    {id : Std.U32} (left : Routed ss bs p x) (right : Routed ss bs q y)
    (nx : Numbered t x id) (ny : Numbered t y id) : p = q := by
  obtain ⟨a,i,hi,ax,ix,eqi,_⟩ := h.number left
  obtain ⟨b,j,hj,by',jy,eqj,_⟩ := h.number right
  have l : i = id := by simpa using (agreement ix).1.symm.trans (agreement nx).1
  have r : j = id := by simpa using (agreement jy).1.symm.trans (agreement ny).1
  subst i j
  obtain ⟨eq,src⟩ := identify hi hj ax by' (eqi.symm.trans eqj)
  exact congrArg₂ Label.mk eq src

end LinkReference.Keys
