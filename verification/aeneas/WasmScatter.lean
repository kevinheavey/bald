import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.EquivFin

/-! A counting sort by groups, without Rust. Each element goes to the start of its group, plus the number of elements of the group before
it. No two go to one place, so the result has the same elements. -/
namespace WasmScatter

/-- Where the group `g` starts, if the groups come in the order `order` and `ids` has the group of each element. -/
def start (order ids : List Nat) (g : Nat) : Nat := ((order.takeWhile (· ≠ g)).map ids.count).sum

/-- Where element `i` of group `g` goes. -/
def place (order ids : List Nat) (i g : Nat) : Nat := start order ids g+(ids.take i).count g

theorem before {ids : List Nat} {i g : Nat} (h : ids[i]? = some g) : (ids.take i).count g < ids.count g := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have := congrArg (List.count g) (List.take_append_drop i ids)
  rw [List.drop_eq_getElem_cons lt, eq, List.count_append, List.count_cons_self] at this
  omega

/-- Two groups do not overlap. -/
theorem apart {order ids : List Nat} {a b : Nat} (ha : a ∈ order) (ne : a ≠ b) :
    start order ids a+ids.count a ≤ start order ids b ∨ b ∈ order.takeWhile (· ≠ a) := by
  induction order with
  | nil => simp at ha
  | cons x rest ih =>
    unfold start
    by_cases xa : x = a
    · subst xa
      left
      simp [ne]
    · by_cases xb : x = b
      · right; subst xb; simp [xa]
      · rcases ih ((List.mem_cons.mp ha).resolve_left (Ne.symm xa)) with h | h
        · left
          simp only [start, ne_eq, decide_not] at h
          simp only [ne_eq, decide_not, xa, xb, decide_false, Bool.not_false, List.takeWhile_cons_of_pos, List.map_cons, List.sum_cons]
          omega
        · right
          simp only [ne_eq, xa, not_false_eq_true, decide_true, List.takeWhile_cons_of_pos, List.mem_cons]
          exact .inr h

theorem ordered {order : List Nat} {a b : Nat} (h : b ∈ order.takeWhile (· ≠ a)) : a ∉ order.takeWhile (· ≠ b) := by
  induction order with
  | nil => simp at h
  | cons x rest ih =>
    by_cases xa : x = a
    · subst xa; simp at h
    · by_cases xb : x = b
      · subst xb; simp
      · simp only [ne_eq, xa, not_false_eq_true, decide_true, List.takeWhile_cons_of_pos, List.mem_cons] at h
        have := ih (h.resolve_left (Ne.symm xb))
        simpa [xb, Ne.symm xa] using this

theorem place_inj {order ids : List Nat} (all : ∀ g ∈ ids, g ∈ order) {i j a b : Nat} (hi : ids[i]? = some a) (hj : ids[j]? = some b)
    (same : place order ids i a = place order ids j b) : i = j := by
  have li := before hi
  have lj := before hj
  unfold place at same
  by_cases ab : a = b
  · subst ab
    have mono : ∀ {p q : Nat}, p < q → ids[p]? = some a → (ids.take p).count a < (ids.take q).count a := by
      intro p q lt hp
      have hp' : (ids.take q)[p]? = some a := by rw [List.getElem?_take_of_lt lt]; exact hp
      have := before hp'
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at this
    rcases Nat.lt_trichotomy i j with lt | eq | lt
    · have := mono lt hi; omega
    · exact eq
    · have := mono lt hj; omega
  · exfalso
    have ma := all a (List.mem_of_getElem? hi)
    have mb := all b (List.mem_of_getElem? hj)
    rcases apart (ids := ids) ma ab with h | h
    · omega
    · rcases apart (ids := ids) mb (Ne.symm ab) with g | g
      · omega
      · exact ordered h g

/-- **The result is a permutation.** -/
theorem perm {α : Type} {order ids : List Nat} {src out : List α} (len : ids.length = src.length) (size : out.length = src.length)
    (all : ∀ g ∈ ids, g ∈ order) (put : ∀ i g, ids[i]? = some g → out[place order ids i g]? = src[i]?) : out.Perm src := by
  classical
  have at_ : ∀ i : Fin src.length, ∃ j : Fin src.length, out[j.val]? = src[i.val]? ∧ ∃ g, ids[i.val]? = some g ∧ j.val = place order ids i g := by
    intro i
    have hi : ids[i.val]? = some ids[i.val] := List.getElem?_eq_getElem (by omega)
    have h := put _ _ hi
    rw [List.getElem?_eq_getElem i.isLt] at h
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨⟨place order ids i.val ids[i.val], size ▸ lt⟩, h.trans (List.getElem?_eq_getElem i.isLt).symm, _, hi, rfl⟩
  choose f hf g hg hp using at_
  have inj : Function.Injective f := fun i j e => Fin.ext (place_inj all (hg i) (hg j) (by rw [← hp, ← hp, e]))
  let e : Equiv.Perm (Fin src.length) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have one : src = List.ofFn fun i : Fin src.length => src[i.val] := List.ofFn_getElem.symm
  have two : out = List.ofFn fun j : Fin src.length => out[j.val]'(by rw [size]; exact j.isLt) := by
    apply List.ext_getElem (by simp [size])
    intro i h1 h2; simp
  have same : (fun i : Fin src.length => src[i.val]) = (fun j : Fin src.length => out[j.val]'(by rw [size]; exact j.isLt)) ∘ e := by
    funext i
    have := hf i
    rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem (by rw [size]; exact (f i).isLt)] at this
    exact (Option.some.inj this).symm
  rw [two]
  conv_rhs => rw [one, same]
  exact (Equiv.Perm.ofFn_comp_perm e _).symm

/-- Where the group at position `k` starts. -/
def edge (order ids : List Nat) (k : Nat) : Nat := ((order.take k).map ids.count).sum

theorem edge_succ {order ids : List Nat} {k g : Nat} (h : order[k]? = some g) : edge order ids (k+1) = edge order ids k+ids.count g := by
  unfold edge
  rw [List.take_add_one, h]
  simp

theorem edge_start {order : List Nat} (ids : List Nat) (once : order.Nodup) {k g : Nat} (h : order[k]? = some g) :
    start order ids g = edge order ids k := by
  unfold start edge
  congr 2
  induction order generalizing k with
  | nil => simp at h
  | cons x rest ih =>
    obtain ⟨out, once⟩ := List.nodup_cons.mp once
    cases k with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; simp [h]
    | succ k =>
      have h : rest[k]? = some g := by simpa using h
      have ne : x ≠ g := fun e => out (e ▸ List.mem_of_getElem? h)
      simp only [ne_eq, ne, not_false_eq_true, decide_true, List.takeWhile_cons_of_pos, List.take_succ_cons]
      rw [ih once h]

/-- Each group has one element behind each smaller number of elements. -/
theorem nth {ids : List Nat} {g m : Nat} (h : m < ids.count g) : ∃ i : Nat, ids[i]? = some g ∧ (ids.take i).count g = m := by
  induction ids generalizing m with
  | nil => simp at h
  | cons x rest ih =>
    by_cases is : x = g
    · subst is
      rw [List.count_cons_self] at h
      cases m with
      | zero => exact ⟨0, by simp⟩
      | succ m =>
        obtain ⟨i, at_, eq⟩ := ih (m := m) (by omega)
        exact ⟨i+1, by simpa using at_, by simp [eq]⟩
    · rw [List.count_cons_of_ne is] at h
      obtain ⟨i, at_, eq⟩ := ih h
      exact ⟨i+1, by simpa using at_, by simp [is, eq]⟩

/-- Between the bounds of a group are elements of that group. -/
theorem inside {α : Type} {order ids : List Nat} {src out : List α} (once : order.Nodup)
    (put : ∀ i g : Nat, ids[i]? = some g → out[place order ids i g]? = src[i]?) {k g p : Nat} (h : order[k]? = some g)
    (low : edge order ids k ≤ p) (high : p < edge order ids (k+1)) : ∃ i : Nat, ids[i]? = some g ∧ out[p]? = src[i]? := by
  rw [edge_succ h] at high
  obtain ⟨i, at_, eq⟩ := nth (ids := ids) (g := g) (m := p-edge order ids k) (by omega)
  refine ⟨i, at_, ?_⟩
  rw [← put i g at_, place, edge_start ids once h, eq]
  congr 1; omega

/-- The elements of a group, in their order. -/
def members {α : Type} (ids : List Nat) (src : List α) (g : Nat) : List α := ((ids.zip src).filter fun r => r.1 == g).map (·.2)

theorem members_length {α : Type} {ids : List Nat} {g : Nat} : ∀ {src : List α}, ids.length = src.length → (members ids src g).length = ids.count g := by
  induction ids with
  | nil => intro src _; simp [members]
  | cons x rest ih =>
    intro src len
    cases src with
    | nil => simp at len
    | cons y src =>
      have := ih (src := src) (by simpa using len)
      by_cases is : x = g <;> simp_all [members]

theorem members_at {α : Type} {ids : List Nat} {g : Nat} : ∀ {src : List α} {i : Nat}, ids.length = src.length → ids[i]? = some g →
    (members ids src g)[(ids.take i).count g]? = src[i]? := by
  induction ids with
  | nil => intro src i _ h; simp at h
  | cons x rest ih =>
    intro src i len h
    cases src with
    | nil => simp at len
    | cons y src =>
      cases i with
      | zero =>
        have : x = g := by simpa using h
        subst this
        simp [members]
      | succ i =>
        have := ih (src := src) (i := i) (by simpa using len) (by simpa using h)
        by_cases is : x = g
        · subst is
          simp only [members, List.zip_cons_cons, List.filter_cons, beq_self_eq_true, ite_true, List.map_cons, List.take_succ_cons, List.count_cons_self,
            List.getElem?_cons_succ] at this ⊢
          exact this
        · simp only [members, List.zip_cons_cons, List.filter_cons, beq_iff_eq, is, ite_false, List.take_succ_cons, List.getElem?_cons_succ] at this ⊢
          rw [List.count_cons_of_ne is]
          exact this

theorem members_filter {α : Type} {g : Nat} {P : α → Prop} [DecidablePred P] : ∀ {ids : List Nat} {src : List α}, ids.length = src.length →
    (∀ (i h : Nat) x, ids[i]? = some h → src[i]? = some x → (h = g ↔ P x)) → members ids src g = src.filter P := by
  intro ids
  induction ids with
  | nil => intro src len _; cases src <;> simp_all [members]
  | cons y rest ih =>
    intro src len all
    cases src with
    | nil => simp at len
    | cons x src =>
      have := ih (src := src) (by simpa using len) fun i h x a b => all (i+1) h x (by simpa using a) (by simpa using b)
      have here := all 0 y x (by simp) (by simp)
      unfold members at this ⊢
      by_cases is : y = g
      · simp [is, here.mp is, this]
      · have no : ¬P x := fun p => is (here.mpr p)
        simp [is, no, this]

/-- **Between the bounds of a group is all of it, in the order of `src`.** -/
theorem whole {α : Type} {order ids : List Nat} {src out : List α} (once : order.Nodup) (len : ids.length = src.length)
    (put : ∀ i g : Nat, ids[i]? = some g → out[place order ids i g]? = src[i]?) {k g : Nat} (h : order[k]? = some g) :
    (out.drop (edge order ids k)).take (ids.count g) = members ids src g := by
  apply List.ext_getElem?
  intro m
  rw [List.getElem?_take, List.getElem?_drop]
  split
  · next lt =>
    obtain ⟨i, at_, eq⟩ := nth lt
    rw [← eq, members_at len at_, ← put i g at_, place, edge_start ids once h]
  · next ge => rw [List.getElem?_eq_none (by rw [members_length len]; omega)]

/-- The last edge is the number of elements. -/
theorem total {order ids : List Nat} (once : order.Nodup) (all : ∀ g ∈ ids, g ∈ order) : edge order ids order.length = ids.length := by
  unfold edge
  rw [List.take_length]
  induction order generalizing ids with
  | nil =>
    cases ids with
    | nil => rfl
    | cons x _ => simpa using all x (by simp)
  | cons x rest ih =>
    obtain ⟨out, once⟩ := List.nodup_cons.mp once
    have less := ih (ids := ids.filter (· ≠ x)) once (by
      intro g h
      obtain ⟨h, ne⟩ := List.mem_filter.mp h
      exact (List.mem_cons.mp (all g h)).resolve_left (by simpa using ne))
    have same : rest.map (ids.filter (· ≠ x)).count = rest.map ids.count := by
      refine List.map_congr_left fun g h => ?_
      rw [List.count_filter]
      have : g ≠ x := fun e => out (e ▸ h)
      simpa using this
    rw [same] at less
    rw [List.map_cons, List.sum_cons, less, List.count_eq_length_filter, ← List.length_append]
    have := (List.filter_append_perm (· == x) ids).length_eq
    simpa [bne, Bool.beq_eq_decide_eq] using this

#print axioms perm
#print axioms inside
#print axioms whole
#print axioms total
end WasmScatter
