import ResolveNames
import LoopRounds
import Straight

/-! Bald sorts the global names of a file by shard. Each shard gets a range of places, and has its names there in the order
of the file. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_names
variable {R : Type}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem got {n : Std.Usize} {a : Std.Array Std.U32 n} {i : Std.Usize} {x} (h : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h
  · cases show False by simp at h
  · rename_i y there
    rw [← equal h]; exact there

private theorem set_ {n : Std.Usize} {a b : Std.Array Std.U32 n} {i : Std.Usize} {x} (h : Array.update a i x = ok b) :
    i.val < a.val.length ∧ b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · cases show False by simp at h
  · rename_i y there
    have there : a.val[i.val]? = some y := there
    rw [← equal h]; exact ⟨(List.getElem?_eq_some_iff.mp there).1,by simp⟩

private theorem plus {a b c : Std.U32} (h : a + b = ok c) (few : a.val + b.val < 2^32) : c.val = a.val + b.val := by
  obtain ⟨z,run,is⟩ := Straight.plus32 a b (by scalar_tac)
  rw [equal (h.symm.trans run)]; exact is.2

private theorem wrapped {a b c : Std.U32} (h : (lift (Std.U32.wrapping_add a b) : Result Std.U32) = ok c) (few : a.val + b.val < 2^32) : c.val = a.val + b.val := by
  obtain ⟨z,_,wrap,is⟩ := Straight.plus32 a b (by scalar_tac)
  rw [← equal h,wrap]; exact is

-- The code differs between the modes with and without overflow checks.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
macro "total" h:term:max few:term:max : term => `(by first | exact plus $h $few | exact wrapped $h $few)

/-- How many of the first `k` names are in shard `s`. `l` has the shard of each name. -/
def before (l : List Nat) (s k : Nat) : Nat := ((l.take k).filter (· == s)).length
/-- How many names are in the shards before `s`. -/
def base (l : List Nat) (s : Nat) : Nat := (l.filter (· < s)).length

private theorem before_next {l : List Nat} {s k t : Nat} (here : l[k]? = some t) : before l s (k+1) = before l s k + if t = s then 1 else 0 := by
  obtain ⟨lt,val⟩ := List.getElem?_eq_some_iff.mp here
  rw [before,List.take_succ_eq_append_getElem lt,val,List.filter_append,List.length_append,← before]
  by_cases e : t = s <;> simp [e]

private theorem before_le (l : List Nat) (s k : Nat) : before l s k ≤ before l s l.length := by
  unfold before
  rw [List.take_length]
  exact ((List.take_sublist k l).filter _).length_le

private theorem before_all (l : List Nat) (s : Nat) : before l s l.length ≤ l.length := by
  rw [before,List.take_length]; exact List.length_filter_le ..

theorem base_next (l : List Nat) (s : Nat) : base l (s+1) = base l s + before l s l.length := by
  rw [before,List.take_length]
  unfold base
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons,decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

private theorem base_le (l : List Nat) (s : Nat) : base l s ≤ l.length := List.length_filter_le ..

/-- The names of a file: `l` has their shards, and `at_` the places given so far. -/
structure Scattered (inst : scatter.Rows R) (l : List Nat) (at_ : R → Nat → Option Nat) : Prop where
  shard : ∀ {r i s}, inst.shard r i = ok s → l[i.val]? = some s.val
  counted : ∀ {r i s r'}, inst.counted r i = ok (s,r') → l[i.val]? = some s.val ∧ at_ r' = at_ r
  place : ∀ {r i p r'}, inst.place r i p = ok r' → at_ r' = Function.update (at_ r) i.val (some p.val)

variable {inst : scatter.Rows R} {l : List Nat} {at_ : R → Nat → Option Nat}

private theorem counting (rows : Scattered inst l at_) (few : l.length < 2^32) (n : Nat) : ∀ {a b : Std.Usize} {r r' : R} {c c' : Std.Array Std.U32 16#usize},
    b.val - a.val = n → a.val ≤ b.val → (∀ s < 16, ∃ x, c.val[s]? = some x ∧ x.val = before l s a.val) →
    scatter.count_shards_loop inst ⟨a,b⟩ r c = ok (c',r') → at_ r' = at_ r ∧ ∀ s < 16, ∃ x, c'.val[s]? = some x ∧ x.val = before l s b.val := by
  induction n with
  | zero =>
    intro a b r r' c c' left le inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [scatter.count_shards_loop,LoopRounds.last (y := (c,r)) (by simp [scatter.count_shards_loop.body,done_])] at ran
    cases equal ran
    rw [show b.val = a.val by omega]; exact ⟨rfl,inv⟩
  | succ n ih =>
    intro a b r r' c c' left le inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [scatter.count_shards_loop,loop.eq_1] at ran
    simp only [scatter.count_shards_loop.body,step,bind_ok] at ran
    obtain ⟨x,body,ran⟩ := unbind ran
    obtain ⟨⟨s,r1⟩,one,body⟩ := unbind body
    obtain ⟨y,read,body⟩ := unbind body
    obtain ⟨z,more,body⟩ := unbind body
    obtain ⟨c1,wrote,body⟩ := unbind body
    rw [← equal body] at ran
    obtain ⟨here,keeps⟩ := rows.counted one
    obtain ⟨inside,eq⟩ := set_ wrote
    obtain ⟨kept,all⟩ := ih (by omega) (by omega) (fun t lt => by
      obtain ⟨x,old,is⟩ := inv t lt
      rw [eq,val,before_next here]
      by_cases e : s.val = t
      · subst e
        rw [got read] at old; cases old
        have one := before_next (s := s.val) here
        simp only [ite_true] at one
        have := before_le l s.val (a.val+1)
        have := before_all l s.val
        exact ⟨z,List.getElem?_set_self inside,by rw [show z.val = y.val + (1#u32 : Std.U32).val from total more (by rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega),is]; simp⟩
      · exact ⟨x,by simp [e,old],by simp [e,is]⟩) ran
    exact ⟨kept.trans keeps,all⟩

private theorem placing (rows : Scattered inst l at_) (few : l.length < 2^32) (small : ∀ s ∈ l, s < 16) (n : Nat) :
    ∀ {a b : Std.Usize} {r r' : R} {c : Std.Array Std.U32 17#usize}, b.val - a.val = n → a.val ≤ b.val →
    (∀ s < 16, ∃ x, c.val[s]? = some x ∧ x.val = base l s + before l s a.val) → (∀ i < a.val, ∀ s, l[i]? = some s → at_ r i = some (base l s + before l s i)) →
    scatter.scatter_loop inst ⟨a,b⟩ r c = ok r' → ∀ i < b.val, ∀ s, l[i]? = some s → at_ r' i = some (base l s + before l s i) := by
  induction n with
  | zero =>
    intro a b r r' c left le _ inv ran
    have done_ := LoopRounds.noNumber a b (by omega)
    rw [scatter.scatter_loop,LoopRounds.last (y := r) (by simp [scatter.scatter_loop.body,done_])] at ran
    cases equal ran
    rw [show b.val = a.val by omega]; exact inv
  | succ n ih =>
    intro a b r r' c left le cursor inv ran
    obtain ⟨j,val,step⟩ := LoopRounds.number a b (by omega)
    rw [scatter.scatter_loop,loop.eq_1] at ran
    simp only [scatter.scatter_loop.body,step,bind_ok] at ran
    obtain ⟨x,body,ran⟩ := unbind ran
    obtain ⟨s,one,body⟩ := unbind body
    obtain ⟨y,read,body⟩ := unbind body
    obtain ⟨z,more,body⟩ := unbind body
    obtain ⟨c1,wrote,body⟩ := unbind body
    obtain ⟨w,wide,body⟩ := unbind body
    obtain ⟨r1,put,body⟩ := unbind body
    rw [← equal body] at ran
    have wide := equal wide
    have here := rows.shard one
    have lt := small _ (List.mem_of_getElem? here)
    obtain ⟨inside,eq⟩ := set_ wrote
    obtain ⟨y',old,is⟩ := cursor s.val lt
    rw [got read] at old; cases old
    have whole := base_next l s.val
    have := base_le l (s.val+1)
    have one_ := before_next (s := s.val) here
    simp only [ite_true] at one_
    have := before_le l s.val (a.val+1)
    refine ih (by omega) (by omega) (fun t small_ => ?_) (fun i below t at_i => ?_) ran
    · obtain ⟨x,old,isx⟩ := cursor t small_
      rw [eq,val,before_next here]
      by_cases e : s.val = t
      · subst e
        exact ⟨z,List.getElem?_set_self inside,by rw [show z.val = y.val + (1#u32 : Std.U32).val from total more (by rw [show (1#u32 : Std.U32).val = 1 from rfl]; omega),is]; simp; omega⟩
      · exact ⟨x,by simp [e,old],by simp [e,isx]⟩
    · rw [rows.place put]
      by_cases e : i = a.val
      · subst e
        rw [here] at at_i; cases at_i
        rw [Function.update_self,← is,← wide]
        congr 1
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le y.hBounds (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]))
      · rw [Function.update_of_ne e]; exact inv i (by omega) t at_i

/-- The counts are how many names each shard has. -/
theorem counted (rows : Scattered inst l at_) (few : l.length < 2^32) {n : Std.Usize} (all : n.val = l.length) {r : R} {out}
    (ran : scatter.count_shards inst r n = ok out) : at_ out.2 = at_ r ∧ ∀ s < 16, ∃ x, out.1.val[s]? = some x ∧ x.val = before l s l.length := by
  unfold scatter.count_shards at ran
  have zero {m : Std.Usize} {s : Nat} (lt : s < m.val) : (Array.repeat m 0#u32).val[s]? = some 0#u32 := by
    simp [Array.repeat,lt]
  have := counting rows few _ rfl (by simp) (fun s lt => ⟨0#u32,zero (by simpa using lt),by simp [before]⟩) ran
  rwa [all] at this

/-- Shard `s` gets the places from `base l s` on, and its names have them in the order of the file. `offsets` are the sums of the
counts, as the theorem of this name in LinkScatterOffsets.lean says. -/
theorem scattered (rows : Scattered inst l at_) (small : ∀ s ∈ l, s < 16) (few : l.length < 2^32) {n : Std.Usize} (all : n.val = l.length)
    {offsets : Std.Array Std.U32 17#usize} (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = base l s)
    {r r' : R} (ran : scatter.scatter inst r n offsets = ok r') : ∀ i s, l[i]? = some s → at_ r' i = some (base l s + before l s i) := by
  unfold scatter.scatter at ran
  intro i s here
  refine placing rows few small _ rfl (by simp) (fun s lt => ?_) (fun i lt => by simp at lt) ran i (by rw [all]; exact (List.getElem?_eq_some_iff.mp here).1) s here
  obtain ⟨x,old,is⟩ := starts s (by omega)
  exact ⟨x,old,by simp [is,before]⟩

/-- The names at the places of a shard, if `row p` is the name that got place `p`. -/
theorem listed {l : List Nat} {row : Nat → Nat} (s : Nat)
    (placed : ∀ i, l[i]? = some s → row (base l s + before l s i) = i) :
    ((List.range' (base l s) (base l (s+1) - base l s)).map row) = (List.range l.length).filter fun i => l[i]? == some s := by
  rw [base_next,Nat.add_sub_cancel_left]
  have go (k : Nat) (le : k ≤ l.length) : ((List.range' (base l s) (before l s k)).map row) = (List.range k).filter fun i => l[i]? == some s := by
    induction k with
    | zero => simp [before]
    | succ k ih =>
      have here := List.getElem?_eq_getElem (show k < l.length by omega)
      rw [before_next here,List.range_succ,List.filter_append,← ih (by omega)]
      by_cases e : l[k] = s
      · rw [ite_eq_left e,← List.range'_append_1,List.map_append]
        have : row (base l s + before l s k) = k := placed k (by rw [here,e])
        simp [here,e,this]
      · simp [here,e]
  exact go _ (Nat.le_refl _)

#print axioms counted
#print axioms scattered
#print axioms listed
end bald_resolve_names
