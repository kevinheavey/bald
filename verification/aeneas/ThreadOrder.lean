import SortLevels
import RankFits
import ThreadStage

/-! The thread-local sections of an ordinary link lie together, with those that have bytes in the file first: their ranks are 29 and 30, and no other writable
section has one of these. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace ThreadOrder
open LoadStage RankFits RelroOrder
open Relr.Dynamic.Merge (str)
open NameTests (bytes)

theorem others (n : Relr.Dynamic.Merge.Name) : 31 ≤ (kind n).zero ∧ 31 ≤ (kind n).rw := by
  by_cases h : n ∈ words
  · have all : ∀ w ∈ words, 31 ≤ (kind w).zero ∧ 31 ≤ (kind w).rw := by decide +kernel
    exact all n h
  · show 31 ≤ Relr.Dynamic.Merge.Rust.zero n ∧ 31 ≤ Relr.Dynamic.Merge.Rust.rw n
    unfold Relr.Dynamic.Merge.Rust.zero Relr.Dynamic.Merge.Rust.rw
    rw [rows n _ _ (by decide) h,rows n _ _ (by decide) h]
    decide

/-- The place of loaded, writable data in the order. -/
theorem places {now : Bool} {s : Step.Section} (o : Ordinary now s) (w : s.flags.val.testBit 0 = true) (l : s.flags.val.testBit 1 = true) :
    (s.flags.val.testBit 10 = true → place (OrderStage.sorted s) = if s.sh_type.val = 8 then 120 else 116) ∧
      (s.flags.val.testBit 10 = false → 124 ≤ place (OrderStage.sorted s)) := by
  have rk : s.rank.val = rank (kind (bytes s.name)) (s.flags.val.testBit 1) (s.flags.val.testBit 2) (s.flags.val.testBit 10)
      (s.flags.val.testBit 28) (s.sh_type.val == 8) now := by rw [o.ranked,ranking,rank_is _ _ _ _ w]
  have other := others (bytes s.name)
  constructor
  · intro t
    have no : ¬orphan (OrderStage.sorted s) := fun h => by
      have this : s.flags &&& 1024#u64 = 0#u64 := (SortLevels.orphan_tail h).2
      have e : (s.flags &&& 1024#u64 != 0#u64) = true := by rw [SectionStep.flag s.flags 1024#u64 10 rfl]; exact t
      rw [this] at e; simp at e
    have slots : (kind (bytes s.name)).slots = false := by
      show RankLink.slots.contains _ = false
      rw [← Bool.not_eq_true,List.contains_iff_mem]; exact o.data t
    unfold place
    rw [ite_eq_right no]
    show s.rank.val * 4 = _
    rw [rk]
    unfold rank
    simp only [l,t,slots,Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_false,ite_true]
    by_cases z : s.sh_type.val = 8 <;> simp [z]
  · intro t
    unfold place
    split
    · omega
    show 124 ≤ s.rank.val * 4
    have : 31 ≤ s.rank.val := by
      rw [rk]
      unfold rank
      simp only [l,t,Bool.not_true,Bool.false_eq_true,ite_false,Bool.not_false,Bool.and_true]
      repeat' split
      all_goals omega
    omega

/-- **The block lies in one run.** -/
theorem block {now : Bool} {ss : List Step.Section} (ordinary : ∀ s ∈ ss, Ordinary now s)
    (sorted : ss.Pairwise fun s t => s.flags.val.testBit 0 → t.flags.val.testBit 0 → place (OrderStage.sorted s) ≤ place (OrderStage.sorted t))
    (writes : ∀ s ∈ ss, ThreadStage.local_ s → s.flags.val.testBit 0) (front : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → loaded t → loaded s)
    (wide : ∀ (i j : Nat) s t, i < j → ss[i]? = some s → ss[j]? = some t → s.flags.val.testBit 0 → loaded t → t.flags.val.testBit 0)
    (code : ∀ s ∈ ss, loaded s → s.flags.val.testBit 0 → s.flags.val.testBit 2 = false) : ThreadStage.Block ss := by
  have pair {i j : Nat} {s t : Step.Section} (le : i ≤ j) (f : ss[i]? = some s) (g : ss[j]? = some t) (w : s.flags.val.testBit 0) (w' : t.flags.val.testBit 0) :
      place (OrderStage.sorted s) ≤ place (OrderStage.sorted t) := by
    rcases Nat.lt_or_eq_of_le le with lt|rfl
    · obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp f
      obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp g
      exact List.pairwise_iff_getElem.mp sorted i j a b lt w w'
    · cases f.symm.trans g; exact Nat.le_refl _
  have at_ {i : Nat} {s : Step.Section} (f : ss[i]? = some s) (l : loaded s) (w : s.flags.val.testBit 0) :=
    places (ordinary s (List.mem_of_getElem? f)) w ((allocated_bit s).mp l)
  constructor
  · intro i j s t le f g ls lt k a b
    obtain ⟨x,h⟩ : ∃ x, ss[k]? = some x := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp g).1; omega)⟩
    have ws := writes s (List.mem_of_getElem? f) ls
    have wt := writes t (List.mem_of_getElem? g) lt
    have lx : loaded x := by
      rcases Nat.lt_or_eq_of_le b with c|rfl
      · exact front k j x t c h g lt.1
      · cases h.symm.trans g; exact lt.1
    have wx : x.flags.val.testBit 0 := by
      rcases Nat.lt_or_eq_of_le a with c|rfl
      · exact wide i k s x c f h ws lx
      · cases h.symm.trans f; exact ws
    have thread : x.flags.val.testBit 10 := by
      by_contra no
      have p := (at_ h lx wx).2 (by simpa using no)
      have q := (at_ g lt.1 wt).1 lt.2
      have := pair b h g wx wt
      rw [q] at this; split at this <;> omega
    refine ⟨x,h,⟨lx,thread⟩,?_⟩
    have cx := code x (List.mem_of_getElem? h) lx wx
    have cs := code s (List.mem_of_getElem? f) ls.1 ws
    unfold BaldStage.access
    rw [(bits x.flags.val).1,(bits x.flags.val).2.2.1,(bits s.flags.val).1,(bits s.flags.val).2.2.1,wx,ws,cx,cs]
  · intro i j s t lt f g ls lt' z
    have p := (at_ f ls.1 (writes s (List.mem_of_getElem? f) ls)).1 ls.2
    have q := (at_ g lt'.1 (writes t (List.mem_of_getElem? g) lt')).1 lt'.2
    have := pair (Nat.le_of_lt lt) f g (writes s (List.mem_of_getElem? f) ls) (writes t (List.mem_of_getElem? g) lt')
    by_contra no
    rw [p,q,ite_eq_left z,ite_eq_right no] at this
    omega

#print axioms block
end ThreadOrder
