import FrameRelocs

/-! The writer of `.eh_frame` applies to each record the relocations inside it, in whatever order the records come. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs FrameRelocs
namespace FrameCursor
variable {O : Type} {inst : relocs.Offsets O} {rows : O} {offsets : List Std.U64}

/-- The rows before `n` are those below `bound`. -/
def Splits (offsets : List Std.U64) (n bound : Nat) : Prop :=
  n ≤ offsets.length ∧ ∀ (k : Nat) x, offsets[k]? = some x → (k < n ↔ x.val < bound)

private theorem half (d : Std.Usize) : ∃ e, d / 2#usize = ok e ∧ e.val = d.val / 2 := by
  obtain ⟨e,run,is⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
  exact ⟨e,run,by simpa using is⟩

theorem search (lists : Lists inst rows offsets) (sorted : offsets.Pairwise (·.val ≤ ·.val)) (start : Std.U64) :
    ∀ (n : Nat) (low high : Std.Usize), high.val-low.val ≤ n → low.val ≤ high.val → high.val ≤ offsets.length →
      (∀ (k : Nat) x, k < low.val → offsets[k]? = some x → x.val < start.val) →
      (∀ (k : Nat) x, high.val ≤ k → offsets[k]? = some x → start.val ≤ x.val) →
      ∃ r, relocs.at_or_after_loop inst rows start low high = ok r ∧ Splits offsets r.val start.val := by
  intro n
  induction n with
  | zero =>
    intro low high gap order fits below above
    have past : ¬low < high := by scalar_tac
    refine ⟨low,LoopRounds.last (by simp only [relocs.at_or_after_loop.body,past,ite_false]),by omega,fun k x a => ⟨fun b => below k x b a,fun b => ?_⟩⟩
    by_contra c; have := above k x (by omega) a; omega
  | succ n ih =>
    intro low high gap order fits below above
    by_cases more : low < high
    · have more' : low.val < high.val := by scalar_tac
      obtain ⟨d,sub,wrap,d_is⟩ := Straight.minusSize high low order
      obtain ⟨h,div,h_is⟩ := half d
      obtain ⟨middle,plus,wrap',m_is⟩ := Straight.plusSize low h (by scalar_tac)
      have at_ : middle.val < offsets.length := by omega
      obtain ⟨up,plus1,wrap1,one⟩ := Straight.plusSize middle 1#usize (by scalar_tac)
      have one : up.val = middle.val+1 := by simpa using one
      have get := List.getElem?_eq_getElem at_
      have reads := lists.offset middle _ get
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have all := And.intro (And.intro (And.intro sub wrap) (And.intro plus wrap')) (And.intro (And.intro plus1 wrap1) @pure_)
      have before {k : Nat} {x} (a : offsets[k]? = some x) (b : k ≤ middle.val) : x.val ≤ (offsets[middle.val]).val := by
        obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp a
        rcases Nat.eq_or_lt_of_le b with same | lt
        · exact Nat.le_of_eq (by simp only [same])
        · exact List.pairwise_iff_getElem.mp sorted k middle.val hk at_ lt
      have after {k : Nat} {x} (a : offsets[k]? = some x) (b : middle.val ≤ k) : (offsets[middle.val]).val ≤ x.val := by
        obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp a
        rcases Nat.eq_or_lt_of_le b with same | lt
        · exact Nat.le_of_eq (by simp only [same])
        · exact List.pairwise_iff_getElem.mp sorted middle.val k at_ hk lt
      by_cases small : offsets[middle.val] < start
      · have small' : (offsets[middle.val]).val < start.val := by scalar_tac
        obtain ⟨r,run,is⟩ := ih up high (by omega) (by omega) fits
          (fun k x a b => Nat.lt_of_le_of_lt (before b (by omega)) small') above
        refine ⟨r,?_,is⟩
        unfold relocs.at_or_after_loop at run ⊢
        refine (LoopRounds.more (y := (up,high)) ?_).trans run
        simp only [relocs.at_or_after_loop.body,more,ite_true,all,bind_ok,div,reads,small]
      · have small' : start.val ≤ (offsets[middle.val]).val := by scalar_tac
        obtain ⟨r,run,is⟩ := ih low middle (by omega) (by omega) (by omega) below
          (fun k x a b => Nat.le_trans small' (after b a))
        refine ⟨r,?_,is⟩
        unfold relocs.at_or_after_loop at run ⊢
        refine (LoopRounds.more (y := (low,middle)) ?_).trans run
        simp only [relocs.at_or_after_loop.body,more,ite_true,all,bind_ok,div,reads,small,ite_false]
    · exact ih low high (by scalar_tac) order fits below above

theorem search_exact (lists : Lists inst rows offsets) (sorted : offsets.Pairwise (·.val ≤ ·.val)) (start : Std.U64) (from_ : Std.Usize)
    (known : from_.val ≤ offsets.length) (below : ∀ (k : Nat) x, k < from_.val → offsets[k]? = some x → x.val < start.val) :
    ∃ r, relocs.at_or_after inst rows from_ start = ok r ∧ Splits offsets r.val start.val := by
  obtain ⟨n,count,is⟩ := lists.count
  obtain ⟨r,run,splits⟩ := search lists sorted start _ from_ n (Nat.le_refl _) (by omega) (by omega) below fun k x a b => by
    have := (List.getElem?_eq_some_iff.mp b).1; omega
  exact ⟨r,by simp only [relocs.at_or_after,count,bind_ok,run],splits⟩

theorem take_loop (lists : Lists inst rows offsets) (sorted : offsets.Pairwise (·.val ≤ ·.val)) (stop : Std.U64) (count : Std.Usize)
    (is : count.val = offsets.length) : ∀ (n : Nat) (next : Std.Usize), count.val-next.val = n → next.val ≤ count.val →
      (∀ (k : Nat) x, k < next.val → offsets[k]? = some x → x.val < stop.val) →
      ∃ r, relocs.Cursor.take_loop inst rows stop count next = ok r ∧ next.val ≤ r.val ∧ Splits offsets r.val stop.val
  | 0, next, left, le, below => by
    have past : ¬next < count := by scalar_tac
    refine ⟨next,LoopRounds.last (by simp only [relocs.Cursor.take_loop.body,past,ite_false]),Nat.le_refl _,by omega,
      fun k x a => ⟨fun b => below k x b a,fun _ => ?_⟩⟩
    have := (List.getElem?_eq_some_iff.mp a).1; omega
  | n+1, next, left, le, below => by
    have more : next < count := by scalar_tac
    have at_ : next.val < offsets.length := by omega
    have get := List.getElem?_eq_getElem at_
    have reads := lists.offset next _ get
    by_cases small : offsets[next.val] < stop
    · obtain ⟨up,plus,wrap,one⟩ := Straight.plusSize next 1#usize (by scalar_tac)
      have one : up.val = next.val+1 := by simpa using one
      have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro plus wrap) @pure_
      obtain ⟨r,run,low,splits⟩ := take_loop lists sorted stop count is n up (by omega) (by omega) fun k x a b => by
        rcases Nat.lt_or_ge k next.val with lt | ge
        · exact below k x lt b
        · obtain rfl : k = next.val := by omega
          rw [get] at b; cases b; scalar_tac
      refine ⟨r,?_,by omega,splits⟩
      unfold relocs.Cursor.take_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      simp only [relocs.Cursor.take_loop.body,more,ite_true,reads,bind_ok,small,both]
    · refine ⟨next,LoopRounds.last ?_,Nat.le_refl _,by omega,fun k x a => ⟨fun b => below k x b a,fun b => ?_⟩⟩
      · simp only [relocs.Cursor.take_loop.body,more,ite_true,reads,bind_ok,small,ite_false]
      · by_contra c
        obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp a
        have : (offsets[next.val]).val ≤ (offsets[k]).val := by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt c) with same | lt
          · exact Nat.le_of_eq (by simp only [same])
          · exact List.pairwise_iff_getElem.mp sorted next.val k at_ hk lt
        scalar_tac

/-- What a cursor knows about its table. A new one knows nothing. -/
def Good (offsets : List Std.U64) (c : relocs.Cursor) : Prop := ∀ e, c.end = some e → Splits offsets c.next.val e.val

/-- **`take` returns the rows inside the record and no other**, whichever records came before. -/
theorem take_exact (lists : Lists inst rows offsets) (sorted : offsets.Pairwise (·.val ≤ ·.val)) (c : relocs.Cursor)
    (good : Good offsets c) (start stop : Std.U64) (order : start.val ≤ stop.val) :
    ∃ first next c', relocs.Cursor.take inst c rows start stop = ok ((first,next),c') ∧ Good offsets c' ∧
      first.val ≤ next.val ∧ next.val ≤ offsets.length ∧
      ∀ (k : Nat) x, offsets[k]? = some x → (first.val ≤ k ∧ k < next.val ↔ start.val ≤ x.val ∧ x.val < stop.val) := by
  obtain ⟨n,count,is⟩ := lists.count
  obtain ⟨zero,run0,splits0⟩ := search_exact lists sorted start 0#usize (by simp) fun k x a => by simp at a
  have begin_ : ∃ first, (match c.end with
      | none => relocs.at_or_after inst rows 0#usize start
      | some previous => if previous = start then ok c.next else
          if previous < start then relocs.at_or_after inst rows c.next start
          else relocs.at_or_after inst rows 0#usize start) = ok first ∧ Splits offsets first.val start.val := by
    cases known : c.end with
    | none => exact ⟨zero,run0,splits0⟩
    | some previous =>
      have splits := good previous known
      by_cases same : previous = start
      · subst same; exact ⟨c.next,by simp only [ite_true],splits⟩
      · by_cases early : previous < start
        · obtain ⟨r,run,splits'⟩ := search_exact lists sorted start c.next splits.1 fun k x a b => by
            have := (splits.2 k x b).mp a; scalar_tac
          exact ⟨r,by simp only [same,early,ite_false,ite_true,run],splits'⟩
        · exact ⟨zero,by simp only [same,early,ite_false,run0],splits0⟩
  obtain ⟨first,run1,splits1⟩ := begin_
  obtain ⟨next,run2,low,splits2⟩ := take_loop lists sorted stop n is _ first rfl (by have := splits1.1; omega) fun k x a b =>
    Nat.lt_of_lt_of_le ((splits1.2 k x b).mp a) order
  refine ⟨first,next,⟨next,some stop⟩,?_,fun e h => by cases h; exact splits2,low,splits2.1,fun k x a => ?_⟩
  · unfold relocs.Cursor.take
    refine (Straight.pass run1 _).trans ?_
    simp only [bind_ok,count,run2]
  · have one := splits1.2 k x a
    have two := splits2.2 k x a
    omega

#print axioms take_exact
end FrameCursor
