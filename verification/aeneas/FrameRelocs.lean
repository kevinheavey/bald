import EhFrameRuns
import Straight
import LoopRounds

/-! The walk over an `.eh_frame` section gives each record the relocations inside it. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_runs
namespace FrameRelocs

/-- The implementation of the trait answers from this list of offsets. -/
structure Lists {O : Type} (inst : relocs.Offsets O) (rows : O) (offsets : List Std.U64) : Prop where
  count : ∃ n, inst.count rows = ok n ∧ n.val = offsets.length
  offset : ∀ (i : Std.Usize) x, offsets[i.val]? = some x → inst.offset rows i = ok x

variable {O : Type} {inst : relocs.Offsets O} {rows : O} {offsets : List Std.U64}

/-- One compare checks both bounds. -/
theorem both_bounds (x start size : Std.U64) (fits : start.val+size.val < 2^64) :
    core.num.U64.wrapping_sub x start < size ↔ start.val ≤ x.val ∧ x.val < start.val+size.val := by
  have is : (core.num.U64.wrapping_sub x start).val = (x.val+(2^64-start.val)) % 2^64 := by
    have size_ : UScalar.size .U64 = 2^64 := by rw [UScalar.size]; rfl
    rw [← size_]; exact core.num.U64.wrapping_sub_val_eq x start
  have small : x.val < 2^64 := x.hBounds
  rw [UScalar.lt_equiv,is]
  rcases Nat.lt_or_ge x.val start.val with lt | ge
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show x.val+(2^64-start.val) = (x.val-start.val)+2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]; omega

theorem inside_loop (lists : Lists inst rows offsets) (start size : Std.U64) (fits : start.val+size.val < 2^64) (count : Std.Usize)
    (is : count.val = offsets.length) : ∀ (n : Nat) (row : Std.Usize), count.val-row.val = n → row.val ≤ count.val →
    ∃ stop, relocs.inside_loop inst rows count start size row = ok stop ∧ row.val ≤ stop.val ∧ stop.val ≤ offsets.length ∧
      (∀ k x, row.val ≤ k → k < stop.val → offsets[k]? = some x → start.val ≤ x.val ∧ x.val < start.val+size.val) ∧
      ∀ x, offsets[stop.val]? = some x → ¬(start.val ≤ x.val ∧ x.val < start.val+size.val)
  | 0, row, left, le => by
    have past : ¬row < count := by scalar_tac
    refine ⟨row,LoopRounds.last (by simp only [relocs.inside_loop.body,past,ite_false]),Nat.le_refl _,by omega,fun k x a b => by omega,fun x h => ?_⟩
    rw [List.getElem?_eq_none (by omega)] at h; cases h
  | n+1, row, left, le => by
    have more : row < count := by scalar_tac
    have get := List.getElem?_eq_getElem (show row.val < offsets.length by omega)
    generalize offsets[row.val]'(by omega) = x at get
    have reads := lists.offset row x get
    have bounds := both_bounds x start size fits
    by_cases member : core.num.U64.wrapping_sub x start < size
    · obtain ⟨next,plus,wrap,one⟩ := Straight.plusSize row 1#usize (by scalar_tac)
      have one : next.val = row.val+1 := by simpa using one
      have both := And.intro plus wrap
      obtain ⟨stop,run,low,high,all,ends⟩ := inside_loop lists start size fits count is n next (by omega) (by omega)
      refine ⟨stop,?_,by omega,high,fun k y a b c => ?_,ends⟩
      · unfold relocs.inside_loop at run ⊢
        refine (LoopRounds.more ?_).trans run
        simp only [relocs.inside_loop.body,more,ite_true,reads,bind_ok,lift,member,both]
      · rcases Nat.eq_or_lt_of_le a with same | lt
        · rw [← same,get] at c; cases c; exact bounds.mp member
        · exact all k y (by omega) b c
    · refine ⟨row,LoopRounds.last ?_,Nat.le_refl _,by omega,fun k x a b => by omega,fun y h => ?_⟩
      · simp only [relocs.inside_loop.body,more,ite_true,reads,bind_ok,lift,member,ite_false]
      · rw [get] at h; cases h; exact fun c => member (bounds.mpr c)

/-- The rows that `inside` takes lie in the record, and the next row does not. -/
theorem inside_exact (lists : Lists inst rows offsets) (first start stop : Std.Usize) (known : first.val ≤ offsets.length)
    (order : start.val ≤ stop.val) : ∃ next, relocs.inside inst rows first start stop = ok next ∧ first.val ≤ next.val ∧
      next.val ≤ offsets.length ∧
      (∀ k x, first.val ≤ k → k < next.val → offsets[k]? = some x → start.val ≤ x.val ∧ x.val < stop.val) ∧
      ∀ x, offsets[next.val]? = some x → ¬(start.val ≤ x.val ∧ x.val < stop.val) := by
  obtain ⟨n,count,is⟩ := lists.count
  obtain ⟨size,sub,wrap,left⟩ := Straight.minusSize stop start order
  have wide (y : Std.Usize) : (UScalar.cast .U64 y : Std.U64).val = y.val := by simp
  have small : stop.val < 2^64 := by rw [← wide stop]; exact (UScalar.cast .U64 stop : Std.U64).hBounds
  have total : (UScalar.cast .U64 start : Std.U64).val+(UScalar.cast .U64 size : Std.U64).val = stop.val := by
    rw [wide,wide]; omega
  obtain ⟨next,run,a,b,c,d⟩ := inside_loop lists (UScalar.cast .U64 start) (UScalar.cast .U64 size) (by omega) n is _ first rfl (by omega)
  rw [total,wide] at c d
  have both := And.intro sub wrap
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have all := And.intro both @pure_
  exact ⟨next,by simp only [relocs.inside,count,bind_ok,all,run],a,b,c,d⟩

/-- These offsets are in order, from `low` on. -/
def Ordered : Nat → List Std.U64 → Prop
  | _, [] => True
  | low, x :: xs => low ≤ x.val ∧ Ordered x.val xs

instance decide_ordered : ∀ low xs, Decidable (Ordered low xs)
  | _, [] => inferInstanceAs (Decidable True)
  | low, x :: xs => by have := decide_ordered x.val xs; unfold Ordered; infer_instance

theorem Ordered.above : ∀ {low : Nat} {xs : List Std.U64}, Ordered low xs → ∀ x ∈ xs, low ≤ x.val
  | _, [], _, _, h => by simp at h
  | _, y :: ys, h, x, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact Nat.le_trans h.1 (h.2.above x m)

theorem Ordered.of_sorted : ∀ {low : Nat} {xs : List Std.U64}, xs.Pairwise (·.val ≤ ·.val) → (∀ x ∈ xs, low ≤ x.val) → Ordered low xs
  | _, [], _, _ => trivial
  | _, x :: xs, s, h => ⟨h x (by simp),.of_sorted (List.pairwise_cons.mp s).2 (List.pairwise_cons.mp s).1⟩

theorem ordered_loop (lists : Lists inst rows offsets) (count : Std.Usize) (is : count.val = offsets.length) :
    ∀ (rest : List Std.U64) (low : Std.U64) (row : Std.Usize), offsets.drop row.val = rest →
      relocs.ordered_after_loop inst rows count low row = ok (decide (Ordered low.val rest))
  | [], low, row, here => by
    have past : ¬row < count := by have := List.drop_eq_nil_iff.mp here; scalar_tac
    have yes : decide (Ordered low.val []) = true := decide_eq_true trivial
    refine LoopRounds.last ?_
    simp only [relocs.ordered_after_loop.body,past,ite_false,yes]
  | x :: xs, low, row, here => by
    have some_ : row.val < offsets.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at here; simp at here
    rw [List.drop_eq_getElem_cons some_,List.cons.injEq] at here
    have more : row < count := by scalar_tac
    have reads := lists.offset row x (by rw [List.getElem?_eq_getElem some_,here.1])
    by_cases early : x < low
    · refine LoopRounds.last ?_
      have no : ¬low.val ≤ x.val := by scalar_tac
      simp only [relocs.ordered_after_loop.body,more,ite_true,reads,bind_ok,early,Ordered,no,false_and,decide_false]
    · have yes : low.val ≤ x.val := by scalar_tac
      obtain ⟨next,plus,wrap,one⟩ := Straight.plusSize row 1#usize (by scalar_tac)
      have pure_ (y : Std.Usize) : lift y = ok y := rfl
      have both := And.intro (And.intro plus wrap) pure_
      have run := ordered_loop lists count is xs x next (by rw [one]; exact here.2)
      unfold relocs.ordered_after_loop at run ⊢
      refine (LoopRounds.more (y := (x,next)) ?_).trans ?_
      · simp only [relocs.ordered_after_loop.body,more,ite_true,reads,bind_ok,early,ite_false,both,bind_ok]
      · rw [run]; simp only [Ordered,yes,true_and]

theorem ordered_exact (lists : Lists inst rows offsets) (first stop : Std.Usize) :
    relocs.ordered_after inst rows first stop = ok (decide (Ordered stop.val (offsets.drop first.val))) := by
  obtain ⟨n,count,is⟩ := lists.count
  have := ordered_loop lists n is _ (UScalar.cast .U64 stop) first rfl
  rw [show (UScalar.cast .U64 stop : Std.U64).val = stop.val by simp] at this
  simp only [relocs.ordered_after,count,bind_ok,lift,this]

/-- What the walk gives one record: where it starts and ends, and its first row and the row after its last one. -/
structure Share where
  start : Nat
  stop : Nat
  first : Nat
  next : Nat

/-- `parse_records` walks over adjacent records. Each takes rows from where the one before it stopped. -/
inductive Walk (inst : relocs.Offsets O) (rows : O) : Std.Usize → Std.Usize → List Share → Std.Usize → Std.Usize → Prop
  | stop (at_ row) : Walk inst rows at_ row [] at_ row
  | step {start stop first next shares last end_} : start.val ≤ stop.val → relocs.inside inst rows first start stop = ok next →
      Walk inst rows stop next shares last end_ → Walk inst rows start first (⟨start.val,stop.val,first.val,next.val⟩ :: shares) last end_

theorem walk_exact (lists : Lists inst rows offsets) {start first shares last end_} (walk : Walk inst rows start first shares last end_) :
    first.val ≤ offsets.length → (∀ k x, k < first.val → offsets[k]? = some x → x.val < start.val) →
    (∀ k x, end_.val ≤ k → offsets[k]? = some x → last.val ≤ x.val) →
    (∀ k x, first.val ≤ k → offsets[k]? = some x → start.val ≤ x.val) ∧
      ∀ s ∈ shares, ∀ k x, offsets[k]? = some x → (s.first ≤ k ∧ k < s.next ↔ s.start ≤ x.val ∧ x.val < s.stop) := by
  induction walk with
  | stop at_ row => exact fun _ _ after => ⟨after,fun _ h => by simp at h⟩
  | step order run _ rest =>
    rename_i start stop first next shares last end_ _
    intro known before after
    obtain ⟨n,run',low,high,all,_⟩ := inside_exact lists first start stop known order
    obtain rfl : n = next := by rw [run] at run'; simpa using run'.symm
    have below : ∀ k x, k < n.val → offsets[k]? = some x → x.val < stop.val := by
      intro k x a b
      rcases Nat.lt_or_ge k first.val with lt | ge
      · have := before k x lt b; omega
      · exact (all k x ge a b).2
    obtain ⟨above,shares_⟩ := rest high below after
    constructor
    · intro k x a b
      rcases Nat.lt_or_ge k n.val with lt | ge
      · exact (all k x a lt b).1
      · have := above k x ge b; omega
    · intro s m k x b
      rcases List.mem_cons.mp m with rfl | m
      · constructor
        · intro ⟨x1,x2⟩; exact all k x x1 x2 b
        · intro ⟨x1,x2⟩
          have x1 : start.val ≤ x.val := x1
          have x2 : x.val < stop.val := x2
          refine ⟨?_,?_⟩
          · show first.val ≤ k
            by_contra c; have := before k x (by omega) b; omega
          · show k < n.val
            by_contra c; have := above k x (by omega) b; omega
      · exact shares_ s m k x b

/-- **If the check after the walk passes, each record has all relocations inside it and no other.** This does not assume that the
table is in order. -/
theorem shares_exact (lists : Lists inst rows offsets) {shares : List Share} {last end_ : Std.Usize}
    (walk : Walk inst rows 0#usize 0#usize shares last end_) (passes : relocs.ordered_after inst rows end_ last = ok true) :
    ∀ s ∈ shares, ∀ k x, offsets[k]? = some x → (s.first ≤ k ∧ k < s.next ↔ s.start ≤ x.val ∧ x.val < s.stop) := by
  rw [ordered_exact lists] at passes
  have ordered : Ordered last.val (offsets.drop end_.val) := by simpa using passes
  refine (walk_exact lists walk (by simp) (fun k x a => by simp at a) fun k x a b => ?_).2
  refine ordered.above x (List.mem_of_getElem? (i := k-end_.val) ?_)
  rw [List.getElem?_drop,show end_.val+(k-end_.val) = k by omega]; exact b

/-- **A table in order passes the check**, so sections are sorted only if they need it. -/
theorem in_order_passes (lists : Lists inst rows offsets) (sorted : offsets.Pairwise (·.val ≤ ·.val)) {start first shares last end_}
    (walk : Walk inst rows start first shares last end_) : first.val ≤ offsets.length →
    (∀ k x, first.val ≤ k → offsets[k]? = some x → start.val ≤ x.val) → relocs.ordered_after inst rows end_ last = ok true := by
  induction walk with
  | stop at_ row =>
    intro _ above
    rw [ordered_exact lists,decide_eq_true]
    refine .of_sorted (sorted.drop) fun x m => ?_
    obtain ⟨i,_,is⟩ := List.getElem_of_mem m
    refine above (row.val+i) x (by omega) ?_
    rw [← List.getElem?_drop,← is]; exact List.getElem?_eq_getElem _
  | step order run _ rest =>
    rename_i start stop first next shares last end_ _
    intro known above
    obtain ⟨n,run',low,high,_,ends⟩ := inside_exact lists first start stop known order
    obtain rfl : n = next := by rw [run] at run'; simpa using run'.symm
    refine rest high fun k x a b => ?_
    have inside : n.val < offsets.length := by have := (List.getElem?_eq_some_iff.mp b).1; omega
    have get := List.getElem?_eq_getElem inside
    have out := ends _ get
    have least := above n.val _ low get
    have far : stop.val ≤ (offsets[n.val]).val := by omega
    rcases Nat.eq_or_lt_of_le a with same | lt
    · rw [← same,get] at b; cases b; exact far
    · obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp b
      exact Nat.le_trans far (List.pairwise_iff_getElem.mp sorted n.val k inside hk lt)

#print axioms shares_exact
#print axioms in_order_passes
end FrameRelocs
