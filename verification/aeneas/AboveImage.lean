import PartialLoop
import ReservedRoom
import YieldLoop

/-! Where a first patch puts its own segments: above the image, and past what the file has. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_first
open core.iter.traits.iterator (Iterator)
open PartialLoop (Gives)
open YieldLoop (along same_value)
namespace AboveImage
-- Addition is a different function with and without overflow checks.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

private theorem aligned (value to_ : Std.U64) : Gives (align value to_) fun r => ∀ x, r = some x →
    value.val ≤ x.val ∧ to_.val ∣ x.val := by
  unfold align
  by_cases zero : to_.val = 0
  · rw [show core.num.U64.div_ceil value to_ = _ from UScalar.div_ceil_zero value to_ zero]
    intro r ran; simp at ran
  · obtain ⟨z,run,_⟩ := Straight.result (UScalar.div_ceil.spec value to_ zero)
    obtain ⟨z',run',low,_⟩ := Straight.result (UScalar.div_ceil.spec_bounds value to_ zero)
    rw [run] at run'
    obtain rfl := same_value run'
    rw [show core.num.U64.div_ceil value to_ = _ from run,bind_ok]
    refine Gives.ret fun x is => ?_
    have mul := Std.U64.checked_mul_bv_spec z to_
    rw [is] at mul
    exact ⟨by rw [mul.2.1]; exact low,by rw [mul.2.1]; exact Nat.dvd_mul_left _ _⟩

/-- **The first free place is above every segment**, by at least a page, and past the first `file_len` bytes of the file. Both
are whole pages, of the largest size that a segment asks for. -/
theorem past_above (segments : Slice bald_elf_replace_elf.Segment) (file_len : Std.U64) :
    Gives (At.past segments file_len) fun r => ∀ at_ page, r = some (at_,page) →
      (∀ s ∈ segments.val, s.kind.val = 1 → s.vaddr.val + s.memsz.val + page.val ≤ at_.1.val ∧ s.align.val ≤ page.val) ∧
      4096 ≤ page.val ∧ file_len.val ≤ at_.2.val ∧ page.val ∣ at_.1.val ∧ page.val ∣ at_.2.val := by
  have yields := (Iterator.Yields.ofSlice segments 0).filter
    At.past.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SegmentBool () (fun s => decide (s.kind = bald_elf_types.PT_LOAD))
    (fun _ _ => rfl)
  rw [List.drop_zero] at yields
  unfold At.past
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨segments,0⟩ : core.slice.iter.Iter bald_elf_replace_elf.Segment) = it := by
    simpa [core.slice.Slice.iter] using start
  refine Gives.step fun it start => ?_
  obtain rfl := same_value start
  unfold At.past_loop
  refine along yields (fun i (now : Std.U64 × Std.U64) => (i,now)) (fun before now =>
    4096 ≤ now.1.val ∧ ∀ s ∈ before, s.vaddr.val + s.memsz.val ≤ now.2.val ∧ s.align.val ≤ now.1.val) ?_ ?_ ⟨by simp,by simp⟩
  · rintro i j s ⟨page,loaded⟩ before next here ⟨big,all_⟩
    dsimp only at big all_
    have next : core.iter.adapters.filter.Filter.next (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Segment)
      At.past.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SegmentBool i = ok (some s,j) := next
    unfold At.past_loop.body
    simp only [next,bind_ok,uncurry,lift]
    have sum := Std.U64.checked_add_bv_spec s.vaddr s.memsz
    cases is : U64.checked_add s.vaddr s.memsz with
    | none =>
      refine Gives.step fun cf way => ?_
      obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
      refine Gives.step fun o made => ?_
      obtain rfl : none = o := same_value made
      exact Gives.ret fun _ _ h => by simp at h
    | some top =>
      rw [is] at sum
      refine Gives.step fun cf way => ?_
      obtain rfl : core.ops.control_flow.ControlFlow.Continue top = cf := same_value way
      refine Gives.ret ⟨_,rfl,?_⟩
      have maxed (a b : Std.U64) : (core.cmp.impls.OrdU64.max a b).val = max a.val b.val := by simp
      simp only [maxed,List.forall_mem_append,List.forall_mem_singleton]
      refine ⟨Nat.le_trans big (Nat.le_max_left _ _),fun s m => ?_,?_⟩
      · have := all_ s m
        exact ⟨Nat.le_trans this.1 (Nat.le_max_left _ _),Nat.le_trans this.2 (Nat.le_max_left _ _)⟩
      · exact ⟨Nat.le_trans (Nat.le_of_eq sum.2.1.symm) (Nat.le_max_right _ _),Nat.le_max_right _ _⟩
  · rintro i j ⟨page,loaded⟩ next ⟨big,all_⟩
    dsimp only at big all_
    have next : core.iter.adapters.filter.Filter.next (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Segment)
      At.past.closure.Insts.CoreOpsFunctionFnMutTupleShared2Shared1SegmentBool i = ok (none,j) := next
    unfold At.past_loop.body
    simp only [next,bind_ok,uncurry]
    refine Gives.step fun a one => ?_
    have one := aligned _ _ a one
    cases a with
    | none =>
      refine Gives.step fun cf way => ?_
      obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
      refine Gives.step fun o made => ?_
      obtain rfl : none = o := same_value made
      exact Gives.ret fun _ _ h => by simp at h
    | some a =>
    have one := one a rfl
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Continue a = cf := same_value way
    simp only [lift,bind_ok]
    have sum := Std.U64.checked_add_bv_spec a page
    cases is : U64.checked_add a page with
    | none =>
      refine Gives.step fun cf way => ?_
      obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
      refine Gives.step fun o made => ?_
      obtain rfl : none = o := same_value made
      exact Gives.ret fun _ _ h => by simp at h
    | some b =>
    rw [is] at sum
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Continue b = cf := same_value way
    refine Gives.step fun c two => ?_
    have two := aligned _ _ c two
    cases c with
    | none =>
      refine Gives.step fun cf way => ?_
      obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
      refine Gives.step fun o made => ?_
      obtain rfl : none = o := same_value made
      exact Gives.ret fun _ _ h => by simp at h
    | some c =>
    have two := two c rfl
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Continue c = cf := same_value way
    refine Gives.ret fun at_ p h => ?_
    obtain ⟨same,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    subst same
    refine ⟨fun s m load => ?_,big,two.1,?_,two.2⟩
    · have := all_ s (List.mem_filter.mpr ⟨m,by
        simpa using UScalar.eq_of_val_eq (load.trans (by rw [bald_elf_types.PT_LOAD]; rfl))⟩)
      have := sum.2.1
      dsimp only at *
      omega
    · show page.val ∣ b.val
      rw [sum.2.1]; exact Nat.dvd_add one.2 (Nat.dvd_refl _)

/-- **Each area starts where the last one ended**, in memory and in the file, and is at least as large as asked. So no two
share a byte, and all of them are at the same distance from their place in the file. -/
theorem taken (at_ : At) (capacity to_ : Std.U64) : Gives (At.take at_ capacity to_) fun r => ∀ a, r.1 = some a →
    a.vaddr = at_.1 ∧ a.offset = at_.2 ∧ a.used.val = 0 ∧ capacity.val ≤ a.capacity.val ∧ to_.val ∣ a.capacity.val ∧
      r.2.1.val = at_.1.val + a.capacity.val ∧ r.2.2.val = at_.2.val + a.capacity.val := by
  unfold At.take
  refine Gives.step fun c one => ?_
  have one := aligned _ _ c one
  cases c with
  | none =>
    refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
    refine Gives.step fun o made => ?_
    obtain rfl : none = o := same_value made
    exact Gives.ret fun _ h => by simp at h
  | some c =>
  have one := one c rfl
  obtain ⟨x,y⟩ := at_
  refine Gives.step fun cf way => ?_
  obtain rfl : core.ops.control_flow.ControlFlow.Continue c = cf := same_value way
  obtain ⟨r,made,is⟩ := area_new x y 0#u64 c
  refine Gives.step (m := bald_elf_replace_spans.cursor.Area.new x y 0#u64 c) fun r' ran => ?_
  rw [made] at ran
  obtain rfl := same_value ran
  rcases is with ⟨rfl,_⟩ | ⟨rfl,_,memory,file⟩
  · refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := same_value way
    refine Gives.step fun o made => ?_
    obtain rfl : none = o := same_value made
    exact Gives.ret fun _ h => by simp at h
  · refine Gives.step fun cf way => ?_
    obtain rfl : core.ops.control_flow.ControlFlow.Continue _ = cf := same_value way
    obtain ⟨e,run,wrap,e_⟩ := Straight.plus64 x c (by scalar_tac)
    obtain ⟨f,run',wrap',f_⟩ := Straight.plus64 y c (by scalar_tac)
    refine Gives.step fun e' ends => ?_
    obtain rfl : e = e' := by
      unfold bald_elf_replace_spans.cursor.Area.end at ends
      first
      | (rw [run] at ends; exact same_value ends)
      | (rw [wrap] at ends; exact same_value ends)
    have finish (r) (is : r = (some (⟨x,y,0#u64,c⟩ : bald_elf_replace_spans.cursor.Area),((e,f) : At))) : ∀ a, r.1 = some a →
        a.vaddr = x ∧ a.offset = y ∧ a.used.val = 0 ∧ capacity.val ≤ a.capacity.val ∧ to_.val ∣ a.capacity.val ∧
          r.2.1.val = x.val + a.capacity.val ∧ r.2.2.val = y.val + a.capacity.val := by
      subst is
      intro a h
      obtain rfl := Option.some.inj h
      exact ⟨rfl,rfl,rfl,one.1,one.2,e_,f_⟩
    simp only [run',wrap',lift,bind_ok]
    exact Gives.ret (finish _ rfl)

#print axioms past_above
#print axioms taken
end AboveImage
