import WasmImageData
import EachMut

/-! The numbers of the data segments that a module stores. `number` counts them after those that code names itself. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop EachMut
open bald_wasm_image_data bald_wasm_image_data.bald_wasm_segments
namespace WasmSegmentNumber
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Whether `number` gives a segment a new number. -/
def chosen (tls : Bool) (o : segments.Output) : Bool := o.runtime.index.isSome && (o.runtime.tls || !tls)

def renumber (o : segments.Output) (n : Std.U32) : segments.Output := {o with runtime := {o.runtime with index := some n}}

/-- The segments `xs` become `ys`: the chosen ones have the numbers from `n` on, and `m` comes after them. -/
inductive Numbered (tls : Bool) : Nat → List segments.Output → List segments.Output → Nat → Prop
  | nil : Numbered tls n [] [] n
  | skip {a xs ys n m} : chosen tls a = false → Numbered tls n xs ys m → Numbered tls n (a::xs) (a::ys) m
  | take {a k xs ys n m} : chosen tls a = true → k.val = n → Numbered tls (n+1) xs ys m → Numbered tls n (a::xs) (renumber a k::ys) m

variable {tls : Bool} {n m : Nat} {xs ys : List segments.Output}

theorem Numbered.append (h : Numbered tls n xs ys m) (k : Numbered tls m xs' ys' m') : Numbered tls n (xs ++ xs') (ys ++ ys') m' := by
  induction h with
  | nil => exact k
  | skip no _ ih => exact .skip no (ih k)
  | take yes is _ ih => exact .take yes is (ih k)

theorem Numbered.most (h : Numbered tls n xs ys m) : m ≤ n+xs.length := by
  induction h with
  | nil => exact Nat.le_add_right _ _
  | skip _ _ ih => simp only [List.length_cons]; omega
  | take _ _ _ ih => simp only [List.length_cons]; omega

private theorem plus {x y z : Std.U32} (h : x + y = ok z ∨ lift (Std.U32.wrapping_add x y) = ok z) (room : x.val+y.val < 2^32) : z.val = x.val+y.val := by
  rcases h with h | h
  · have spec := UScalar.add_equiv x y
    rw [h] at spec
    exact spec.2.1
  · simp only [lift, ok.injEq] at h
    rw [← h, U32.wrapping_add_val_eq, show UScalar.size .U32 = 2^32 by simp [Std.U32.size, Std.U32.numBits]]
    exact Nat.mod_eq_of_lt room

/-- **`number` counts.** -/
theorem number_ok (s : Slice segments.Output) (first : Std.U32) (tls : Bool) (room : first.val+s.val.length < 2^32) :
    Gives (number s first tls) fun r => Numbered tls first.val s.val r.2.val r.1.val := by
  have run : Gives (loop (fun (x : core.slice.iter.IterMut segments.Output × (core.slice.iter.IterMut segments.Output → core.slice.iter.IterMut segments.Output) × Std.U32) =>
      number_loop.body tls x.1 x.2.1 x.2.2) (⟨s,0⟩,fun x => x,first)) fun r => Numbered tls first.val s.val r.2.slice.val r.1.val := by
    refine Gives.loops (fun x => x.1.slice = s ∧ x.1.i ≤ s.val.length ∧ ∃ out, Numbered tls first.val (s.val.take x.1.i) out x.2.2.val ∧
      Ahead x.2.1 x.1.i s.val.length out) ?_ ⟨rfl,Nat.zero_le _,[],by simpa using Numbered.nil,Ahead.start _⟩
    rintro ⟨⟨s',i⟩,back,next⟩ ⟨rfl,le,out,made,returns⟩
    dsimp only at made le returns ⊢
    unfold number_loop.body
    rw [next_mut]
    cases here : s'.val[i]? with
    | none =>
      have past : s'.val.length ≤ i := List.getElem?_eq_none_iff.mp here
      simp only [bind_ok]
      refine Gives.ret ?_
      simp only
      rw [returns ⟨s',i⟩ rfl]
      rw [List.take_of_length_le past] at made
      simpa [List.drop_eq_nil_of_le past] using made
    | some a =>
      obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
      have few := made.most
      rw [List.length_take, Nat.min_eq_left le] at few
      have most : next.val+(1#u32 : Std.U32).val < 2^32 := by
        have one : (1#u32 : Std.U32).val = 1 := rfl
        have : s'.val.length ≤ s'.val.length := Nat.le_refl _
        have room : first.val+s'.val.length < 2^32 := room
        omega
      have more : ∀ {b m'}, Numbered tls next.val [a] [b] m' → Numbered tls first.val (s'.val.take (i+1)) (out ++ [b]) m' := by
        intro b m' h
        rw [List.take_succ_eq_append_getElem lt, at_]
        exact made.append h
      have skip (no : chosen tls a = false) : Numbered tls first.val (s'.val.take (i+1)) (out ++ [a]) next.val := more (.skip no .nil)
      have take (yes : chosen tls a = true) {next1 : Std.U32} (sum : next1.val = next.val+(1#u32 : Std.U32).val) :
          Numbered tls first.val (s'.val.take (i+1)) (out ++ [renumber a next]) next1.val := by
        rw [sum]; exact more (.take yes rfl .nil)
      simp only [bind_ok,uncurry,core.option.Option.is_some]
      cases stored : a.runtime.index.isSome with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact Gives.ret ⟨rfl,lt,_,skip (by simp [chosen,stored]),returns.more lt a⟩
      | true =>
        cases local_ : a.runtime.tls with
        | true =>
          simp only [ite_true]
          refine Gives.step fun next1 sum => Gives.ret ⟨rfl,lt,_,take (by simp [chosen,stored,local_]) (next1 := next1) ?_,
            by have := returns.more lt (renumber a next); simpa only [renumber,local_] using this⟩
          first | exact plus (.inl sum) most | exact plus (.inr sum) most
        | false =>
          cases tls with
          | true =>
            simp only [Bool.false_eq_true,ite_true,ite_false]
            exact Gives.ret ⟨rfl,lt,_,skip (by simp [chosen,local_]),returns.more lt a⟩
          | false =>
            simp only [Bool.false_eq_true,ite_true,ite_false]
            refine Gives.step fun next1 sum => Gives.ret ⟨rfl,lt,_,take (by simp [chosen,stored]) (next1 := next1) ?_,
            by have := returns.more lt (renumber a next); simpa only [renumber,local_] using this⟩
            first | exact plus (.inl sum) most | exact plus (.inr sum) most
  unfold number
  refine Gives.step fun it ran => ?_
  simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut,ok.injEq] at ran
  subst ran
  simp only [uncurry]
  refine Gives.step fun r ran => Gives.ret ?_
  exact run r ran

/-! ### What that means for the module -/

/-- Only numbers change. -/
theorem Numbered.same (h : Numbered tls n xs ys m) : List.Forall₂ (fun a b => b.name = a.name ∧ b.bytes = a.bytes ∧ b.runtime.address = a.runtime.address ∧
    b.runtime.size = a.runtime.size ∧ b.runtime.tls = a.runtime.tls ∧ (b.runtime.index = none ↔ a.runtime.index = none)) xs ys := by
  induction h with
  | nil => exact .nil
  | skip _ _ ih => exact .cons ⟨rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩ ih
  | @take a k _ _ _ _ yes _ _ ih =>
    refine .cons ⟨rfl,rfl,rfl,rfl,rfl,?_⟩ ih
    simp only [chosen,Bool.and_eq_true] at yes
    exact iff_of_false (by simp [renumber]) fun none_ => by simp [none_] at yes

/-- The stored segments, in order. -/
def stored (ys : List segments.Output) : List segments.Output := ys.filter (·.runtime.index.isSome)

/-- **Each number is the place of its segment** among those that the module stores, which follow `n` others. -/
theorem Numbered.placed (h : Numbered false n xs ys m) : m = n+(stored ys).length ∧
    ∀ y ∈ ys, ∀ k, y.runtime.index = some k → n ≤ k.val ∧ (stored ys)[k.val-n]? = some y := by
  induction h with
  | nil => exact ⟨rfl,nofun⟩
  | @skip a xs ys n m no _ ih =>
    have none_ : a.runtime.index = none := by simpa [chosen] using no
    have same : stored (a::ys) = stored ys := by simp [stored,none_]
    rw [same]
    refine ⟨ih.1,fun y mem k is => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [none_] at is; cases is
    · exact ih.2 y mem k is
  | @take a k xs ys n m yes is _ ih =>
    have same : stored (renumber a k::ys) = renumber a k::stored ys := by simp [stored,renumber]
    rw [same]
    refine ⟨by rw [ih.1,List.length_cons]; omega,fun y mem j at_ => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · obtain rfl : k = j := by simpa [renumber] using at_
      simp [is]
    · obtain ⟨le,there⟩ := ih.2 y mem j at_
      refine ⟨by omega,?_⟩
      rw [show j.val-n = j.val-(n+1)+1 by omega,List.getElem?_cons_succ]
      exact there

/-- **So code that names a segment by its number means that segment.** `first` are the segments that come before. -/
theorem Numbered.data {α : Type} {first : List α} {out : segments.Output → α} (h : Numbered false first.length xs ys m) {y : segments.Output} (mem : y ∈ ys) {k}
    (is : y.runtime.index = some k) : (first++(stored ys).map out)[k.val]? = some (out y) := by
  obtain ⟨le,there⟩ := h.placed.2 y mem k is
  rw [List.getElem?_append_right le,List.getElem?_map,there]
  rfl

/-- No two segments have one number. -/
theorem Numbered.apart (h : Numbered false n xs ys m) : ys.Pairwise fun a b => ∀ j k, a.runtime.index = some j → b.runtime.index = some k → j.val < k.val := by
  induction h with
  | nil => exact .nil
  | @skip a xs ys n m no _ ih =>
    have none_ : a.runtime.index = none := by simpa [chosen] using no
    exact .cons (fun b _ j k is => by rw [none_] at is; cases is) ih
  | @take a k xs ys n m yes is rest ih =>
    refine .cons (fun b mem i j at_ at' => ?_) ih
    obtain rfl : k = i := by simpa [renumber] using at_
    have := (rest.placed.2 b mem j at').1
    omega

#print axioms number_ok
#print axioms Numbered.same
#print axioms Numbered.data
#print axioms Numbered.apart
end WasmSegmentNumber
