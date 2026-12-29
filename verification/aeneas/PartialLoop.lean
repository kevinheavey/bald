import Straight

/-! What a loop returns, if it returns. The proofs that use this say nothing
about loops that fail or run forever. -/
open Aeneas Aeneas.Std Result ControlFlow Lean.Order
namespace PartialLoop

/-- Both halves of a computation that returned. -/
theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y : β} (ran : (m >>= f) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa using ran⟩
  | vis e k => simp at ran
  | div => simp at ran

unseal Result in
private theorem low {α : Type u} (x : Result α) : (div : Result α) ⊑ x := by
  have h : (Lean.Order.bot : Data.Coinductive.ITree RustEffect α) ⊑ x := Lean.Order.bot_le _
  rw [Data.Coinductive.ITree.div_is_bot] at h
  exact h

private theorem no_div {α : Type u} {x : α} (h : (ok x : Result α) ⊑ div) : False := by
  have := PartialOrder.rel_antisymm h (low _)
  simp at this

/-- As `bound`, for any universes. -/
private theorem bound_any {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β} (ran : Aeneas.Std.bind m f = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa using ran⟩
  | vis e k => simp at ran
  | div => simp at ran

private theorem further {α : Type u} {β : Type v} (m : Result α) {f g : α → Result β} (h : ∀ x, f x ⊑ g x) :
    Aeneas.Std.bind m f ⊑ Aeneas.Std.bind m g :=
  Aeneas.Std.bind_mono (fun _ : α → Result β => m) (fun f => f) (fun _ _ _ => PartialOrder.rel_refl) (fun _ _ h => h) f g h

open Classical in
/-- An invariant holds when the loop ends. A structure that holds a `dyn Fn` is not in `Type`, so this is for any universe. -/
theorem returns_any {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} (inv : α → Prop) (post : β → Prop)
    (step : ∀ x r, inv x → body x = ok r → match r with | cont y => inv y | done y => post y) {x : α} {y : β}
    (start : inv x) (ran : loop body x = ok y) : post y := by
  -- The loop is below the function that runs forever where the claim is wrong.
  let bad (x : α) : Prop := inv x ∧ ∃ y, loop body x = ok y ∧ ¬post y
  let kept (x : α) : Result β := if bad x then div else loop body x
  have small (x : α) : kept x ⊑ loop body x := by
    dsimp only [kept]
    split
    · exact low _
    · exact PartialOrder.rel_refl
  have least : loop body ⊑ kept := by
    apply loop.fixpoint_induct body (fun f => f ⊑ kept)
    · exact fun c hc h => csup_le hc h
    · intro f below x
      by_cases wrong : bad x
      · obtain ⟨here,y,eq,no⟩ := wrong
        have : kept x = div := ite_eq_left ⟨here,y,eq,no⟩
        rw [this]
        rw [loop] at eq
        obtain ⟨r,run,rest⟩ := bound_any eq
        have next := step x r here run
        dsimp only
        rw [run]
        cases r with
        | cont z =>
          have : kept z = div := ite_eq_left ⟨next,y,by simpa using rest,no⟩
          simpa [this] using below z
        | done z =>
          have : z = y := by simpa using rest
          exact absurd (this ▸ next) no
      · have : kept x = loop body x := ite_eq_right wrong
        rw [this,loop]
        refine further (body x) fun r => ?_
        cases r with
        | cont z => exact PartialOrder.rel_trans (below z) (small z)
        | done z => exact PartialOrder.rel_refl
  by_cases good : post y
  · exact good
  · have : kept x = div := ite_eq_left ⟨start,y,ran,good⟩
    have := this ▸ ran ▸ least x
    exact (no_div this).elim

/-- An invariant holds when the loop ends. -/
theorem returns {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop) (post : β → Prop)
    (step : ∀ x r, inv x → body x = ok r → match r with | cont y => inv y | done y => post y) {x : α} {y : β}
    (start : inv x) (ran : loop body x = ok y) : post y := returns_any inv post step start ran

/-- Whatever this computation returns has the property. -/
def Gives {α : Type} (m : Result α) (post : α → Prop) : Prop := ∀ x, m = ok x → post x

theorem Gives.step {α β : Type} {m : Result α} {f : α → Result β} {post : β → Prop}
    (h : ∀ x, m = ok x → Gives (f x) post) : Gives (m >>= f) post := by
  intro y ran
  obtain ⟨x,one,two⟩ := bound ran
  exact h x one y two

theorem Gives.ret {α : Type} {x : α} {post : α → Prop} (h : post x) : Gives (ok x) post := by
  intro y ran
  have : x = y := by simpa using ran
  exact this ▸ h

theorem Gives.imp {α : Type} {m : Result α} {p q : α → Prop} (h : Gives m p) (weaker : ∀ x, p x → q x) : Gives m q :=
  fun x ran => weaker x (h x ran)

theorem Gives.loops {α β : Type} {body : α → Result (ControlFlow α β)} (inv : α → Prop) {post : β → Prop}
    (step : ∀ x, inv x → Gives (body x) fun r => match r with | cont y => inv y | done y => post y) {x : α}
    (start : inv x) : Gives (loop body x) post :=
  fun _ ran => returns inv post (fun x r here run => step x here r run) start ran

theorem got {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} :
    Gives (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  simp only [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize] at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

theorem got_mut {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} :
    Gives (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i) fun r =>
      v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y := by
  rw [alloc.vec.Vec.index_mut_slice_index]
  unfold alloc.vec.Vec.index_mut_usize
  refine Gives.step fun x ran => Gives.ret ⟨?_,fun y => ?_⟩
  · exact got x (by rw [alloc.vec.Vec.index_slice_index]; exact ran)
  · simp

theorem pushed {T : Type} {v : alloc.vec.Vec T} {x : T} : Gives (alloc.vec.Vec.push v x) fun w => w.val = v.val ++ [x] := by
  intro w ran
  unfold alloc.vec.Vec.push at ran
  dsimp only at ran
  split at ran
  · have := (show _ = w by simpa using ran)
    rw [← this]
    simp
  · simp at ran

/-- An unsigned sum that either was checked or can wrap around. -/
def Sum (x y z : Std.U64) : Prop := x + y = ok z ∨ Std.U64.wrapping_add x y = z

theorem Sum.val {x y z : Std.U64} (h : Sum x y z) (room : x.val + y.val < 2^64) : z.val = x.val + y.val := by
  rcases h with h | h
  · obtain ⟨w,run,_,eq⟩ := Straight.plus64 x y (by scalar_tac)
    rw [h] at run
    have : z = w := by simpa using run
    rw [this]
    exact eq
  · obtain ⟨w,_,run,eq⟩ := Straight.plus64 x y (by scalar_tac)
    rw [← h,run]
    exact eq

/-- The next element of a slice, if there is one. -/
theorem next_element {T : Type} {it : core.slice.iter.Iter T} :
    Gives (core.slice.iter.IteratorSliceIter.next it) fun r => r.2.slice = it.slice ∧
      (r.1 = none → it.slice.val.length ≤ it.i ∧ r.2 = it) ∧
      ∀ y, r.1 = some y → it.slice.val[it.i]? = some y ∧ r.2.i = it.i + 1 := by
  intro x ran
  unfold core.slice.iter.IteratorSliceIter.next at ran
  split at ran
  · rename_i lt
    have eq := (show _ = x by simpa using ran)
    subst eq
    refine ⟨rfl,fun h => (by cases h),fun y eq => ⟨?_,rfl⟩⟩
    cases eq
    have lt : it.i < it.slice.val.length := by simpa using lt
    rw [List.getElem?_eq_getElem lt]
    rfl
  · rename_i ge
    have eq := (show _ = x by simpa using ran)
    subst eq
    exact ⟨rfl,fun _ => ⟨by simpa using ge,rfl⟩,fun y h => by cases h⟩

/-- A step that only one of the two overflow modes has. -/
macro "maybe_add" : tactic => `(tactic| try refine Gives.step (m := (_ + _ : Result _)) fun _ _ => ?_)
macro "maybe_sub" : tactic => `(tactic| try refine Gives.step (m := (_ - _ : Result _)) fun _ _ => ?_)
macro "maybe_mul" : tactic => `(tactic| try refine Gives.step (m := (_ * _ : Result _)) fun _ _ => ?_)
macro "maybe_shl" : tactic => `(tactic| try refine Gives.step (m := (_ <<< _ : Result _)) fun _ _ => ?_)

#print axioms returns
#print axioms returns_any
end PartialLoop
