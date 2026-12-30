import ResourceDirs

/-! The merge gets every resource of every input, in order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceSteps ResourceDirs
namespace ResourceGather
set_option linter.unusedSimpArgs false
variable {T C P : Type} {count : core.ops.function.Fn C Std.Usize Std.Usize} {piece : core.ops.function.Fn P (Std.Usize × Std.Usize) T} {c : C} {p : P}

private theorem inner (input : Std.Usize) (m : Nat) : ∀ (i hi : Std.Usize) (v w : alloc.vec.Vec T), hi.val-i.val = m → merge.gather_loop0_loop0 piece ⟨i,hi⟩ p v input = ok w →
    ∃ xs, w.val = v.val ++ xs ∧ xs.length = m ∧ ∀ (j : Nat) x, xs[j]? = some x → ∃ k : Std.Usize, k.val = i.val+j ∧ piece.call p (input,k) = ok x := by
  induction m with
  | zero =>
    intro i hi v w left h
    unfold merge.gather_loop0_loop0 at h
    obtain ⟨r,run,h⟩ := step h
    simp only [merge.gather_loop0_loop0.body,next_none i hi (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    cases h
    exact ⟨[],by simp,rfl,by simp⟩
  | succ m ih =>
    intro i hi v w left h
    unfold merge.gather_loop0_loop0 at h
    obtain ⟨r,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i hi (by omega)
    simp only [merge.gather_loop0_loop0.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨x,hx,run⟩ := got run
    obtain ⟨v',push,run⟩ := got run
    simp only [ok.injEq] at run
    subst run
    obtain ⟨xs,all,len,are⟩ := ih j hi v' w (by omega) h
    refine ⟨x :: xs,by rw [all,pushed push]; simp,by simp [len],fun k y hk => ?_⟩
    cases k with
    | zero => obtain rfl : x = y := by simpa using hk
              exact ⟨i,by simp,hx⟩
    | succ k =>
      obtain ⟨z,zv,hz⟩ := are k y (by simpa using hk)
      exact ⟨z,by omega,hz⟩

/-- The resources of one input. -/
structure Input (count : core.ops.function.Fn C Std.Usize Std.Usize) (piece : core.ops.function.Fn P (Std.Usize × Std.Usize) T) (c : C) (p : P) (i : Std.Usize) (xs : List T) : Prop where
  count : ∃ n : Std.Usize, count.call c i = ok n ∧ xs.length = n.val
  each : ∀ (j : Nat) x, xs[j]? = some x → ∃ k : Std.Usize, k.val = j ∧ piece.call p (i,k) = ok x

private theorem outer (m : Nat) : ∀ (i hi : Std.Usize) (v w : alloc.vec.Vec T), hi.val-i.val = m → merge.gather_loop0 count piece ⟨i,hi⟩ c p v = ok w →
    ∃ xss : List (List T), w.val = v.val ++ xss.flatten ∧ xss.length = m ∧ ∀ (j : Nat) xs, xss[j]? = some xs → ∃ k : Std.Usize, k.val = i.val+j ∧ Input count piece c p k xs := by
  induction m with
  | zero =>
    intro i hi v w left h
    unfold merge.gather_loop0 at h
    obtain ⟨r,run,h⟩ := step h
    simp only [merge.gather_loop0.body,next_none i hi (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    cases h
    exact ⟨[],by simp,rfl,by simp⟩
  | succ m ih =>
    intro i hi v w left h
    unfold merge.gather_loop0 at h
    obtain ⟨r,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i hi (by omega)
    simp only [merge.gather_loop0.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨n,hn,run⟩ := got run
    obtain ⟨v',one,run⟩ := got run
    simp only [ok.injEq] at run
    subst run
    obtain ⟨xs,all,len,are⟩ := inner i _ 0#usize n v v' rfl one
    obtain ⟨xss,all',len',are'⟩ := ih j hi v' w (by omega) h
    refine ⟨xs :: xss,by rw [all',all]; simp,by simp [len'],fun k ys hk => ?_⟩
    cases k with
    | zero =>
      obtain rfl : xs = ys := by simpa using hk
      exact ⟨i,by simp,⟨n,hn,by simpa using len⟩,fun j x hx => by simpa using are j x hx⟩
    | succ k =>
      obtain ⟨z,zv,hz⟩ := are' k ys (by simpa using hk)
      exact ⟨z,by omega,hz⟩

/-- **None is left out, added or moved.** -/
theorem gathers {inputs total : Std.Usize} {out : alloc.vec.Vec T} (h : merge.gather count piece inputs total c p = ok out) :
    ∃ xss : List (List T), out.val = xss.flatten ∧ xss.length = inputs.val ∧ ∀ (i : Nat) xs, xss[i]? = some xs → ∃ k : Std.Usize, k.val = i ∧ Input count piece c p k xs := by
  unfold merge.gather at h
  obtain ⟨xss,all,len,are⟩ := outer _ 0#usize inputs _ out rfl h
  exact ⟨xss,by simpa [alloc.vec.Vec.with_capacity] using all,by simpa using len,fun i xs hx => by simpa using are i xs hx⟩

#print axioms gathers
end ResourceGather
