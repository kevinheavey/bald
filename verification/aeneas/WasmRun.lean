import Straight

/-! Steps of translated Rust that has returned. The WebAssembly proofs say what is true if a function returns, so they take its run apart. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace WasmRun
set_option linter.unusedSimpArgs false

theorem step {α β : Type} {m : Result α} {k : α → Result β} {r : β} (h : (Bind.bind m k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  cases m using Result.cases <;> simp_all

/-- The next step of `h`, which ended. -/
macro "unbind " h:ident " with " x:rcasesPat ", " hx:ident : tactic => `(tactic| (
  have rest := step $h
  clear $h
  obtain ⟨$x, $hx, $h⟩ := rest))

theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem lifted {α : Type} {a b : α} (h : (lift a : Result α) = ok b) : b = a := by simpa [lift, eq_comm] using h

/-- Of these, each overflow mode has one. -/
theorem minus {x y z : Std.Usize} (h : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.minusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem plus {x y z : Std.Usize} (h : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (le : x.val+y.val ≤ Std.Usize.max) :
    z.val = x.val+y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.plusSize x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem small {n : Std.Usize} {r} (h : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok r) :
    (∃ x : Std.U32, r = .Ok x ∧ x.val = n.val) ∨ r = .Err () := by
  obtain ⟨r', run, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  cases same (run.symm.trans h)
  by_cases x : n.val ≤ Std.U32.max
  · exact .inl (fits x)
  · exact .inr (big (by omega))

theorem minus64 {x y z : Std.U64} (h : x - y = ok z ∨ lift (Std.U64.wrapping_sub x y) = ok z) (le : y.val ≤ x.val) : z.val = x.val-y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.minus64 x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

theorem plus64 {x y z : Std.U64} (h : x + y = ok z ∨ lift (Std.U64.wrapping_add x y) = ok z) (le : x.val+y.val ≤ Std.U64.max) :
    z.val = x.val+y.val := by
  obtain ⟨w, run, wrapped, v⟩ := Straight.plus64 x y le
  rcases h with h | h
  · rw [run] at h; rw [← same h, v]
  · rw [lifted h, wrapped, v]

@[simp] theorem branch_ok {α ε : Type} (x : α) : core.result.Result.Insts.CoreOpsTry.branch (E := ε) (.Ok x) = ok (.Continue x) := rfl
@[simp] theorem branch_err {α ε : Type} (e : ε) : core.result.Result.Insts.CoreOpsTry.branch (T := α) (.Err e) = ok (.Break (.Err e)) := rfl

/-- What an error returns is one. -/
theorem residual_err {α E F : Type} {i : core.convert.From F E} {e : E} {x : core.result.Result α F}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α i (.Err e) = ok x) : ∃ f, x = .Err f := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  unbind h with v, hv
  exact ⟨v, (same h).symm⟩

/-- `h` got an error, and passes it on. -/
macro "fails " h:ident : tactic => `(tactic| (
  rw [branch_err, bind_ok] at $h:ident
  dsimp only at $h:ident
  unbind $h with r1, hr1
  obtain ⟨f, eq⟩ := residual_err hr1
  subst eq))

/-- `h` goes on. -/
macro "passes " h:ident : tactic => `(tactic| (
  rw [branch_ok, bind_ok] at $h:ident
  dsimp only at $h:ident))

theorem index_ok {n : Std.U64} {r} (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from n = ok r) :
    (∃ x : Std.Usize, r = .Ok x ∧ x.val = n.val) ∨ r = .Err () := by
  obtain ⟨r', run, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  cases same (run.symm.trans h)
  by_cases x : n.val ≤ Std.Usize.max
  · exact .inl (fits x)
  · exact .inr (big (by omega))

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases same h; simp
  · simp at h

theorem unroll {α β : Type} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (body x >>= fun r => match r with | .cont y => loop body y | .done z => ok z) := by
  rw [loop.eq_def]
  exact congrArg (body x >>= ·) (funext fun r => by cases r <;> rfl)

theorem extended {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) :
    w.val = v.val ++ s.val := by
  obtain ⟨w', run, wrote⟩ : ∃ w', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w' ∧ w'.val = v.val ++ s.val := by
    by_cases fits : v.val.length+s.val.length ≤ Std.Usize.max
    · exact Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using fits))
    · unfold alloc.vec.Vec.extend_from_slice at h
      rw [dite_eq_right (by simpa using fits)] at h
      simp at h
  cases same (run.symm.trans h)
  exact wrote

end WasmRun
