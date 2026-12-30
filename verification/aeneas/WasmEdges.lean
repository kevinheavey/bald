import WasmPlaceSteps

/-! Where the stack and the heap are. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout PartialLoop
namespace WasmPlace
set_option linter.unusedSimpArgs false

theorem least {n p a : Nat} (h : Up n p a) : n ≤ a := h.1

/-- What `place` does once it knows the bottom. -/
def finish (bottom size : Std.U64) : Result (core.result.Result Stack Str) := do
  let b ← core.num.U64.is_multiple_of size 16#u64
  if b then
    let o ← lift (U64.checked_add bottom size)
    let r ← core.option.Option.ok_or o (toStr "stack size overflow")
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | .Continue top => ok (.Ok { bottom, top })
    | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Stack (core.convert.FromSame Str) residual
  else ok (.Err (toStr "stack size must be 16-byte aligned"))

theorem finish_ok (bottom size : Std.U64) : Gives (finish bottom size) fun r => ∀ s, r = .Ok s → s.bottom = bottom ∧ s.top.val = bottom.val+size.val := by
  unfold finish
  refine Gives.step fun b _ => ?_
  cases b with
  | false => exact Gives.ret (by nofun)
  | true =>
    have sum := Std.U64.checked_add_bv_spec bottom size
    simp only [lift, bind_ok, ↓reduceIte]
    cases e : U64.checked_add bottom size with
    | none =>
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact Gives.step fun _ _ => Gives.ret (by nofun)
    | some top =>
      rw [e] at sum
      simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact Gives.ret fun s eq => by cases eq; exact ⟨rfl, sum.2.1⟩

/-- **The stack is at the start of memory, or behind the data.** -/
theorem stack_ok (data_end size : Std.U64) (first pic : Bool) : Gives (Stack.place data_end size first pic) fun r => ∀ s, r = .Ok s →
    s.top.val = s.bottom.val+size.val ∧ if first || pic then s.bottom.val = 0 else data_end.val ≤ s.bottom.val := by
  have low : Gives (finish 0#u64 size) fun r => ∀ s, r = .Ok s → s.top.val = s.bottom.val+size.val ∧ s.bottom.val = 0 :=
    (finish_ok 0#u64 size).imp fun r h s e => by obtain ⟨a, b⟩ := h s e; exact ⟨by rw [a]; exact b, by rw [a]; rfl⟩
  cases first with
  | true => exact low
  | false =>
    cases pic with
    | true => exact low
    | false =>
      show Gives (do let r ← bald_wasm_select.select.checked_align data_end 4#u32; let cf ← core.result.Result.Insts.CoreOpsTry.branch r; _) _
      refine Gives.step fun r run => ?_
      have up := checked_align_ok data_end 4#u32 r run
      cases r with
      | Ok bottom =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        intro r ran s e
        obtain ⟨a, b⟩ := finish_ok bottom size r ran s e
        rw [a]
        exact ⟨b, least (up _ rfl).2⟩
      | Err e =>
        simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact Gives.step fun _ _ => Gives.ret (by nofun)

/-- The heap starts at `n`, unless that is too far. -/
theorem fits_ok (s : Stack) (reserved limit n : Std.U64) (after : s.top.val ≤ n.val ∧ reserved.val ≤ n.val) :
    Gives (if n > limit then ok (.Err (toStr "linear memory overflow")) else ok (.Ok n) : Result (core.result.Result Std.U64 Str)) fun r => ∀ m, r = .Ok m →
      s.top.val ≤ m.val ∧ reserved.val ≤ m.val ∧ m.val ≤ limit.val := by
  split
  · exact Gives.ret (by nofun)
  next h => exact Gives.ret fun m e => by cases e; exact ⟨after.1, after.2, by scalar_tac⟩

theorem aligned_ok (s : Stack) (reserved limit «end» : Std.U64) (after : s.top.val ≤ «end».val ∧ reserved.val ≤ «end».val) :
    Gives (do
      let r ← bald_wasm_select.select.checked_align «end» 4#u32
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue val => if val > limit then ok (.Err (toStr "linear memory overflow")) else ok (.Ok val)
      | .Break residual => core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.U64 (core.convert.FromSame Str) residual :
        Result (core.result.Result Std.U64 Str))
      fun r => ∀ m, r = .Ok m → s.top.val ≤ m.val ∧ reserved.val ≤ m.val ∧ m.val ≤ limit.val := by
  refine Gives.step fun r run => ?_
  have up := checked_align_ok «end» 4#u32 r run
  cases r with
  | Ok n =>
    have := least (up _ rfl).2
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    exact fits_ok s reserved limit n ⟨by omega, by omega⟩
  | Err e =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact Gives.step fun _ _ => Gives.ret (by nofun)

/-- **The heap starts behind the stack, the data and what is reserved for data.** -/
theorem heap_ok {F : Type} (inst : core.ops.function.FnOnce F Unit Bool) (s : Stack) (reserved : Std.U64) (referenced : Bool) (defined : F)
    (limit : Std.U64) : Gives (Stack.heap_base inst s reserved referenced defined limit) fun r => ∀ n, r = .Ok n →
      s.top.val ≤ n.val ∧ reserved.val ≤ n.val ∧ n.val ≤ limit.val := by
  unfold Stack.heap_base
  refine Gives.step fun e max => ?_
  have after : s.top.val ≤ e.val ∧ reserved.val ≤ e.val := by
    have max : core.cmp.impls.OrdU64.max s.top reserved = e := by simpa [lift] using max
    rw [← max]
    unfold core.cmp.impls.OrdU64.max
    split <;> scalar_tac
  cases referenced with
  | true => exact aligned_ok s reserved limit e after
  | false =>
    refine Gives.step fun b _ => ?_
    cases b with
    | true => exact aligned_ok s reserved limit e after
    | false => exact fits_ok s reserved limit e after

/-- **The word that marks shared memory as filled** is behind the data, aligned, and what comes next is behind it. -/
theorem flag_ok {σ : Type} [Foreign σ] [Calls σ] (memory_end : Std.U64) : Gives (reserve_flag memory_end) fun r => ∀ flag, r.1 = .Ok flag →
    memory_end.val ≤ flag.val ∧ flag.val%4 = 0 ∧ r.2.val = flag.val+4 := by
  unfold reserve_flag
  refine Gives.step fun r run => ?_
  have up := align_ok (σ := σ) 2#u32 memory_end r run
  cases r with
  | Err e =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine Gives.step fun x back => Gives.ret fun flag e => ?_
    simp only at e
    subst e
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
  | Ok flag =>
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    obtain ⟨least_, aligned, _⟩ := (up _ rfl).2
    have sum := Std.U64.checked_add_bv_spec flag 4#u64
    refine Gives.step fun o plus => ?_
    rw [show U64.checked_add flag 4#u64 = o from by simpa [lift] using plus] at sum
    cases o with
    | none =>
      simp only [core.option.Option.Insts.AnyhowContextTNever.context, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      refine Gives.step fun x back => Gives.ret fun flag e => ?_
      simp only at e
      subst e
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at back
    | some last =>
      simp only [core.option.Option.Insts.AnyhowContextTNever.context, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      exact Gives.ret fun n e => by cases e; exact ⟨least_, by simpa using aligned, sum.2.1⟩

#print axioms flag_ok
#print axioms stack_ok
#print axioms heap_ok
end WasmPlace
