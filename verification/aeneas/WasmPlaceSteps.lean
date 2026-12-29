import WasmMemoryLayout
import PartialLoop
import WasmArithmetic

/-! What the steps of data placement return: the least multiple of an alignment from an address on. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_layout PartialLoop
namespace WasmPlace
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `a` is the least multiple of `2^p` from `n` on. -/
def Up (n p a : Nat) : Prop := n ≤ a ∧ a % 2^p = 0 ∧ a < n+2^p

theorem up_aligned (n p : Nat) : Up n p (Wasm.Room.aligned n p) := by
  have positive : 0 < 2^p := by positivity
  obtain ⟨le, dvd, least⟩ := UScalar.roundUp_spec n (2^p) positive
  refine ⟨le, Nat.mod_eq_zero_of_dvd dvd, ?_⟩
  change UScalar.roundUp n (2^p) < _
  unfold UScalar.roundUp
  have := Nat.mul_div_le (n+2^p-1) (2^p)
  omega

theorem shift_ok (p : Std.U32) : (p.val < 64 ∧ ∃ d : Std.U64, Std.U64.checked_shl 1#u64 p = some d ∧ d.val = 2^p.val) ∨
    Std.U64.checked_shl 1#u64 p = none := by
  unfold Std.U64.checked_shl UScalar.checked_shl
  split
  next small =>
    have small : p.val < 64 := by simpa using small
    refine .inl ⟨small, _, rfl, ?_⟩
    have := Nat.pow_lt_pow_right (a := 2) (by omega) small
    show (1#64 <<< p.val).toNat = _
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    simpa using this
  · exact .inr rfl

theorem checked_align_ok (n : Std.U64) (p : Std.U32) :
    Gives (bald_wasm_select.select.checked_align n p) fun r => ∀ a, r = .Ok a → p.val < 64 ∧ Up n.val p.val a.val := by
  unfold bald_wasm_select.select.checked_align
  rcases shift_ok p with ⟨small, d, shl, size⟩ | shl
  · obtain ⟨mask, sub, branches⟩ := Wasm.Room.alignment n d p.val size small
    have wraps : Std.U64.wrapping_sub d 1#u64 = mask := by
      obtain ⟨z, one, two, _⟩ := Straight.minus64 d 1#u64 (by have := Nat.two_pow_pos p.val; scalar_tac)
      have : z = mask := by simpa using one.symm.trans sub
      exact this ▸ two
    simp only [shl, lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      bald_arithmetic.checked_align_up_pow2, bald_arithmetic.Pow2Alignment.new, Wasm.Room.power d p.val size, ite_true,
      bald_arithmetic.Pow2Alignment.checked_align_up, sub, wraps]
    rcases branches with ⟨none, _⟩ | ⟨z, some, same⟩
    · simp only [none, bind_ok]
      exact Gives.ret (by nofun)
    · simp only [some, bind_ok, bald_arithmetic.Pow2Alignment.align_down, sub, wraps, lift]
      refine Gives.ret fun a h => ⟨small, ?_⟩
      cases h
      rw [same]
      exact up_aligned _ _
  · simp only [shl, lift, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    refine Gives.step fun _ _ => Gives.ret (by nofun)

theorem align_ok (p : AlignmentPower) (n : Std.U64) :
    Gives (AlignmentPower.align p n) fun r => ∀ a, r = .Ok a → p.val < 64 ∧ Up n.val p.val a.val := by
  unfold AlignmentPower.align bald_wasm_select.select.align core.result.Result.map_err
  refine Gives.step fun r run => ?_
  have h := checked_align_ok n p r run
  cases r with
  | Ok x => exact Gives.ret fun a e => h a (by cases e; rfl)
  | Err e => exact Gives.step fun _ _ => Gives.ret (by nofun)

/-- `a` is the least multiple of `m` from `n` on. -/
def Least (n m a : Nat) : Prop := n ≤ a ∧ a % m = 0 ∧ a < n+m

theorem round_ok (n m : Std.U64) : Gives (bald_arithmetic.checked_align_up n m) fun r => ∀ a, r = some a → Least n.val m.val a.val := by
  unfold bald_arithmetic.checked_align_up
  split
  · exact Gives.ret (by nofun)
  next h =>
    have positive : 0 < m.val := by scalar_tac
    refine Gives.step fun rem run => ?_
    obtain ⟨rem', run', same⟩ := Straight.result (Std.U64.rem_spec n (y := m) (by scalar_tac))
    have : rem' = rem := by simpa using run'.symm.trans run
    subst this
    have less := Nat.mod_lt n.val positive
    split
    next =>
      refine Gives.ret fun a e => ?_
      cases e
      exact ⟨le_rfl, same.symm.trans rfl, by omega⟩
    next _ zero =>
      have some_ : 0 < rem'.val := by
        rcases Nat.eq_zero_or_pos rem'.val with e | e
        · exact absurd (UScalar.eq_of_val_eq e) (by simpa using zero)
        · exact e
      obtain ⟨gap, one, two, size⟩ := Straight.minus64 m rem' (by omega)
      simp only [one, two, lift, bind_ok]
      refine Gives.ret fun a e => ?_
      rcases Wasm.Room.sum n gap with ⟨none, _⟩ | ⟨z, some_, sum⟩
      · rw [none] at e; cases e
      · rw [some_] at e
        cases e
        refine ⟨by omega, ?_, by omega⟩
        have := Nat.div_add_mod n.val m.val
        have whole : a.val = m.val*(n.val/m.val+1) := by rw [Nat.mul_add]; omega
        rw [whole, Nat.mul_mod_right]

/-- Rows of an alignment and a size at the addresses `xs`, one after another from `n`, end at `e`. -/
inductive Run : Nat → List (Nat × Nat) → List Nat → Nat → Prop
  | nil {n} : Run n [] [] n
  | cons {n m k a rest xs e} : Least n m a → Run (a+k) rest xs e → Run n ((m, k) :: rest) (a :: xs) e

def rows (s : List (Std.U64 × Std.U64)) : List (Nat × Nat) := s.map fun x => (x.1.val, x.2.val)
def vals (v : alloc.vec.Vec Std.U64) : List Nat := v.val.map (·.val)

/-- What `?` returns early is an error. -/
theorem failed {α : Type} {x : Unit} {r r' : core.result.Result α anyhow.Error}
    (back : (do let v ← ok x; ok (core.result.Result.Err v)) = ok r') (same : some r' = some r) : ∃ x, r = .Err x :=
  ⟨x, by cases same; simpa using back.symm⟩

/-- **A run of segments without a saved plan.** -/
theorem sequence_ok (domain : Slice Std.U8) (start : Std.U64) (shape : Slice (Std.U64 × Std.U64)) :
    Gives (bald_layout_sequence.place none domain start shape) fun r =>
      ∀ e v, r = .Ok (e, v) → Run start.val (rows shape.val) (vals v) e.val := by
  unfold bald_layout_sequence.place
  simp only [core.option.Option.map, bind_ok]
  refine Gives.step fun it hit => Gives.step fun ⟨e, v, o⟩ run => ?_
  have begins : it.slice = shape ∧ it.i = 0 := by
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at hit
    have := (by simpa using hit : _ = it)
    rw [← this]
    exact ⟨rfl, rfl⟩
  have h : (o = none → Run start.val (rows shape.val) (vals v) e.val) ∧ ∀ r, o = some r → ∃ x, r = .Err x := by
    unfold bald_layout_sequence.place_loop0 at run
    refine Gives.loops (post := fun y => (y.2.2 = none → Run start.val (rows shape.val) (vals y.2.1) y.1.val) ∧
        ∀ r, y.2.2 = some r → ∃ x, r = .Err x)
      (inv := fun x => x.1.slice = shape ∧ ∀ xs e, Run x.2.1.val (rows (shape.val.drop x.1.i)) xs e →
        Run start.val (rows shape.val) (vals x.2.2 ++ xs) e) ?_ ?_ _ run
    · rintro ⟨it, e, v⟩ ⟨same, later⟩
      simp only at same later
      unfold bald_layout_sequence.place_loop0.body
      refine Gives.step fun ⟨o, it'⟩ next => ?_
      obtain ⟨same', ends, more⟩ := next_element _ next
      cases o with
      | none =>
        refine Gives.ret ⟨fun _ => ?_, by nofun⟩
        have over := (ends rfl).1
        have := later [] e.val (by rw [List.drop_eq_nil_of_le (by rw [← same]; exact over)]; exact .nil)
        simpa using this
      | some p =>
        obtain ⟨m, k⟩ := p
        obtain ⟨here, moved⟩ := more _ rfl
        have split_ : shape.val.drop it.i = (m, k) :: shape.val.drop it'.i := by
          rw [moved, ← same]
          obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp here
          rw [← eq, List.drop_eq_getElem_cons lt]
        refine Gives.step fun b _ => ?_
        split
        · refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ⟨by nofun, fun r e => ⟨_, (Option.some.inj e).symm⟩⟩
        refine Gives.step fun o1 up => ?_
        have up := round_ok _ _ _ up
        cases o1 with
        | none =>
          simp only [core.option.Option.Insts.AnyhowContextTNever.context, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          exact Gives.step fun _ back => Gives.ret ⟨by nofun, fun r e => failed back e⟩
        | some a =>
          simp only [core.option.Option.Insts.AnyhowContextTNever.context, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, lift]
          refine Gives.step fun v' push => ?_
          have push := pushed _ push
          rcases Wasm.Room.sum a k with ⟨none, _⟩ | ⟨z, some_, sum⟩
          · simp only [none, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            exact Gives.step fun _ back => Gives.ret ⟨by nofun, fun r e => failed back e⟩
          · simp only [some_, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
            refine Gives.ret ⟨same'.trans same, fun xs e rest => ?_⟩
            have := later (a.val :: xs) e (by rw [split_]; exact .cons (up a rfl) (sum ▸ rest))
            simpa [vals, push] using this
    · exact ⟨begins.1, fun xs e h => by simpa [vals, begins.2, alloc.vec.Vec.with_capacity] using h⟩
  cases o with
  | none => exact Gives.ret fun e' v' eq => by cases eq; exact h.1 rfl
  | some r =>
    obtain ⟨x, rfl⟩ := h.2 r rfl
    exact Gives.ret (by nofun)

#print axioms align_ok
#print axioms sequence_ok
end WasmPlace
