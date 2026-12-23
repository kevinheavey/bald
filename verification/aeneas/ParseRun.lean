import Straight

/-! Read a run of the object parser backwards. If the whole function
succeeded, each step has succeeded, so a proof about what the parser returns
never has to say why the other branches fail. -/
open Aeneas Aeneas.Std Result
namespace ParseRun

theorem bind_ok {α β : Type} {m : Result α} {k : α → Result β} {r : β} :
    (Bind.bind m k = ok r) ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m <;> simp

theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem failed {α : Type} {e} {a : α} (h : fail e = ok a) : False := by simp at h

theorem plus {t} {a b c : UScalar t} (h : a + b = ok c) : c.val = a.val + b.val := by
  have := UScalar.add_equiv a b
  rw [h] at this
  exact this.2.1

theorem times {t} {a b c : UScalar t} (h : a * b = ok c) : c.val = a.val * b.val := by
  have := UScalar.mul_equiv a b
  rw [show UScalar.mul a b = ok c from h] at this
  exact this.2.1

/-- Without overflow checks the sum wraps, but not below the length of a buffer. -/
theorem wrapped {a b c m : Std.Usize} (h : lift (Std.Usize.wrapping_add a b) = ok c) (fits : a.val + b.val ≤ m.val) :
    c.val = a.val + b.val := by
  rw [← same h,Std.Usize.wrapping_add_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits (by simpa [UScalar.size_def] using m.hBounds))

theorem scaled {a b c : Std.Usize} (h : lift (Std.Usize.wrapping_mul a b) = ok c) (fits : a.val * b.val ≤ Std.Usize.max) :
    c.val = a.val * b.val := by
  rw [← same h,Std.Usize.wrapping_mul_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt fits ?_)
  rw [UScalar.size_def]
  simp only [Std.Usize.max,Std.Usize.numBits_def]
  have := Nat.two_pow_pos UScalarTy.Usize.numBits
  omega

/-- A sum in either overflow mode, at most `m`. -/
macro "sum " h:ident " under " m:term : tactic =>
  `(tactic| first | exact ParseRun.plus $h | exact ParseRun.wrapped (m := $m) $h (by simp; omega))

/-- The same for a product and the length of a slice. -/
macro "product " h:ident " in_slice " d:term : tactic =>
  `(tactic| first
      | exact ParseRun.times $h
      | exact ParseRun.scaled $h (Nat.le_trans (m := (Slice.val $d).length) (by first | omega | simp) (Slice.property $d)))

theorem added {x y z : Std.Usize} (h : lift (Usize.checked_add x y) = ok (some z)) : z.val = x.val + y.val := by
  have total := Usize.checked_add_bv_spec x y
  rw [same h] at total
  exact total.2.1

theorem widened (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem widened64 (x : Std.Usize) : (UScalar.cast .U64 x : Std.U64).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds ?_)
  simp only [UScalarTy.numBits]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem tested {α : Type} {c : Prop} [Decidable c] {a b : Result α} {r} (h : (if c then a else b) = ok r) :
    (c ∧ a = ok r) ∨ (¬c ∧ b = ok r) := by
  split at h
  · exact .inl ⟨‹_›,h⟩
  · exact .inr ⟨‹_›,h⟩

theorem branched {α ε : Type} {r : core.result.Result α ε} {cf} :
    core.result.Result.Insts.CoreOpsTry.branch r = ok cf ↔
      (∃ v, r = .Ok v ∧ cf = .Continue v) ∨ ∃ e, r = .Err e ∧ cf = .Break (.Err e) := by
  cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch,eq_comm]

theorem tried {α : Type} {o : Option α} {cf} :
    core.option.Try.branch o = ok cf ↔ (∃ v, o = some v ∧ cf = .Continue v) ∨ (o = none ∧ cf = .Break none) := by
  cases o <;> simp [core.option.Try.branch,eq_comm]

theorem mapped {α ε ε' F : Type} {inst : core.ops.function.FnOnce F ε ε'} {r : core.result.Result α ε} {f v}
    (h : core.result.Result.map_err inst r f = ok (.Ok v)) : r = .Ok v := by
  cases r with
  | Ok a => simpa [core.result.Result.map_err] using h
  | Err e =>
    simp only [core.result.Result.map_err] at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    simp at h

theorem supplied {α ε : Type} {o : Option α} {e : ε} {v}
    (h : core.option.Option.ok_or o e = ok (.Ok v)) : o = some v := by
  cases o <;> simp [core.option.Option.ok_or] at h ⊢
  exact h

theorem residual {β ε ε' : Type} {inst : core.convert.From ε' ε} {e : ε} {v : β}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β inst (.Err e) = ok (.Ok v)) : False := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  simp at h

theorem usize_ok {i : Std.U64} {x} (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from i = ok (.Ok x)) :
    x.val = i.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec i
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  by_cases le : i.val ≤ Usize.max
  · obtain ⟨y,eq,same⟩ := spec.1 le
    cases eq
    exact same
  · obtain ⟨_,eq⟩ := spec.2 (by omega)

/-- Take the next step off a run. -/
macro "peel " h:ident " with " x:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨$x:ident,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

/-- This branch of a run returns an error, so the run did not get here. -/
macro "reject " h:ident : tactic =>
  `(tactic| (exfalso
             repeat (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨_,_,$h:ident⟩ := $h:ident)
             simp [core.option.FromResidual.from_residual,
               core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $h:ident))

/-- Skip a test whose first branch returns an error. -/
macro "skip " h:ident " with " no:ident : tactic =>
  `(tactic| (obtain ⟨_,$h:ident⟩ | ⟨$no:ident,$h:ident⟩ := ParseRun.tested $h:ident
             case' inl => reject $h:ident))

/-- The same when the second branch returns the error. -/
macro "need " h:ident " with " yes:ident : tactic =>
  `(tactic| (obtain ⟨$yes:ident,$h:ident⟩ | ⟨_,$h:ident⟩ := ParseRun.tested $h:ident
             case' inr => reject $h:ident))

/-- Pass a question mark: the result under it has a value. -/
macro "pass " h:ident " with " v:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,$e:ident,shape⟩ | ⟨_,_,shape⟩ := ParseRun.branched.mp go
             all_goals subst shape
             case' inr => reject $h:ident
             clear go
             try dsimp only at $h:ident))

/-- The same for an option. -/
macro "pick " h:ident " with " v:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨$v:ident,$e:ident,shape⟩ | ⟨_,shape⟩ := ParseRun.tried.mp go
             all_goals subst shape
             case' inr => reject $h:ident
             clear go
             try dsimp only at $h:ident))

end ParseRun
