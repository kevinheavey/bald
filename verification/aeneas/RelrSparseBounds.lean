import RelrResidual
import RelrMapped
import RelrSections

/-! The in-place admission macro, row counts and byte offsets. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader Replay Edit
-- Checked MIR has side conditions where unchecked MIR has wrapping operators.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
namespace InPlace

abbrev idx (n : Nat) := scalar (ty := .Usize) n

theorem idxVal (n : Nat) (h : n ≤ Std.Usize.max) : (idx n).val = n := by
  apply Nat.mod_eq_of_lt
  scalar_tac

def allowed (s : Bytes) (a : Area) (tagged : Std.U64 × Std.U64) (count : Option Std.U64) :
    Option (Nat × Nat) := do
  let n ← count
  let total := a.used.val / 24
  if a.offset.val + a.used.val ≤ s.val.length ∧ tagged.1 = a.vaddr ∧ tagged.2 = a.used ∧
      n.val ≤ total ∧ total ≤ n.val + 4096 then some (total, n.val) else none

def projectExtent (x : Option (Std.Usize × Std.Usize)) :=
  x.map fun p => (p.1.val, p.2.val)

end InPlace
open InPlace

private theorem subVal (x y : Std.Usize) (le : y.val ≤ x.val) :
    (x.wrapping_sub y).val = x.val - y.val := by
  have hx : x.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact x.hmax
  rw [Std.Usize.wrapping_sub_val_eq,
    show x.val + (UScalar.size .Usize - y.val) = x.val - y.val + UScalar.size .Usize by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem wrapShift :
    (Std.Usize.wrapping_shl 1#usize (IScalar.hcast .U32 12#i32)).val = 4096 := by
  change (Std.Usize.wrapping_shl 1#usize 12#u32).bv.toNat = 4096
  rw [Std.Usize.wrapping_shl_bv_eq]
  simp [BitVec.shiftLeft]
  cases System.Platform.numBits_eq <;> simp [*]

theorem sparseAdmission (s : Bytes) (a : Area) (tagged : Std.U64 × Std.U64) (n : Option Std.U64) :
    extent s a tagged n ⦃ r => projectExtent r = allowed s a tagged n ⦄ := by
  have mx := s.property
  obtain ⟨_, seen, rfl⟩ := returned (spanSpec s a.offset a.used)
  unfold extent allowed
  simp only [Area.impl.offset, Area.impl.used, bind_ok, seen, Reader.window]
  split
  case isFalse h =>
    cases n <;> simp [projectExtent, h, core.option.Option.filter, core.option.Try.branch,
      core.option.FromResidual.from_residual]
  rename_i fit
  simp [core.option.Option.filter,
    extent.closure.Insts.CoreOpsFunctionFnOnceTupleShared4Shared1SliceU8Bool.call_once,
    Area.impl.vaddr, Area.impl.used, core.tuple.PartialEqPair.eq, fit, RELA_SIZE]
  by_cases addr : tagged.1 = a.vaddr
  case neg => cases n <;> simp [addr, projectExtent]
  by_cases size : tagged.2 = a.used
  case neg => cases n <;> simp [addr, size, projectExtent]
  simp [addr, size]
  step
  have len : total.val = a.used.val / 24 := by
    simpa [show a.used.val ≤ s.val.length - a.offset.val by omega] using total_post
  cases n with
  | none => simp [projectExtent]
  | some k =>
    simp only [bind_ok, Option.bind_some]
    apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec k)
    rintro r ⟨good, bad⟩
    by_cases fits : k.val ≤ Std.Usize.max
    case neg =>
      rw [bad (by omega)]
      simp [projectExtent, show ¬ k.val ≤ a.used.val / 24 by omega]
    obtain ⟨i, rfl, hi⟩ := good fits
    simp only [bind_ok]
    split
    · simp [projectExtent, show ¬ k.val ≤ a.used.val / 24 by omega]
    step*
    all_goals
      first
      | (have := System.Platform.le_numBits; simp; omega)
      | have le : i.val ≤ total.val := by omega
        have sub : i3.val = total.val - i.val := by first | exact i3_post | rw [i3_post, subVal total i le]
        have shift : i4.val = 4096 := by
          first | rw [i4_post, Nat.mod_eq_of_lt (by scalar_tac)]; rfl | rw [i4_post]; exact wrapShift
        simp only [projectExtent, Option.map_some, Option.map_none]
        split <;> (try simp only [Option.some.injEq, Prod.mk.injEq]) <;> omega

theorem sparseShape (n h c : Std.Usize) (holes : h.val ≤ n.val)
    (room : n.val + c.val ≤ Std.Usize.max) :
    sparse_shape n h c ⦃ r => r.1.val = n.val - h.val + c.val ∧ r.2.val = min h.val c.val ⦄ := by
  unfold sparse_shape
  step*
  all_goals
    subst_vars
    simp [Std.Usize.wrapping_add_val_eq, subVal n h holes, core.cmp.impls.OrdUsize.min]
    rw [Nat.mod_eq_of_lt (by scalar_tac)]
    split <;> simp <;> omega

theorem sparseSize (n m : Std.Usize) (room : (n.val + m.val) * 24 ≤ Std.Usize.max)
    (small : (n.val + m.val) * 24 < 2^64) :
    sparse_size n m ⦃ r => r.val = (n.val + m.val) * 24 ⦄ := by
  unfold sparse_size
  rw [RELA_SIZE]
  step*
  all_goals
    subst_vars
    simp [Std.Usize.wrapping_add_val_eq, Std.Usize.wrapping_mul_val_eq,
      UScalar.size_def]
    exact Nat.mod_eq_of_lt (show _ < 2^UScalarTy.Usize.numBits by scalar_tac)

theorem sparseSlot (a : Area) (i : Std.Usize) (room : i.val * 24 ≤ Std.Usize.max)
    (small : a.offset.val + i.val * 24 < 2^64) :
    sparse_slot a i ⦃ p => p.val = a.offset.val + i.val * 24 ⦄ := by
  unfold sparse_slot Area.impl.offset
  rw [RELA_SIZE]
  step*
  all_goals
    subst_vars
    simp [Std.Usize.wrapping_mul_val_eq, Std.U64.wrapping_add_val_eq, UScalar.size_def]
    have fits : i.val * 24 < 2^UScalarTy.Usize.numBits := by scalar_tac
    change i.val * 24 < 2^System.Platform.numBits at fits
    rw [Nat.mod_eq_of_lt fits]
    exact Nat.mod_eq_of_lt small

theorem sparseTail (a : Area) (i : Std.Usize) (room : i.val * 24 ≤ Std.Usize.max)
    (small : a.offset.val + i.val * 24 < 2^64) :
    sparse_tail a i ⦃ p => p.val = a.offset.val + i.val * 24 ⦄ :=
  sparseSlot a i room small

#print axioms sparseAdmission
end Relr.Extracted
