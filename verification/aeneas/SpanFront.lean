import SpanShape
import LinkAllocationRefines

/-! The allocator's Rust entry points, including both rejected constructors
and the unchanged cursor returned by every unsuccessful append. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans cursor OverflowMode

namespace LinkAllocation.Extracted

def Opened (base used cap : Nat) : core.result.Result Cursor Str → Prop
  | .Err e =>
      (Mir.bound ≤ base + cap ∧ e = toStr "a patch segment extends past the address space") ∨
      (base + cap < Mir.bound ∧ cap < used ∧ e = toStr "a patch segment uses more than its capacity")
  | .Ok c =>
      used ≤ cap ∧ base + cap < Mir.bound ∧ c.next.val = base + used ∧ c.end.val = base + cap ∧
        Cursor.impl.next c = ok c.next ∧ Cursor.impl.end c = ok c.end

theorem openSegment (base used cap : Std.U64) :
    Cursor.new base used cap ⦃ r => Opened base.val used.val cap.val r ⦄ := by
  have sum := Std.U64.checked_add_bv_spec base cap
  cases h : Std.U64.checked_add base cap with
  | none =>
    rw [h] at sum
    have propagate (e : Str) :
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Cursor (core.convert.FromSame Str) (.Err e) = ok (.Err e) :=
      bind_ok e (fun v => ok (core.result.Result.Err v : core.result.Result Cursor Str))
    simp only [Cursor.new,lift,h,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      propagate,bind_ok,WP.spec_ok,Opened]
    exact .inl ⟨by unfold Mir.bound; scalar_tac,trivial⟩
  | some stop =>
    rw [h] at sum
    have le : base.val + cap.val < Mir.bound := by unfold Mir.bound; scalar_tac
    by_cases enough : used > cap
    · simp only [Cursor.new,lift,h,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,ite_eq_left enough,WP.spec_ok,Opened]
      exact .inr ⟨le,by scalar_tac,trivial⟩
    · obtain ⟨first,run,eq⟩ := returns
        (UScalar.add_spec (x := base) (y := used) (by scalar_tac))
      simp only [Cursor.new,lift,h,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        bind_ok,ite_eq_right enough,add64 run,WP.spec_ok,Opened]
      exact ⟨by scalar_tac,le,eq,sum.2.1,rfl,rfl⟩

def Prefix (before : Cursor) (n a : Nat) (out : core.result.Result Std.U64 String × Cursor) : Prop :=
  let q : Mir.Request := ⟨n,a⟩
  match out.1 with
  | .Err _ => ¬ Fits before.next.val before.end.val q ∧ out.2 = before
  | .Ok p => First before.next.val q.a p.val ∧ out.2.next.val = p.val + n ∧
      out.2.next ≤ out.2.end ∧ out.2.end = before.end

theorem same (x y : Cursor) (h : project x = project y) : x = y := by
  cases x
  cases y
  simp [project] at *
  exact ⟨UScalar.eq_of_val_eq h.1,UScalar.eq_of_val_eq h.2⟩

theorem appendExact (c : Cursor) (n a : Std.U64) (valid : c.next ≤ c.end) :
    c.take n a ⦃ r => Prefix c n.val a.val r ⦄ := by
  let q : Mir.Request := ⟨n.val,a.val⟩
  have limit : (project c).stop < Mir.bound := c.end.bv.isLt
  have shape := cursor_safe q (project c) valid limit
  have exactness := cursor_exact q (project c) valid limit
  obtain ⟨⟨answer,after⟩,run,eq⟩ := returns (append c n a valid)
  rw [run,WP.spec_ok]
  change _ = Mir.append _ q at eq
  rw [← eq] at exactness shape
  cases answer with
  | Err _ => exact ⟨exactness.mp rfl,same after c shape⟩
  | Ok p =>
    change First _ _ _ ∧ _ ∧ _ ∧ _ at shape
    exact ⟨shape.1,shape.2.1,shape.2.2.1,UScalar.eq_of_val_eq shape.2.2.2⟩

#print axioms openSegment
#print axioms appendExact

end LinkAllocation.Extracted
