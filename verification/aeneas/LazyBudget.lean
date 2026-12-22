import ElfReplaceBudget

/-! A patch budget chooses between two limits. The driver scan that decides
between them runs only when its answer can matter. -/
open Aeneas Aeneas.Std Result bald_elf_replace_budget
namespace LazyBudget

variable {F : Type} (scan : core.ops.function.FnOnce F Unit Bool) (f : F)

/-- The limit in force when `rustc` drove the link, or did not. -/
def limit {α : Type} (native rust : α) (is_rust : Bool) : α := if is_rust then rust else native

private theorem parts_u64 (a b : Std.U64) :
    core.cmp.impls.PartialOrdU64.le a b = decide (a.val ≤ b.val) ∧
      core.cmp.impls.PartialOrdU64.gt a b = decide (b.val < a.val) := ⟨rfl,rfl⟩

/-- The answer is the one the full scan would give, for the byte budget. -/
theorem exceeded_u64 (amount native rust : Std.U64) (b : Bool) (run : scan.call_once f () = ok b) :
    exceeded core.cmp.OrdU64 core.marker.CopyU64 scan amount native rust f =
      ok (if amount.val ≤ (limit native rust b).val then none else some (limit native rust b)) := by
  have small := core.cmp.impls.OrdU64.min_val native rust
  simp only [exceeded]
  cases b <;> by_cases same : native = rust <;> by_cases fits : amount.val ≤ (core.cmp.impls.OrdU64.min native rust).val <;>
    simp [parts_u64,same,run,limit,core.bool.Bool.then_some] <;> grind

/-- No scan, even a failing one, runs when both limits agree or the amount
fits both. -/
theorem unscanned_u64 (amount native rust : Std.U64)
    (irrelevant : native = rust ∨ (amount.val ≤ native.val ∧ amount.val ≤ rust.val)) :
    exceeded core.cmp.OrdU64 core.marker.CopyU64 scan amount native rust f =
      ok (if amount.val ≤ native.val then none else some native) := by
  have small := core.cmp.impls.OrdU64.min_val native rust
  simp only [exceeded]
  by_cases same : native = rust <;> by_cases fits : amount.val ≤ (core.cmp.impls.OrdU64.min native rust).val <;>
    simp [parts_u64,same,core.bool.Bool.then_some] <;> grind

private theorem parts_usize (a b : Std.Usize) :
    core.cmp.impls.PartialOrdUsize.le a b = decide (a.val ≤ b.val) ∧
      core.cmp.impls.PartialOrdUsize.gt a b = decide (b.val < a.val) := ⟨rfl,rfl⟩

theorem exceeded_usize (amount native rust : Std.Usize) (b : Bool) (run : scan.call_once f () = ok b) :
    exceeded core.cmp.OrdUsize core.marker.CopyUsize scan amount native rust f =
      ok (if amount.val ≤ (limit native rust b).val then none else some (limit native rust b)) := by
  have small := core.cmp.impls.OrdUsize.min_val native rust
  simp only [exceeded]
  cases b <;> by_cases same : native = rust <;> by_cases fits : amount.val ≤ (core.cmp.impls.OrdUsize.min native rust).val <;>
    simp [parts_usize,same,run,limit,core.bool.Bool.then_some] <;> grind

theorem unscanned_usize (amount native rust : Std.Usize)
    (irrelevant : native = rust ∨ (amount.val ≤ native.val ∧ amount.val ≤ rust.val)) :
    exceeded core.cmp.OrdUsize core.marker.CopyUsize scan amount native rust f =
      ok (if amount.val ≤ native.val then none else some native) := by
  have small := core.cmp.impls.OrdUsize.min_val native rust
  simp only [exceeded]
  by_cases same : native = rust <;> by_cases fits : amount.val ≤ (core.cmp.impls.OrdUsize.min native rust).val <;>
    simp [parts_usize,same,core.bool.Bool.then_some] <;> grind

#print axioms exceeded_u64
#print axioms unscanned_u64
#print axioms exceeded_usize
#print axioms unscanned_usize

end LazyBudget
