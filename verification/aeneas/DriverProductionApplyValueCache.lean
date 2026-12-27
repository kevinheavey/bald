import MergeLookup
import ApplyImage

/-! The row loop takes a Lookups dictionary. Its merges method delegates
through MergeState to Cache.cached_symbol. Keep the other methods and
the rest of the job state arbitrary. -/
open Aeneas Aeneas.Std Result bald_output_apply_merge
open bald_output_apply_x86_64_section (Lookups)
namespace DriverProductionApplyValue

variable {μ : Type} [Foreign μ] {P : Bool} {L : Type}

def viaCache (look : Lookups L) (cache : L → Cache (σ := μ) P) : Lookups L :=
  { look with merges := fun l => Cache.cached_symbol (cache l) }

theorem miss {c : Cache (σ := μ) P} {i : Std.Usize} (ne : c.last_sym ≠ i) :
    Cache.cached_symbol c i = ok false := by
  cases P <;> simp [Cache.cached_symbol,CachedSymbol.is,ne]

theorem validIndex {i : Std.Usize} (lt : i.val < Std.Usize.max) :
    i ≠ CachedSymbol.EMPTY := by
  intro eq
  simp [eq,CachedSymbol.EMPTY] at lt

theorem fresh {c : Cache (σ := μ) P} (new : Cache.new P = ok c)
    {i : Std.Usize} (lt : i.val < Std.Usize.max) :
    Cache.cached_symbol c i = ok false := by
  simp only [Cache.new,ok.injEq] at new
  subst c
  exact miss (Ne.symm (validIndex lt))

/-- Even a warm prepared cache cannot remember this index. With global
resolution enabled, Cache.enter sends globals to global_section_value
without installing them in last_sym. -/
theorem globalMiss [Calls μ] {c : Cache (σ := μ) P} {job obj layout}
    (honest : MergeLookup.Honest c job obj layout)
    (enabled : layout.resolution ≠ none) {i : Std.Usize}
    (lo : obj.first_global.val ≤ i.val) (lt : i.val < Std.Usize.max) :
    Cache.cached_symbol c i = ok false := by
  apply miss
  intro hit
  have own := (honest.symbol (hit ▸ validIndex lt)).2.2
  rw [hit] at own
  exact own.elim (Nat.not_lt_of_ge lo) enabled

#print axioms fresh
#print axioms globalMiss

end DriverProductionApplyValue
