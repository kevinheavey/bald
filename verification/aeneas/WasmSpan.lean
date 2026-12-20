import OverflowMode
import WasmSearch
import WasmScale

/-! The checked calculation succeeds for every request whose ceiling
power fits in the host word. Its answer is the least multiple of the
reference quarter-step, also at an exact power of two. -/
open Aeneas Aeneas.Std Result extent
open OverflowMode
namespace Wasm.Room

theorem checked (len : Std.Usize) (fit : ceiling (wanted len.val) ≤ Std.Usize.max) :
    ∃ answer, checked_span len = ok (some answer) ∧ answer.val = span (wanted len.val) := by
  have limit := Nat.le_trans (capacity _) fit
  obtain ⟨q,div,eq⟩ := UScalar.div_spec len (y := 4#usize) (by simp)
  have quarter : q.val = len.val / 4 := by simpa using eq
  have room : len.val + q.val + 65536 ≤ Std.Usize.max := by rwa [quarter,← wanted_eq]
  obtain ⟨sum,first,add⟩ := addSize len q (by omega)
  obtain ⟨n,second,pad⟩ := addSize sum 65536#usize (by simp; omega)
  have goal : n.val = wanted len.val := by rw [wanted_eq]; simp at pad; omega
  rw [← goal] at fit
  have big : 4 < n.val := by rw [goal,wanted_eq]; omega
  obtain ⟨top,next,val⟩ := nextPower n big fit
  obtain ⟨power,half,quot⟩ := UScalar.div_spec top (y := 2#usize) (by simp)
  have pow : power.val = 2^(n.val-1).log2 := by
    rw [quot,val,ceiling,pow_succ]
    simp
  obtain ⟨x,rest,found,value⟩ := pick n power big pow fit
  refine ⟨x,?_,by rw [value,goal]⟩
  simp only [checked_span,div,first,second,lift,bind_ok,core.option.Try.branch,leftSize allowance,next,half,
    core.ops.range.RangeInclusive.new,core.iter.traits.iterator.Iterator.map.default]
  unfold search values interval candidate largeEnough at found
  simp only [found,bind_ok,uncurry]

#print axioms checked
end Wasm.Room
