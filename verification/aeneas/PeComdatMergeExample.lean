import PeComdatMerge
import PeComdatExample

/-! Three pairs of copies for the theorem about them: a larger one wins, a smaller one doesn't, and with equal contents the first one stays. -/
open Aeneas Aeneas.Std Result bald_pe_comdat_select PeComdatCases RunForward
namespace PeComdatRust
set_option linter.unusedSimpArgs false

def spelt (s : Slice Std.U8) : ByteArray := ⟨(s.val.map fun b => UInt8.ofNat b.val).toArray⟩

theorem object_index {n : Nat} (h : n < 2^32) : bald_pe_write_types.ObjectId.index (number n) = ok (UScalar.ofNatCore (ty := .Usize) n (below_two (by omega))) := number_index h

/-- The second copy is larger, and wins with the rule `largest`. -/
theorem larger : merge_comdat (copy 0 .Any) (copy 1 .Largest) (few [holds 16 1, holds 24 2]) (few [leads .Any, leads .Largest]) false false =
    ok (.Ok (), copy 1 .Largest) := by
  unfold merge_comdat
  forward [copy, few, holds, leads, object, calls, number_index, object_index, same_rule, other_rule]
  exact ite_eq_left (by decide)

/-- Both have the same contents, and the first one stays. -/
theorem equal : merge_comdat (copy 0 .ExactMatch) (copy 1 .ExactMatch) (few [holds 16 1, holds 16 1]) (few [leads .ExactMatch, leads .ExactMatch]) false false =
    ok (.Ok (), copy 0 .ExactMatch) := by
  unfold merge_comdat
  forward [copy, few, holds, leads, object, calls, number_index, object_index, same_rule, other_rule, other_text]

theorem number_val {n : Nat} (h : n < 2^32) : (UScalar.val (ty := .U32) (number n)) = n := Nat.mod_eq_of_lt h

/-- What Bald finds in an object of these. No length is noted for its section. -/
theorem held {size content : Nat} (small : size < 2^32) {hs h} (heads : bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref
    (holds size content).sections = ok hs) (there : hs.val[0]? = some h) (n : Std.Usize) : h.size_of_raw_data.val = size ∧
      (∀ b, bald_coff.CoffObject.section_data (holds size content) h = ok b → spelt b = ⟨#[UInt8.ofNat (content % 2^32 % 2^8)]⟩) ∧
        ∀ l, noted (holds size content) n = ok (some l) → l.val = 0 := by
  cases ok_injective heads
  simp [holds, few] at there
  subst there
  refine ⟨number_val small, fun b run => ?_, fun l run => ?_⟩
  · cases ok_injective run
    simp only [spelt, Slice.from_val]
    rfl
  · obtain ⟨_, no, _⟩ := PartialLoop.bound run
    have : (fail .panic : Result (core.iter.adapters.map.Map (core.ops.range.Range Std.Usize) (bald_coff_index.symbols.Symbols.iter.closure (σ := Unit)))) = ok _ := no
    simp at this

theorem copied {a b c d : Nat} (small : a < 2^32 ∧ c < 2^32) (r : bald_pe_comdat.LeaderSelection) :
    Copied (few [holds a b, holds c d]) spelt (copy 0 r).input ⟨#[UInt8.ofNat (b % 2^32 % 2^8)]⟩ a 0 ∧
      Copied (few [holds a b, holds c d]) spelt (copy 1 r).input ⟨#[UInt8.ofNat (d % 2^32 % 2^8)]⟩ c 0 := by
  refine ⟨⟨fun i n o hs h oi si at_ heads there => ?_⟩, ⟨fun i n o hs h oi si at_ heads there => ?_⟩⟩
  all_goals
    cases ok_injective ((object_index (by omega)).symm.trans oi)
    cases ok_injective ((number_index (n := 0) (by omega)).symm.trans si)
    simp [few] at at_ there
    subst at_
  · exact held small.1 heads there _
  · exact held small.2 heads there _

/-- **The examples for `merge_ok`**: the Lean linker takes the larger copy too, and the first one of two that are equal. -/
theorem compared : (∃ a b, Stays .single "shared" (copy 0 .Any) (copy 1 .Largest) (copy 1 .Largest) a b 16 24 0 0) ∧
    ∃ a, Stays .single "shared" (copy 0 .ExactMatch) (copy 1 .ExactMatch) (copy 0 .ExactMatch) a a 16 16 0 0 :=
  ⟨⟨_, _, merge_ok (by simp) (by simp) _ (copied (b := 1) (d := 2) (by omega) .Any).1 (copied (by omega) .Largest).2 (by simp [copy]) (by simp [copy]) larger⟩,
    _, merge_ok (by simp) (by simp) _ (copied (b := 1) (d := 1) (by omega) .ExactMatch).1 (copied (by omega) .ExactMatch).2 (by simp [copy]) (by simp [copy]) equal⟩
#print axioms compared

end PeComdatRust
