import GapEqual

/-! Prove equality for both the fast eight-byte branch and all
fallbacks, including slices of different lengths. -/
namespace LinkPatch.Scan
open Aeneas Aeneas.Std Result

abbrev octets (s : Slice Std.U8) := s.val.map UScalar.val

private theorem array {n : Std.Usize} (a b : Std.Array Std.U8 n) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b =
      ok (a.val.map UScalar.val == b.val.map UScalar.val) := by
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  simp only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,
    Array.val_to_slice,Array.length_to_slice,ite_true] at eq ⊢
  rw [ite_eq_left (show a.length = b.length from a.property.trans b.property.symm)]
  exact eq

theorem equal (left right : Slice Std.U8) :
    GapEqual.equal_gap left right = ok (octets left == octets right) := by
  unfold GapEqual.equal_gap
  by_cases a : left.len = 8#usize <;> by_cases b : right.len = 8#usize <;>
    simp only [core.array.TryFromSharedArraySlice.try_from,a,b,↓reduceDIte,
      bind_ok,array,Array.from_val,core.slice.cmp.PartialEqSlice.eq_u8,octets]

end LinkPatch.Scan
#print axioms LinkPatch.Scan.equal
