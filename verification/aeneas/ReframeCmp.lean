import Reframe

open Aeneas Aeneas.Std Result reframe
namespace Wasm.Reframe

theorem before (x y : OldOffset) :
    core.cmp.PartialOrd.lt.trait_default OldOffset.Insts.CoreCmpPartialOrdOldOffset x y =
      ok (decide (x.val < y.val)) := by
  simp [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,
      OldOffset.Insts.CoreCmpPartialOrdOldOffset.partial_cmp,OldOffset.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU64.cmp,Nat.compare_eq_lt]

theorem earlier (x y : OldOffset) :
    core.cmp.PartialOrd.le.trait_default OldOffset.Insts.CoreCmpPartialOrdOldOffset x y =
      ok (decide (x.val ≤ y.val)) := by
  simp [core.cmp.PartialOrd.le.trait_default,core.cmp.PartialOrd.le.default,core.cmp.PartialOrd.le_body,
      OldOffset.Insts.CoreCmpPartialOrdOldOffset.partial_cmp,OldOffset.Insts.CoreCmpOrd.cmp,
      core.cmp.impls.OrdU64.cmp,Nat.compare_eq_lt,le_iff_lt_or_eq]

end Wasm.Reframe
