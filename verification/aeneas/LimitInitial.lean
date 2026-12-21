import LimitHeap
import LimitPages

/-! An explicit initial size wins even if it fails an earlier check.
It is rounded up before computing the lower bound for the maximum. -/
open Aeneas Aeneas.Std Result limits
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

def initialErrors (b : PageBounds) (need : Std.U64) : Option Request → Errors
  | none => []
  | some n =>
    note ((bytes n).val % b.page.val ≠ 0) (.InitialAlignment b.kind) ++
    note ((bytes n).val < need.val) (.InitialTooSmall need) ++
    note (b.cli_bytes.val < (bytes n).val) (.InitialTooLarge b.cli_bytes)

def start (b : PageBounds) (need : Std.U64) (request : Option Request) :=
  up (request.elim need bytes) b.page

theorem initialCount (b : PageBounds) (need : Std.U64) (r : Option Request) :
    (initialErrors b need r).length ≤ 3 := by
  cases r <;> simp [initialErrors,note]
  split_ifs <;> simp

set_option maxHeartbeats 600000 in
theorem initial {S} (s : Sink S) (b : PageBounds) (hp : 0 < b.page.val)
    (need : Std.U64) (r : Option Request) (xs : Errors) (small : xs.length ≤ 2) :
    PageBounds.initial s.impl b need r (s.state xs) =
      ok (finish s xs (initialErrors b need r) (.Ok (start b need r))) := by
  cases r with
  | none => cases h : s.early <;> simp [PageBounds.initial,round _ _ hp,finish,h,initialErrors,start]
  | some n =>
    have emit0 (e) := s.emit xs e (by omega)
    have emit1 (e f) := s.emit (xs ++ [e]) f (by simp; omega)
    have emit2 (e f g) := s.emit (xs ++ [e,f]) g (by simp; omega)
    by_cases aligned : (bytes n).val % b.page.val = 0 <;>
      by_cases low : (bytes n).val < need.val <;>
      by_cases large : b.cli_bytes.val < (bytes n).val <;>
      cases halt : s.early <;>
      simp
        [PageBounds.initial,core.num.U64.is_multiple_of,UScalar.is_multiple_of,round _ _ hp,
          emit0,emit1,emit2,halt,CoreOpsTry.branch,propagate,aligned,low,large,start,finish,initialErrors,note]

#print axioms initialCount
#print axioms initial
end Wasm.Limits
