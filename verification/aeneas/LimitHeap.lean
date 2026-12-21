import LimitReport

/-! Continue with the wrapped layout cursor even when the heap was
oversized. A bad alignment and an oversized heap yield two reports. -/
open Aeneas Aeneas.Std Result limits
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

def note (p : Prop) [Decidable p] (e : LimitError) : Errors :=
  if p then [e] else []

def heapErrors (b : PageBounds) (base h : Std.U64) : Errors :=
  let cap := core.num.U64.saturating_sub b.cli_bytes base
  note (h.val % b.page.val ≠ 0) (.HeapAlignment b.kind) ++
  note (cap.val < h.val) (.HeapTooLarge cap)

def needed (base h : Std.U64) := core.num.U64.wrapping_add base h

theorem heapCount (b : PageBounds) (base h : Std.U64) :
    (heapErrors b base h).length ≤ 2 := by
  simp [heapErrors,note]
  split_ifs <;> simp

theorem heap {S} (s : Sink S) (b : PageBounds) (base h : Std.U64) :
    PageBounds.check_heap s.impl b base h (s.state []) =
      ok (finish s [] (heapErrors b base h) (.Ok (needed base h))) := by
  by_cases aligned : h.val % b.page.val = 0 <;>
    by_cases large : (core.num.U64.saturating_sub b.cli_bytes base).val < h.val <;>
    cases halt : s.early <;>
    simp (disch := simp) [PageBounds.check_heap,core.num.U64.is_multiple_of,
      UScalar.is_multiple_of,aligned,large,lift,s.emit,halt,CoreOpsTry.branch,propagate,
      heapErrors,note,finish,needed]

#print axioms heapCount
#print axioms heap
end Wasm.Limits
