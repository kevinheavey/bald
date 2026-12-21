import LimitInitial

/-! A fixed zero-page image still follows the automatic growth rule.
A shared image has a maximum even with no explicit maximum. -/
open Aeneas Aeneas.Std Result limits
open Aeneas.Std.core.result.Result.Insts
namespace Wasm.Limits

def floorBytes (p i : Std.U64) := core.num.U64.wrapping_mul i p

def maximumErrors (b : PageBounds) (i : Std.U64) : Maximum → Errors
  | .Bytes n =>
    note ((bytes n).val % b.page.val ≠ 0) (.MaximumAlignment b.kind) ++
    note ((bytes n).val < (floorBytes b.page i).val) (.MaximumTooSmall (floorBytes b.page i)) ++
    note (b.cli_bytes.val < (bytes n).val) (.MaximumTooLarge b.cli_bytes)
  | _ => []

def bounded (shared : Bool) (i : Std.U64) : Growth :=
  if shared then .Shared i else .Bounded i

def automatic (b : PageBounds) (i : Std.U64) (shared pic : Bool) : Growth :=
  if shared then .Shared (if pic then b.max_pages else i) else .Unbounded

def growth (b : PageBounds) (i : Std.U64) (shared pic : Bool) : Maximum → Growth
  | .Bytes n => bounded shared (down (bytes n) b.page)
  | .Fixed => if i ≠ 0#u64 then bounded shared i else automatic b i shared pic
  | .Automatic => automatic b i shared pic

theorem maximumCount (b : PageBounds) (i : Std.U64) (m : Maximum) :
    (maximumErrors b i m).length ≤ 3 := by
  cases m <;> simp [maximumErrors,note]
  split_ifs <;> simp

theorem growthBounded (i : Std.U64) (shared : Bool) : Growth.bounded i shared = ok (bounded shared i) := by
  cases shared <;> simp [Growth.bounded,bounded]

set_option maxHeartbeats 700000 in
theorem growthCheck {S} (s : Sink S) (b : PageBounds) (hp : 0 < b.page.val)
    (i : Std.U64) (m : Maximum) (shared pic : Bool) (xs : Errors) (small : xs.length ≤ 5) :
    PageBounds.growth s.impl b i m shared pic (s.state xs) =
      ok (finish s xs (maximumErrors b i m) (.Ok (growth b i shared pic m))) := by
  cases m with
  | Automatic =>
    cases shared <;> cases pic <;> cases h : s.early <;>
      simp [PageBounds.growth,finish,h,maximumErrors,growth,automatic]
  | Fixed =>
    cases shared <;> cases pic <;> cases h : s.early <;> by_cases z : i = 0#u64 <;>
      simp [PageBounds.growth,finish,h,maximumErrors,growth,automatic,Growth.bounded,bounded,z]
  | Bytes n =>
    have emit0 (e) := s.emit xs e (by omega)
    have emit1 (e f) := s.emit (xs ++ [e]) f (by simp; omega)
    have emit2 (e f g) := s.emit (xs ++ [e,f]) g (by simp; omega)
    by_cases aligned : (bytes n).val % b.page.val = 0 <;>
      by_cases low : (bytes n).val < i.val * b.page.val % Std.U64.size <;>
      by_cases large : b.cli_bytes.val < (bytes n).val <;>
      cases halt : s.early <;>
      simp
        [PageBounds.growth,core.num.U64.is_multiple_of,UScalar.is_multiple_of,divide _ _ hp,
          emit0,emit1,emit2,halt,CoreOpsTry.branch,propagate,aligned,low,large,growth,finish,maximumErrors,note,
          lift,floorBytes,growthBounded]

#print axioms maximumCount
#print axioms growthCheck
end Wasm.Limits
