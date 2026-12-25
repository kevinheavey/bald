import GnuDefaultOrder

/-! The places of four names in a script that lists `.comment` first and `.debug` second. -/
open Aeneas Aeneas.Std Result bald_gnu_default_order
namespace StatementOrderCases

private def word (s : String) : Slice Std.U8 :=
  let bytes := (s.toUTF8.toList.take 20).map fun b => UScalar.ofNatCore (ty := .U8) (b.toNat % 256) (Nat.mod_lt _ (by decide))
  if h : bytes.length ≤ Std.Usize.max then Slice.from bytes h else Slice.new _
private def script : List (Slice Std.U8) := [word ".comment",word ".debug"] ++ List.replicate 92 (word ".x")
private instance : Foreign Unit where
  function0 := ok (Array.make 94#usize script (by simp [script]))
private def tie (s : String) : Option Nat := match (nonalloc_tie (σ := Unit) (word s)).match with
  | .ok v => some v.val
  | _ => none

def StatementPlaces : List (Option Nat) := [tie ".comment",tie ".debug",tie ".x",tie ".other"]

end StatementOrderCases
