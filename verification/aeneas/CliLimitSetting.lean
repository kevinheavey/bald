import CliLimitCount
import CliLimitParts

/-! A slash or -? selects the COFF personality. A plain dash is owned
only in a COFF invocation or after COFF has already been selected.
A bad number restores the live limit of twenty and defers its error. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliSlot
namespace CliLimit
open bald_args_state
attribute [local implicit_reducible] Str
set_option maxHeartbeats 3000000

structure State where
  current : Nat
  pending : Option (CoffLimit Str)
  selected : Bool

def observe (raw : Setting) : State := ⟨raw.limit.val,raw.pending,raw.lld_link⟩

def slash (xs : Key) : Bool := [47#u8].isPrefixOf xs || [45#u8,63#u8].isPrefixOf xs

def amount (w : Str) := limit (((bytes w).drop (start (bytes w)).val).map UScalar.val)

def replace (w : Str) (old : Bool) : State :=
  let result := amount w
  ⟨result.getD 20, if result.isSome then none else some (operand w), old || slash (bytes w)⟩

def plan (w : Str) (coff old : Bool) : Option State :=
  if matchesKey (bytes w) ∧ (slash (bytes w) || coff || old) then some (replace w old) else none

private theorem mode (w : Str) :
    (do
      let b ← core.str.Str.starts_with core.str.pattern.PatternChar w '/'
      if b then ok true else core.str.Str.starts_with core.str.pattern.PatternStr w (toStr "-?")) =
    ok (slash (bytes w)) := by
  have leading : core.str.pattern.character '/' = [47#u8] := by decide +kernel
  have pair : bytes (toStr "-?") = [45#u8,63#u8] := by decide +kernel
  rw [startsChar, starts, leading, pair, bind_ok, slash]
  cases [47#u8].isPrefixOf (bytes w) <;> rfl

theorem update (w : Str) (coff old : Bool) (valid : AsciiEdges w) :
    ∃ raw, setting w coff old = ok raw ∧ raw.map observe = plan w coff old := by
  rw [setting, parse w valid]
  by_cases h : matchesKey (bytes w)
  · simp only [h, ↓reduceIte, bind_ok, core.option.Try.branch]
    rw [← Aeneas.Std.bind_assoc, mode w, bind_ok]
    obtain ⟨n,read,val⟩ := count (value w)
    have expected : amount w = n.map UScalar.val := by
      rw [val]
      simp only [amount,value,CliCount.code,bytes,Str.dropBytes,Slice.from_val]
    simp only [borrowed w valid h, bind_ok, plan, h, true_and, replace, expected]
    cases slash (bytes w) <;> cases coff <;> cases old <;> cases n <;>
      simp [read, core.option.Option.unwrap_or, lift, core.option.Option.is_none,
        core.bool.Bool.then_some, observe]
  · exact ⟨none,by simp [h,core.option.Try.branch,core.option.FromResidual.from_residual],
      by simp [plan,h]⟩

end CliLimit
