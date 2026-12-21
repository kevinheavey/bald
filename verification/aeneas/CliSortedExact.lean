import CliSortedLookup
import CliSortedTables
import CliSpelling

/-! Check the two emitted name tables and use their real offsets and
bits in the arity and normalization rules. -/
open Aeneas Aeneas.Std Result CliText CliSorted CliSpelling
namespace CliWidths

attribute [local implicit_reducible] Str

def takeDash (s : Str) : Str := (undash s).getD s

def longName (s : Str) : Str := takeDash (takeDash s)

theorem key (s : Str) : scan.long_name s = ok (longName s) := by
  have defaultName (o : Option Str) (v : Str) : core.option.Option.unwrap_or o v = o.getD v := by
    cases o <;> rfl
  simp only [scan.long_name, strip, bind_ok, defaultName, Aeneas.Std.lift, longName, takeDash]

def peExact (k : Str) : Option Std.Usize :=
  (lookup PE_NAMES PE_OPTIONS k).map (fun b => if b then 1#usize else 0#usize)

theorem peLookup (k : Str) : scan.pe_arity k = ok (peExact k) := by
  rw [scan.pe_arity, find peGood k, result, peExact]
  cases lookup PE_NAMES PE_OPTIONS k with
  | none => simp [core.result.Result.ok, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some b =>
    cases b <;> simp [core.result.Result.ok, core.option.Try.branch, core.convert.num.FromUsizeBool.from,
      Aeneas.Std.lift]

theorem knownPe (k : Str) :
    (peExact k).isSome ↔ ∃ r ∈ PE_OPTIONS.val, label PE_NAMES r = bytes k := by
  simp only [peExact, Option.isSome_map, Option.isSome_iff_exists, lookup_iff peGood]
  constructor
  · rintro ⟨_, r, mem, eq, _⟩
    exact ⟨r, mem, eq⟩
  · rintro ⟨r, mem, eq⟩
    exact ⟨_, r, mem, eq, rfl⟩

end CliWidths
