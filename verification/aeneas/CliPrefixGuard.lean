import CliSingle
import CliLongRefines
import CliGnuKnown
import CliSpelling
import CliPrefixScan

/-! Eligibility for GNU abbreviation. Only the name up to the first '='
is compared. Foreign collisions can override the ordinary spelling
reservations. Exact GNU and extra driver names remain reserved. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted
open core.iter.traits.iterator IteratorStream
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

def parsedLong (s : Str) := decide (s ∈ CliLong.entries (bytes s).length)
def parsedSingle (s : Str) := decide (s ∈ CliPrefix.Single.entries (bytes s).length)

def startsExtra (key : Str) (xs : List Str) :=
  xs.any fun x => (bytes key).isPrefixOf (bytes x)

def reserved (arg rest key : Str) (xs : List Str) : Bool :=
  let usual := (decide ((bytes key).length < 2) && decide (61#u8 ∉ bytes rest)) ||
    (parsedLong key && !startsExtra key xs) || parsedSingle key
  (bytes key).isEmpty || CliGnu.listedName key || decide (key ∈ xs) ||
    (short key && !CliGnu.double arg) || (!collision arg && usual)

def keyFor (arg : Str) (xs : List Str) : Option Str := do
  let one ← CliSpelling.undash arg
  let rest := (CliSpelling.undash one).getD one
  let key := before rest
  if reserved arg rest key xs then none else some key

variable {I : Type} (it : Iterator I Str) (cl : core.clone.Clone I)
open CliPrefix.prefix

private theorem extraName {i xs} (run : Reads it.next i xs) (k : Str) :
    ∃ j, Iterator.any.default it (closure_1.Insts.CoreOpsFunctionFnMutTupleShared1StrBool it cl) i k =
      ok (decide (k ∈ xs), j) := by
  have h : xs.any (fun w => decide (w = k)) = decide (k ∈ xs) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [← h]
  apply IteratorStream.any it _ k (fun w => decide (w = k)) _ run
  intro w
  simp only [closure_1.Insts.CoreOpsFunctionFnMutTupleShared1StrBool.call_mut,
    core.str.traits.PartialEqStr.eq, bind_ok]

private theorem longer {i xs} (run : Reads it.next i xs) (k : Str) :
    ∃ j, Iterator.any.default it (closure.Insts.CoreOpsFunctionFnMutTupleShared1StrBool it cl) i k =
      ok (startsExtra k xs, j) := by
  apply IteratorStream.any _ _ _ (fun x => (bytes k).isPrefixOf (bytes x)) _ run
  intro w
  simp only [closure.Insts.CoreOpsFunctionFnMutTupleShared1StrBool.call_mut, starts, bind_ok]

private theorem factor {p : Prop} [Decidable p] (a b : Bool) :
    (if p then ok a else ok b) = ok (if p then a else b) := by
  split <;> rfl

theorem guard {i j xs} (run : Reads it.next i xs) (copy : cl.clone i = ok j)
    (again : Reads it.next j xs) (arg : Str) :
    CliPrefix.«prefix» it cl arg i = ok (keyFor arg xs) := by
  unfold CliPrefix.«prefix» keyFor
  rw [CliSpelling.strip, bind_ok]
  cases CliSpelling.undash arg with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some one =>
    have bound (o : Option Str) : lift (core.option.Option.unwrap_or o one) = ok (o.getD one) := by
      cases o <;> rfl
    simp only [core.option.Try.branch, bind_ok, CliSpelling.strip, bound, CliPrefix.scan.before_equals,
      first_equals, Option.bind_some, Option.bind_eq_bind]
    generalize (CliSpelling.undash one).getD one = rest
    generalize before rest = k
    obtain ⟨a,ex⟩ := extraName it cl run k
    obtain ⟨b,ext⟩ := longer it cl again k
    have long : CliPrefix.parsed_long_option k = ok (parsedLong k) := CliLong.classify _
    have oneDash : CliPrefix.parsed_single_option k = ok (parsedSingle k) := CliPrefix.Single.classify _
    have exactName : CliPrefix.exact_gnu_long_option k = ok (CliGnu.listedName k) :=
      CliGnu.Names.classify _
    have dash : core.str.Str.starts_with core.str.pattern.PatternStr arg (toStr "--") =
        ok (CliGnu.double arg) := starts _ _
    have width : Slice.len k < 2#usize ↔ (bytes k).length < 2 := UScalar.lt_equiv _ _
    simp only [foreign, core.str.Str.is_empty, bind_ok,
      ex, ext, copy, long, oneDash, exactName, CliPrefix.short_with_one_dash,
      one_dash, factor, dash, core.str.Str.len, width,
      hasEquals, core.bool.Bool.then_some]
    unfold reserved
    change _ = ok (if _ then none else some k)
    cases h : collision arg <;> simp [factor] <;> grind

end CliAbbrev
