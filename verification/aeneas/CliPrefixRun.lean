import CliPrefixGuard
import CliPrefixInput

/-! Resolve an entire word without formatting or allocation. The caller
that scans operand widths treats ambiguous prefixes and absent matches
alike. It always supplies an empty iterator and unknown emulation. -/
open Aeneas Aeneas.Std Result CliText CliPrefix
open core.iter.traits.iterator IteratorStream
namespace CliAbbrev

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000

def decision (arg : Str) (xs : List Str) (em : Target) : core.result.Result (Option Str) Unit :=
  match keyFor arg xs with
  | none => .Ok none
  | some key =>
    let candidates := pass key em (CliGnu.double arg)
    select (candidates true (vocabulary xs)) (candidates false (vocabulary xs))

theorem search {I : Type} (it : Iterator I Str) (cl : core.clone.Clone I) {i j k xs}
    (input : Reads it.next i xs) (first : cl.clone i = ok j) (read : Reads it.next j xs)
    (second : cl.clone j = ok k) (again : Reads it.next k xs) (arg : Str) (em : Target) :
    gnu_name it cl arg i em = ok (decision arg xs em) := by
  unfold gnu_name decision
  rw [first, bind_ok, guard it cl read second again, bind_ok]
  cases keyFor arg xs with
  | none => rfl
  | some key =>
    have hit := resolve _ key em (CliGnu.double arg) _ _ (words it cl input)
    simp only [core.slice.Slice.iter, Iterator.map.default, gnu_name.additional,
      Iterator.chain.default, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
      starts, bind_ok]
    exact hit

def expand (arg : Str) : Option Str :=
  match decision arg [] .Unknown with
  | .Ok key => key
  | .Err () => none

theorem expansion (arg : Str) :
    scan.gnu_expansion arg = ok (expand arg) := by
  let s : core.iter.sources.empty.Empty Str := ⟨⟩
  have empty : Reads (IteratorEmpty Str).next s [] := .nil (j := s) rfl
  have copy : (core.clone.CloneEmpty Str).clone s = ok s := rfl
  have found := search _ _ empty copy empty copy empty arg .Unknown
  simp only [scan.gnu_expansion, core.iter.sources.empty.empty, bind_ok, found, expand]
  cases decision arg [] .Unknown <;> simp [core.option.OptionOption.flatten, Option.join]

end CliAbbrev
