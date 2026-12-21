import CliGuard.Funs
import CliNamesRefines
import CliPePrefix

/-! The parser decides whether to try an abbreviation on the original
word. Later, a PE long spelling and a cluster use the current word.
The modes can be set independently, including the cross-driver flag. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted
namespace CliGuard
open CliGuard.switch CliGuard.bald_driver_options
attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000

def strict : Driver → Bool
  | .Gnu | .GnuPe => true
  | _ => false

def ordinary (pe : Bool) (w : Str) :=
  (pe || !CliGnu.double w) && decide (2 < (bytes w).length)

def preserve (w : Str) :=
  (bytes (toStr "-L")).isPrefixOf (bytes w) ||
  (names.joined w).isSome && decide (61#u8 ∉ bytes w)

def plan (s : Spellings) (d : Driver) (w : Str) :=
  if s.lld || s.ld64 then PrefixSearch.Skip
  else if ordinary s.pe w || strict d && CliAbbrev.collision w then
    if s.pe then PrefixSearch.Pe
    else if preserve w then PrefixSearch.Skip else PrefixSearch.Emulation
  else PrefixSearch.Skip

theorem prefixSearch (s : Spellings) (d : Driver) (w : Str) (valid : CliNumeric.AsciiEdges w) :
    s.search d w = ok (plan s d w) := by
  have width : Slice.len w > 2#usize ↔ 2 < (bytes w).length := UScalar.lt_equiv _ _
  simp only [Spellings.search, plan, ordinary, preserve,
    core.str.Str.len, width, starts, CliGnu.double, hasEquals,
    bald_args_spelling.gnu_prefix_collision, CliAbbrev.foreign,
    bald_args_spelling.scan.joined_emulation, CliWidths.bald_args_spelling.scan.joined_emulation,
    joined w valid, core.option.Option.is_some, bind_ok]
  simp only [decide_not]
  generalize (bytes (toStr "--")).isPrefixOf (bytes w) = double
  generalize (bytes (toStr "-L")).isPrefixOf (bytes w) = library
  generalize (names.joined w).isSome = emulation
  generalize decide (61#u8 ∈ bytes w) = equals
  generalize decide (2 < (bytes w).length) = wide
  generalize CliAbbrev.collision w = foreign
  cases s.lld <;> cases s.ld64 <;> simp
  cases s.pe <;> cases double <;> cases d <;> simp [strict] <;> grind

theorem clusters (s : Spellings) :
    s.clusters = ok (!(s.lld || s.ld64 || s.cross_driver)) := by
  cases s with | mk lld ld64 pe cross =>
    cases lld <;> cases ld64 <;> cases cross <;> rfl

def addDash (w : Str) :=
  match CliSpelling.undash w with
  | none => false
  | some rest => !([45#u8].isPrefixOf (bytes rest)) && (CliWidths.peExact (before rest)).isSome

theorem peLong (w : Str) : single_dash_pe w = ok (addDash w) := by
  have dash : core.str.pattern.character '-' = [45#u8] := by decide +kernel
  cases rest : CliSpelling.undash w with
  | none => simp [single_dash_pe, CliSpelling.strip, rest, addDash]
  | some x =>
    simp only [single_dash_pe, CliSpelling.strip, rest, bind_ok, startsChar, dash,
      bald_args_spelling.scan.before_equals, CliPrefix.scan.before_equals, first_equals,
      bald_driver_options.scan.pe_arity, CliWidths.peLookup, core.option.Option.is_some, addDash]
    cases [45#u8].isPrefixOf (bytes x) <;> simp

end CliGuard
