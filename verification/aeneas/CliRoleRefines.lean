import CliPathRefines

/-! The first decision on a decoded parser head, before validation.
A word without an option prefix becomes an input unless skipped.
A leading slash can start a switch only in the native and COFF grammars.
Help and version can return before the path test. -/
open Aeneas Aeneas.Std Result CliText CliSlot
open bald_args_parser bald_args_parser.bald_driver_options
namespace CliPath

attribute [local implicit_reducible] Str
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def ordinary (pe : Bool) (xs : Key) : WordRole :=
  if xs.head? = some 45#u8 ∨ pe ∧ xs.head? = some 47#u8 ∧ !nested xs then .Switch else .File

def slashOptions : Driver → Bool
  | .Coff | .Native => true
  | _ => false

def information (coffOnly : Bool) : Driver → Bool
  | .Coff => true
  | .Native => coffOnly
  | _ => false

def version (w : Str) :=
  decide (foldCase (bytes w) = foldCase (bytes (toStr "--version")))

def role (d : Driver) (w : Str) (skipEmpty coffOnly : Bool) : WordRole :=
  if skipEmpty && (bytes w).isEmpty then .Skip
  else if information coffOnly d && help w then .Help
  else if information coffOnly d && version w then .Version
  else ordinary (slashOptions d) (bytes w)

theorem raw (w : Str) (pe : Bool) :
    file_or_switch w pe = ok (ordinary pe (bytes w)) := by
  rw [file_or_switch]
  cases h : Slice.val w with
  | nil => simp [core.str.Str.as_bytes, h, bytes, ordinary]
  | cons a xs =>
    simp [core.str.Str.as_bytes, h, bytes, ordinary, Slice.index_usize, absolute]
    split
    · rfl
    · change (if pe then (if nested (47#u8 :: xs) then ok WordRole.File else ok WordRole.Switch)
        else ok WordRole.File) =
        ok (if 47#u8 = 45#u8 ∨ pe ∧ 47#u8 = 47#u8 ∧ nested (47#u8 :: xs) = false
          then WordRole.Switch else WordRole.File)
      cases pe <;> cases nested (47#u8 :: xs) <;> rfl
    · rename_i dash slash
      have nd : a ≠ 45#u8 := dash
      have ns : a ≠ 47#u8 := slash
      simp [nd, ns]

theorem classify (d : Driver) (w : Str) (skipEmpty coffOnly : Bool) :
    word_role d w skipEmpty coffOnly = ok (role d w skipEmpty coffOnly) := by
  cases d <;> simp [word_role, Driver.Insts.CoreCmpPartialEqDriver.eq, Driver.read_discriminant,
    Discriminant.read_discriminant, assistance, eqFold, raw, role, information,
    slashOptions, version, core.str.Str.is_empty, bytes]
  all_goals split_ifs <;> simp_all

end CliPath
