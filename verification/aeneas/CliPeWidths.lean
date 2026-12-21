import CliSortedExact

/-! Exact GNU PE spellings have a zero or one word arity. For misses,
only the MinGW GNU dialect can try an abbreviation, and only when the
first larger name begins with the requested prefix. -/
open Aeneas Aeneas.Std Result CliText CliSorted

namespace CliWidths
set_option maxHeartbeats 1600000
attribute [local implicit_reducible] Str

def mingw : Driver → Bool
  | .GnuPe => true
  | _ => false

theorem pe (d : Driver) :
    Driver.Insts.CoreCmpPartialEqDriver.eq d .GnuPe = ok (mingw d) := by
  cases d <;> simp [Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
    Driver.read_discriminant, mingw]

def successor (k : Str) : Option Row :=
  PE_OPTIONS.val[index PE_NAMES PE_OPTIONS k]?

def mayExpand (k : Str) : Bool :=
  (successor k).any fun r => (bytes k).isPrefixOf (label PE_NAMES r)

variable {σ : Type} [Tables σ]

def peWidth (d : Driver) (w : Str) (next : Option Str) : Option Std.Usize :=
  match peExact (longName w) with
  | some n => some n
  | none =>
    if mingw d && mayExpand (longName w) then Tables.abbreviated w next else none

theorem peOperands (d : Driver) (w : Str) (next : Option Str) :
    scan.pe_operands d w next = ok (peWidth d w next) := by
  rw [scan.pe_operands, key, bind_ok, find peGood, result, peWidth, peExact]
  cases lookup PE_NAMES PE_OPTIONS (longName w) with
  | some bit =>
    cases bit <;> simp [core.convert.num.FromUsizeBool.from, Aeneas.Std.lift]
  | none =>
    simp only [bind_ok, pe, Option.map_none, mayExpand]
    cases mingw d with
    | false => rfl
    | true =>
      have access : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Row)
          PE_OPTIONS (position PE_NAMES PE_OPTIONS (longName w)) = ok (successor (longName w)) := by
        rfl
      simp only [↓reduceIte, access, bind_ok]
      obtain ⟨v, atRow⟩ : ∃ v, successor (longName w) = v := ⟨_, rfl⟩
      simp only [atRow]
      cases v with
      | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
      | some row =>
        have mem : row ∈ PE_OPTIONS.val := List.mem_of_getElem? atRow
        obtain ⟨v, readName, eq⟩ := read PE_NAMES row (rowOk peGood mem)
        simp [core.option.Try.branch, readName, starts, eq, scan.pe_abbreviation]
        split <;> rfl

end CliWidths
