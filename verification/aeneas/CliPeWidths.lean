import CliPePrefix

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

def peWidth (d : Driver) (w : Str) : Option Std.Usize :=
  match peExact (longName w) with
  | some n => some n
  | none =>
    if mingw d && mayExpand (longName w) then peAlias w else none

theorem peOperands (d : Driver) (w : Str) :
    scan.pe_operands d w = ok (peWidth d w) := by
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
        have entry : scan.pe_long_options = ok peStart := by
          simp [scan.pe_long_options, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.map.default, peStart]
        simp only [core.option.Try.branch, bind_ok, readName, starts, eq, entry, expanded, peAlias, Option.any, Bool.true_and]
        cases pref : (bytes (longName w)).isPrefixOf (label PE_NAMES row) with
        | false => rfl
        | true =>
          rcases peSelection w with _ | ⟨full,n⟩
          · simp [core.option.FromResidual.from_residual]
          · simp only [↓reduceIte, bind_ok, peLookup, Aeneas.Std.lift]
            cases eq : peExact full <;> simp [eq, core.option.Option.unwrap_or]

end CliWidths
