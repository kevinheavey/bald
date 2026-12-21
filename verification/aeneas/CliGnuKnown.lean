import CliGnuCatalogue
import CliText

/-! GNU membership for collisions with other dialects uses the name
after removing every leading dash and everything from the first equals.
The arity scan itself removes at most two dashes. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted
namespace CliGnu

def undashed (s : Str) : Str :=
  Slice.from ((bytes s).dropWhile (· == 45#u8))
    ((List.dropWhile_sublist _).length_le.trans (Slice.length_ineq s))

def double (s : Str) := (bytes (toStr "--")).isPrefixOf (bytes s)

def listedName (s : Str) := decide (s ∈ Names.entries (bytes s).length)
def required (s : Str) := decide (s ∈ Required.entries (bytes s).length)
def known (s : Str) := listedName (before (undashed s))

theorem recognize (s : Str) : known_gnu_long_option s = ok (known s) := by
  obtain ⟨rest, trimmed, spec⟩ := trim s '-' 45#u8 (by decide +kernel)
  have sameWord : rest = undashed s := same.mpr (by simpa [undashed, bytes] using spec)
  have cut : scan.before_equals (undashed s) = ok (before (undashed s)) :=
    first_equals _
  rw [known_gnu_long_option, trimmed, bind_ok, sameWord, cut, bind_ok]
  exact Names.classify _

theorem member (s : Str) :
    known_gnu_long_option s = ok true ↔ ∃ n, before (undashed s) ∈ Names.entries n := by
  rw [recognize, known, listedName, ← Names.recognized, Names.classify]

end CliGnu
