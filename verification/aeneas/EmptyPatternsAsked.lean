import CommandAsked
import EmptyPatterns

/-! Apply the empty-list result to the settings kept by the translated GNU
parser. The unrestricted reader has no interpretation of nonempty lists. -/
namespace EmptyPatterns
open SystemLink.Stages (Settings)
variable {σ : Type} [bald_args.Foreign σ]

theorem sound (d : CommandClaim.Driver σ) {files : CoreLink.Files} {args : List String}
    {own : SystemLink.Options} {f : LinkFinish.Options} {s : Settings}
    (clean : accepts .gnu files args) (asked : Settings.Asked files args own f)
    (read : CommandAsked.read d files args = some s) : s.Patterns own := by
  unfold CommandAsked.read at read
  split at read
  · rename_i h
    cases read
    obtain ⟨_,_,_,_,_,_,eq⟩ := h.choose_spec
    rw [eq]
    exact matches_all (asked_empty clean asked) (fun _ => rfl) (fun _ => rfl)
  · cases read

/-- Keep exactly the parser's answer on the supported commands. -/
noncomputable def read (d : CommandClaim.Driver σ) (files : CoreLink.Files) (args : List String) :=
  if accepts .gnu files args then CommandAsked.read d files args else none

theorem claim (d : CommandClaim.Driver σ) : Settings.PatternClaim (read d) where
  sound files args own f s asked run := by
    unfold read at run
    split at run
    · exact sound d (by assumption) asked run
    · cases run

#print axioms sound
#print axioms claim
end EmptyPatterns
