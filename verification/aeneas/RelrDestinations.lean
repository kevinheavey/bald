import RelrReaderTags

/-! X182. Preserve both destinations of the first relocation tags,
including duplicates and large file offsets. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

theorem firstEntry (d : decode.Dynamic) (tag pos : Std.U64) (item : Dyn)
    (before after : List (Std.U64 × Dyn))
    (order : d.entries.val = before ++ (pos, item) :: after)
    (miss : ∀ e ∈ before, e.2.tag ≠ tag) (hit : item.tag = tag) :
    d.get tag = ok (some (pos, item.value)) := by
  have h : d.entries.val.find? (fun e => decide (e.2.tag = tag)) = some (pos,item) := by
    apply List.find?_eq_some_iff_append.mpr
    exact ⟨by simpa using hit, before, after, order, by simpa using miss⟩
  rw [dynamicGet, entry, h]
  rfl

def readDestination (s : Slice Std.U8) (tag : Std.U64) : Result (Option (Nat × Nat)) := do
  let result ← reopen s
  match result with
  | none => ok none
  | some im =>
    match im.parsed.dynamic with
    | none => ok none
    | some d => do
      let found ← d.get tag
      ok (found.map pair)

/-- Includes reading the original little-endian entry bytes and
finding the first dynamic segment in the original program headers. -/
theorem reopenedTag (s : Slice Std.U8) (tag : Std.U64) (small : s.val.length + 16 < 2^64)
    (ph : HeaderRoom s) (dyn : DirectoryRoom s (programs s)) :
    readDestination s tag ⦃ r =>
      r = ReaderSpec.entry (file s) (ReaderSpec.headers (file s)) tag.val ⦄ := by
  unfold readDestination
  rw [← entryEq s tag small ph dyn]
  apply WP.spec_bind (coldRead s small ph dyn)
  rintro r rfl
  cases h : directory s (programs s) <;> simp [imageFromBytes, h, dynamicGet]

#print axioms firstEntry
#print axioms reopenedTag
end Relr.Extracted.Reader
