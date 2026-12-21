import LinkDeltaHistory

/-! Keep the chosen writer independent of the other. Only the repair
branch reads the predecessor. The caller publishes with writeNew. -/
namespace LinkDelta

def materialize {C E : Type} (prior : Option String) (initial : C) (writer : Repair C E)
    (fresh : E → Except String ByteArray) (e : E) : IO ByteArray := do
  match prior with
  | none => IO.ofExcept (fresh e)
  | some path =>
    let b ← IO.FS.readBinFile path
    let u ← IO.ofExcept (writer ⟨some b,initial⟩ e)
    IO.println s!"Repaired {b.size} -> {u.file.size} bytes with {u.patch.writes.length} stores."
    return u.file

end LinkDelta
