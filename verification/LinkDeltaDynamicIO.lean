import LinkDeltaDynamic

/-! The CLI performs the same input preparation for both commands.
Read the predecessor only for --repair. The caller uses writeNew to
publish after the selected writer and current loader checks succeed. -/
namespace LinkDelta.Dynamic

def materialize (prior : Option String) (t : Target) : IO ByteArray := do
  match prior with
  | none => IO.ofExcept t.fresh
  | some path =>
    let b ← IO.FS.readBinFile path
    let u ← IO.ofExcept (repairTarget ⟨some b,()⟩ t)
    IO.println s!"Repaired {b.size} -> {u.file.size} bytes with {u.patch.writes.length} stores."
    return u.file

end LinkDelta.Dynamic
