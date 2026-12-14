import RelrParsedRestart
import RelrRustDecodeRestore

/-!
No retained parsed state is needed to start the next RELR transaction.
Reconstruct the translated reader using the new file alone, even when
the dynamic values and all the edited words have changed. No fresh
audit of the edited output is assumed.
-/
namespace Relr.RustImage

open Store Mapping FileHistory History RustEdit Elf.Metadata

variable {b c : ByteArray} {e : Elf.Parsed} {ws : List Write}

theorem restored_after (ok : Elf.parse b = .ok e) (w : e.width = 8)
    (size : b.size + 16 < 2^64) (same : c.size = b.size)
    (kept : Elf.Restart.Keeps b ws)
    (written : Elf.bytes c = queue (Elf.bytes b) ws) :
    restore c.size (Elf.bytes c) = some (rawReader c e) := by
  obtain ⟨_, s⟩ := parse_sound ok
  obtain ⟨off,num,headers⟩ := Elf.Restart.headers_eq kept written
  have ph := s.ph.2.2.2
  have eh := s.eh.1
  have ss := s.exactHeaders
  rw [w] at ph eh ss
  have read := headers_exact c (by omega) (by rw [same]; exact eh)
    (by rw [off,num,same]; exact ph)
  rw [headers, ← ss] at read
  let d : MappedHistory.Map := ⟨e.segments,c.size,0,0,[]⟩
  have found := first_dynamic e.segments e.dynamic s.dynamic
  have opened := image_exact (region e) d (Elf.bytes c) (by
    change layoutOk e.segments c.size; rw [same]; exact s.ok) (by
    change c.size + 16 < 2^64; omega) (by
    change e.dynamic.offset + e.dynamic.filesz ≤ c.size; rw [same]; exact s.room.2)
  simp only [restore, read, Option.bind_eq_bind, Option.some_bind, found]
  exact congrArg Option.join opened

/-- After either type of history, all possible schedules return the same
bytes. Running the MIR reader against those bytes gives the same result
as the forecast on *every next patch*, including its tentative prefix
and all refusal paths. No success of the next edit is assumed. -/
theorem cold_outcome {style : Style} {idx : Option Nat} {d : Dual.Layouts} {p : Dual.Plan}
    {xs : List Dual.Edit} {i : Nat}
    (ok : Elf.parse b = .ok e) (w : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = region e)
    (kept : Elf.Restart.Keeps b (Elf.Restart.log style idx d p xs))
    (outcome : Elf.Restart.Outcome style idx d p b xs i) :
    let result := Dual.forecast d p xs
    let bytes := (Decisions.render 8 false result.1.relr).image.table
    ∃ final : ByteArray,
      (∀ choose, Elf.Restart.restart style d.relr.fields choose i b xs = some (final, result.2)) ∧
      Dual.Result d result.1 (Elf.bytes final) ∧
      restore final.size (Elf.bytes final) = some (rawReader final e) ∧
      ∀ a cap gone rs mapped prior,
        (restore final.size (Elf.bytes final)).bind
          (fun img => fileTransaction img d.left a cap gone rs mapped prior) =
        transaction d.left a cap bytes gone rs mapped prior := by
  obtain ⟨final, same, written, _, result, _, all⟩ := outcome
  have cold := restored_after ok w size same kept written
  refine ⟨final, all, result, cold, ?_⟩
  intro a cap gone rs mapped prior
  have eq : rawReader final e = RustTables.raw d.region d.relr (Elf.bytes final) := by
    simp only [rawReader, RustTables.raw, reg, seg, length, same]
  rw [cold, eq]
  exact file_exact result.ready (by omega) a cap gone rs mapped prior

end Relr.RustImage
