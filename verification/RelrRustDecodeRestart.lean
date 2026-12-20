import RelrReaderSpec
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
  simp only [restore, read, Option.bind_eq_bind, Option.bind_some, found]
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

/-- Consume the same observable table that the independent Aeneas
reader returns. The downstream validation and edit are unchanged. -/
def resumeTable (t : ReaderSpec.Table) (d : Layout) (a cap : Nat)
    (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (prior : List Write) :
    Option Mir.Result :=
  match t with
  | .missing => none
  | .malformed => some (refuse prior .unreadable)
  | .found (addr, size) old =>
    Validate.rewriteAt addr size d a cap old gone (Validate.rowsOf 8 rs) 8 mapped prior

private theorem sameSlot (f : File) (k o n : Nat) :
    ReaderSpec.slot f k o n = Directory.slot f k o n := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    simp only [ReaderSpec.slot, Directory.slot, ih]
    rfl

private theorem findDynamic {ss : List Segment} {s : Segment}
    (found : ss.find? isDynamic = some s) :
    ss.find? (fun x => decide (x.kind = 2)) = some s := by
  have eq : (fun x : Segment => decide (x.kind = 2)) = isDynamic := by
    funext x
    by_cases h : x.kind = 2 <;> simp [isDynamic, h]
  rw [eq, found]

private theorem resume_ready {d : Dual.Layouts} {p : Dual.Plan} {f : File}
    (r : Dual.Ready d p f) (limit : d.relr.size < 2^64)
    (ss : ReaderSpec.headers f = d.relr.segments)
    (dyn : ∃ s, d.relr.segments.find? isDynamic = some s ∧ d.region = ⟨s.offset, s.filesz⟩)
    (a cap : Nat) (gone : Nat → Bool) (rs : List Record) (mapped : Nat → Bool) (prior : List Write) :
    resumeTable (ReaderSpec.table d.relr.size f) d.left a cap gone rs mapped prior =
      transaction d.left a cap (Decisions.render 8 false p.relr).image.table gone rs mapped prior := by
  obtain ⟨s, found, reg⟩ := dyn
  have first := findDynamic found
  have tagged := r.tags.left
  rw [reg] at tagged
  have key : ReaderSpec.slot f 36 s.offset (s.filesz / 16) = some d.left.addrTag :=
    (sameSlot _ _ _ _).trans tagged.1
  have len : ReaderSpec.slot f 35 s.offset (s.filesz / 16) = some d.left.sizeTag :=
    (sameSlot _ _ _ _).trans tagged.2
  obtain ⟨addr, fit⟩ := mapRange_sound (r.left rfl)
  change offsetOf d.relr.segments (ReaderSpec.field f d.left.addrTag 8) =
    some (d.left.offset (ReaderSpec.field f d.left.addrTag 8)) at addr
  change d.left.offset (ReaderSpec.field f d.left.addrTag 8) +
    ReaderSpec.field f d.left.sizeTag 8 ≤ d.relr.size at fit
  have bs : ReaderSpec.read f (d.left.offset (ReaderSpec.field f d.left.addrTag 8))
      (ReaderSpec.field f d.left.sizeTag 8) = (Decisions.render 8 false p.relr).image.table := by
    rw [← r.packed]
    simp only [reopen, Dual.disk, ite_true]
    rfl
  have valid : ∀ b ∈ (Decisions.render 8 false p.relr).image.table, b < 256 := validBytes _ _ _
  have small := (checkpoint r limit).2.2.2
  simp only [ReaderSpec.table, ss, ReaderSpec.entry, first, key, len, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, addr, ite_eq_left fit, bs, transaction, RustDecode.decode_exact _ valid small]
  cases readIncremental (Decisions.render 8 false p.relr).image.table with
  | none => rfl
  | some sites => exact Validate.file_rewrite _ _ _ _ _ sites _ _ 8 _ _

/-- The bounds and next-patch contract on a single physical file. -/
structure ReaderAfter (b : ByteArray) (d : Dual.Layouts) (p : Decisions.Plan) : Prop where
  safe : ReaderSpec.Safe b.size (Elf.bytes b)
  next : ∀ a cap gone rs mapped prior,
    resumeTable (ReaderSpec.table b.size (Elf.bytes b)) d.left a cap gone rs mapped prior =
    transaction d.left a cap (Decisions.render 8 false p).image.table gone rs mapped prior

theorem reader_after {d : Dual.Layouts} {p : Dual.Plan}
    (src : Elf.Restart.Source b e d) (r : Dual.Ready d p (Elf.bytes b))
    (small : b.size + 16 < 2^64) (eh : 64 ≤ b.size)
    (ph : start b 8 + count b 8 * 56 ≤ b.size) : ReaderAfter b d p.relr := by
  have hs : ReaderSpec.headers (Elf.bytes b) = d.relr.segments := src.headers.symm
  have dyn := first_dynamic d.relr.segments e.dynamic src.dynamic
  refine ⟨⟨small, eh, ph, ?_, ?_⟩, ?_⟩
  · rw [hs, ← src.size]
    exact src.ok
  · rw [hs, findDynamic dyn, ← src.size]
    intro x hx
    have eq : x = e.dynamic := Option.some.inj hx.symm
    rw [eq]
    exact (mapRange_sound src.mapped).2
  · intro a cap gone rs mapped prior
    rw [← src.size]
    exact resume_ready r src.small hs ⟨_, dyn, src.reg⟩ a cap gone rs mapped prior

/-- For every schedule and every next patch, the byte-only reader
contract suffices to recover the forecast transaction. -/
theorem restart_from_bytes {style : Style} {idx : Option Nat} {d : Dual.Layouts} {p : Dual.Plan}
    {xs : List Dual.Edit} {i : Nat}
    (ok : Elf.parse b = .ok e) (w : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = region e)
    (kept : Elf.Restart.Keeps b (Elf.Restart.log style idx d p xs))
    (outcome : Elf.Restart.Outcome style idx d p b xs i) :
    let result := Dual.forecast d p xs
    ∃ final : ByteArray,
      (∀ choose, Elf.Restart.restart style d.relr.fields choose i b xs = some (final, result.2)) ∧
      Dual.Result d result.1 (Elf.bytes final) ∧ ReaderAfter final d result.1.relr := by
  obtain ⟨final, same, written, _, result, _, all⟩ := outcome
  obtain ⟨_, s⟩ := parse_sound ok
  obtain ⟨off, num, _⟩ := Elf.Restart.headers_eq kept written
  have src := Elf.Restart.source s w length seg reg
  have updated := (src.updated kept same written).1
  have ph := s.ph.2.2.2
  have eh := s.eh.1
  rw [w] at ph eh
  exact ⟨final, all, result, reader_after updated result.ready (by omega)
    (by rw [same]; exact eh) (by rw [off, num, same]; exact ph)⟩

end Relr.RustImage
