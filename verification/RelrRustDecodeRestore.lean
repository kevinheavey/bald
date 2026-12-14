import RelrParsedRecords
import RelrRustDecodeImage

/-!
A cold adapter from bytes to the translated table and record readers.
Only the file and its size are inputs. The loop over the header array and
the extraction of the ELF64 header positions are model glue. Segment
decoding, the PT_DYNAMIC predicate, dynamic scan, lookup, mapping, slice
checks, RELR decoding and record recovery use the generated functions.
-/
namespace Relr.RustImage

open Mapping Store Elf.Metadata

def loadHeaders (size : Nat) (f : File) : Option (List Segment) := do
  let first ← u64Mir size f 32
  let total ← u16Mir size f 56
  (List.range total).mapM fun i => segmentMir size f (first + i * 56)

def restore (size : Nat) (f : File) : Option RustTables.Image := do
  let ss ← loadHeaders size f
  let dyn ← ss.find? isDynamic
  let img ← imageMir ⟨dyn.offset, dyn.filesz⟩ ⟨ss, size, 0, 0, []⟩ f
  img

private theorem map_all {α β : Type} (xs : List α) (g : α → Option β) (h : α → β)
    (eq : ∀ x ∈ xs, g x = some (h x)) : xs.mapM g = some (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at eq
    simp [List.mapM_cons, eq.1, ih eq.2]

theorem headers_exact (b : ByteArray) (size : b.size < 2^64) (eh : 64 ≤ b.size)
    (ph : start b 8 + count b 8 * 56 ≤ b.size) :
    loadHeaders b.size (Elf.bytes b) = some (headers b 8) := by
  have off : u64Mir b.size (Elf.bytes b) 32 = some (start b 8) := by
    have small : 32 + 8 < 2^64 := by decide
    simp [u64Mir, readAt, small, show 32 + 8 ≤ b.size by omega, Elf.Metadata.start, Elf.number, Store.read]
  have num : u16Mir b.size (Elf.bytes b) 56 = some (count b 8) := by
    have small : 56 + 2 < 2^64 := by decide
    simp [u16Mir, readAt, small, show 56 + 2 ≤ b.size by omega, count, ehSize, Elf.number, Store.read]
  simp only [loadHeaders, off, num, Option.bind_eq_bind, Option.some_bind]
  apply map_all
  intro i hi
  have := List.mem_range.mp hi
  exact segment_exact b _ size (by omega)

theorem first_dynamic (ss : List Segment) (dyn : Segment)
    (unique : ss.filter isDynamic = [dyn]) : ss.find? isDynamic = some dyn := by
  induction ss with
  | nil => simp at unique
  | cons x xs ih =>
    cases h : isDynamic x
    · simp [h] at unique
      simp [h, ih unique]
    · simp [h] at unique
      rw [← unique.1]; simp [h]

theorem restore_exact {b : ByteArray} {e : Elf.Parsed} (ok : Elf.parse b = .ok e)
    (w : e.width = 8) (size : b.size + 16 < 2^64) :
    restore b.size (Elf.bytes b) = some (rawReader b e) := by
  obtain ⟨_, s⟩ := parse_sound ok
  have h := s.exactHeaders
  have ph := s.ph.2.2.2
  have eh := s.eh.1
  rw [w] at h ph eh
  have headersRead := headers_exact b (by omega) eh ph
  rw [← h] at headersRead
  let d : MappedHistory.Map := ⟨e.segments,b.size,0,0,[]⟩
  have found := first_dynamic e.segments e.dynamic s.dynamic
  have opened := image_exact (region e) d (Elf.bytes b) s.ok size s.room.2
  simp only [restore, headersRead, Option.bind_eq_bind, Option.some_bind, found]
  exact congrArg Option.join opened

theorem restored_records {b : ByteArray} {e : Elf.Parsed} {fs : List Mixed.Field}
    {anchor : Nat} {out : List Elf.Observation}
    (ok : Elf.audit b fs true true anchor = .ok (e,out))
    (w : e.width = 8) (size : b.size + 16 < 2^64) (kind : Nat) :
    (restore b.size (Elf.bytes b)).bind (fun img => RustTables.relativesMir img kind) =
      some (requested kind fs) := by
  rw [restore_exact (Elf.audit_sound ok).1 w size]
  exact signed_records ok w kind

end Relr.RustImage
