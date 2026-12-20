import RelrRustDecodeImageMir
import RelrRustDecodeTables
import RelrElf

/-!
Connect physical segment and directory reads to the translated reader.
The segment and dynamic region are fixed throughout a publication history.
Their positions are inputs to these routines, not assumed record contents.
-/
namespace Relr.RustImage

open FileHistory Store History Refinement MappedHistory Mapping Directory

theorem span_exact (size : Nat) (f : File) (o n : Nat) (small : size < 2^64) :
    spanMir size f o n = if o + n ≤ size then some (Store.read f o n) else none := by
  unfold spanMir
  by_cases space : o+n ≤ size
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
  · simp [space]

private theorem word (n size : Nat) (f : File) (o : Nat)
    (small : size < 2^64) (space : o + n ≤ size) :
    readAt n n size f o = some (fetch n false f o) := by
  have fit : o + n < 2^64 := by omega
  simp [readAt, fit, space, Store.read, fetch, Relr.order]

/-- A complete ELF64 program header. The two projected-away fields
(flags and alignment) are also in bounds and successfully read. -/
theorem segment_exact (b : ByteArray) (o : Nat) (size : b.size < 2^64)
    (fit : o + 56 ≤ b.size) :
    segmentMir b.size (Elf.bytes b) o = some (Elf.header b 8 o) := by
  have w := fun n p => word n b.size (Elf.bytes b) p size
  simp only [segmentMir, u32Mir, u64Mir, w 4 o (by omega), w 4 (o+4) (by omega),
    w 8 (o+8) (by omega), w 8 (o+16) (by omega), w 8 (o+32) (by omega),
    w 8 (o+40) (by omega), w 8 (o+48) (by omega), Option.bind_eq_bind,
    Option.bind_some]
  simp [Elf.header, Nat.add_assoc, Elf.number, fetch, Relr.order]

private theorem matches_eq (p : Nat) : matchesMir p = Mapping.hit p := by
  funext s
  apply Bool.eq_iff_iff.mpr
  unfold Mapping.hit
  rw [decide_eq_true_eq]
  simp [matchesMir, Mapping.limit, and_assoc]

/-- The successful first match makes the subtraction safe. The segment's
file extent proves the addition cannot wrap. Neither address ordering nor
existence of a match is needed. -/
theorem offset_exact (ss : List Segment) (size p : Nat) (ok : layoutOk ss size) :
    offsetMir ss p = some (offsetOf ss p) := by
  rw [offsetMir, matches_eq, offsetOf]
  cases h : ss.find? (Mapping.hit p) with
  | none => rfl
  | some s =>
    have selected := List.find?_some h
    have mem := List.mem_of_find?_eq_some h
    simp only [Mapping.hit, decide_eq_true_eq] at selected
    have good := List.all_eq_true.mp ok s mem
    simp only [selected.1, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at good
    have bounds := of_decide_eq_true (show well size s from good.1)
    unfold Mapping.limit at bounds selected
    have fit : s.offset + (p - s.vaddr) < 2^64 := by omega
    have same : translate s p % (Mapping.limit + 1) = s.offset + (p - s.vaddr) :=
      Nat.mod_eq_of_lt fit
    simp [selected.2.1, fit, same]

def rows (f : File) : Nat → Nat → List Row
  | _, 0 => []
  | o, n+1 =>
    let key := fetch 8 false f o
    if key = 0 then []
    else ⟨o, key, fetch 8 false f (o+8)⟩ :: rows f (o+16) n

private theorem scan (size : Nat) (f : File) (stop n o : Nat) (acc : List Row)
    (small : size + 16 < 2^64) (room : stop ≤ size)
    (count : (stop - o) / 16 = n) (bounds : o ≤ stop) :
    scanMir size f stop (n+1) o acc = some (some (acc ++ rows f o n)) := by
  induction n generalizing o acc with
  | zero =>
    rw [scanMir, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp [rows]
  | succ n ih =>
    have key := word 8 size f o (by omega) (by omega)
    have data := word 8 size f (o+8) (by omega) (by omega)
    rw [scanMir, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [u64Mir, key, data, ite_eq_left (show o + 8 < 2^64 by omega), rows]
    split
    · simp
    · rw [ih _ _ (by omega) (by omega)]
      simp

/-- Scan exactly the complete sixteen-byte records, stopping at the first
null. The final condition performs a checked addition even at EOF. -/
theorem scan_exact (z : Region) (size : Nat) (f : File)
    (small : size + 16 < 2^64) (room : z.start + z.length ≤ size) :
    scanMir size f (z.start + z.length) (z.rows+1) z.start [] =
      some (some (rows f z.start z.rows)) :=
  scan _ _ _ _ _ [] small room (by unfold Region.rows; omega) (by omega)

/-- Rust stores the start of each row. The logical slot is eight bytes
later, at its value. A repeated key never displaces the first result. -/
theorem get_exact (f : File) (o n k : Nat) :
    getMir (rows f o n) k =
      (slot f k o n).map fun pos => (pos - 8, fetch 8 false f pos) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    by_cases stop : fetch 8 false f o = 0
    · simp [rows, slot, stop, getMir]
    by_cases matchKey : fetch 8 false f o = k
    · subst k
      simp [rows, slot, stop, getMir]
    · unfold getMir at *
      simp [rows, slot, stop, matchKey, ih]

theorem image_exact (z : Region) (d : Map) (f : File)
    (ok : layoutOk d.segments d.size) (size : d.size + 16 < 2^64)
    (room : z.start + z.length ≤ d.size) :
    imageMir z d f = some (some (RustTables.raw z d f)) := by
  have get := funext (get_exact f z.start z.rows)
  have offsets : (fun p => (offsetMir d.segments p).join) = offsetOf d.segments := by
    funext p
    rw [offset_exact _ d.size _ ok]
    rfl
  have spans := funext (fun o => funext (fun n => span_exact d.size f o n (by omega)))
  rw [imageMir, ← show z.rows = z.length / 16 from rfl, scan_exact _ _ _ size room, offsets, spans]
  simp [get, RustTables.raw, Region.locate]
