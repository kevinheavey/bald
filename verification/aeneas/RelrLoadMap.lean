import RelrReaderTags

/-! X178–X181. Reparse the program headers, ask the extracted offset
lookup for a byte, then use the actual checked span for a table. Keep
the file bound distinct from certification within a single PT_LOAD. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode

def mapped (s : Slice Std.U8) (p : Std.U64) : Result (Option Std.U64) := do
  let result ← headers s
  match result with
  | some segments => Elf.offset_of ⟨segments, s⟩ p
  | none => ok none

abbrev loads (s : Slice Std.U8) := ReaderSpec.headers (file s)

/-- Overlap, a saturated virtual end and a later unrepresentable
offset are all allowed. Only the first translated byte must fit. -/
theorem firstMapping (s : Slice Std.U8) (p : Std.U64) (ph : HeaderRoom s)
    (fits : OffsetRoom (programs s) p) :
    mapped s p ⦃ r => r.map UScalar.val = Mapping.offsetOf (loads s) p.val ⦄ := by
  unfold mapped loads
  rw [← programEq s ph, mapAtEq _ p fits]
  apply WP.spec_bind (readHeaders s ph)
  rintro _ ⟨v, rfl, hv⟩
  have h : OffsetRoom v.val p := hv.symm ▸ fits
  apply WP.spec_mono (offsetOfAt ⟨v,s⟩ p h)
  intro r eq
  simpa only [fileOffset, hv] using eq

/-- The file size can describe a file larger than the prefix from
which we read the headers. The span theorem uses the actual buffer. -/
theorem roomOfLayout {s : Slice Std.U8} {size : Nat} (ph : HeaderRoom s)
    (ok : Mapping.layoutOk (loads s) size) (p : Std.U64) :
    OffsetRoom (programs s) p := by
  apply roomOfBounds
  intro x mem load
  have member : project x ∈ loads s := by
    rw [loads, ← programEq s ph]
    exact List.mem_map_of_mem mem
  have enough := List.all_eq_true.mp ok _ member
  simp [Mapping.well, project, load, Mapping.limit] at enough
  omega

theorem contiguous (s : Slice Std.U8) (ph : HeaderRoom s) (size : Nat)
    (ok : Mapping.layoutOk (loads s) size) (p : Std.U64) (n a : Nat)
    (cert : Mapping.mapRange (loads s) size p.val n = some a) :
    a + n ≤ size ∧
    (mapped s p ⦃ r => r.map UScalar.val = some a ⦄) ∧
    ∀ i < n, p.val + i < 2^64 ∧
      (mapped s (scalar (p.val + i)) ⦃ r => r.map UScalar.val = some (a+i) ⦄) := by
  obtain ⟨start, fit⟩ := Mapping.mapRange_sound cert
  refine ⟨fit, ?_, ?_⟩
  · rw [← start]
    exact firstMapping s p ph (roomOfLayout ph ok p)
  intro i hi
  obtain ⟨seg, _, well, cap, _⟩ := Mapping.mapRange_spec.mp cert
  have bounds := of_decide_eq_true well
  unfold Mapping.limit at bounds
  have bound : p.val + i < 2^64 := by omega
  have index : (scalar (p.val + i) : Std.U64).val = p.val + i :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt bound)
  have inside := Mapping.mapRange_subrange ok cert i 1 hi (by omega)
  refine ⟨bound, WP.spec_mono (firstMapping s _ ph (roomOfLayout ph ok _)) ?_⟩
  intro r hr
  rw [hr, index, (Mapping.mapRange_sound inside).1]

theorem excludesBss (s : Slice Std.U8) (ph : HeaderRoom s) (size : Nat)
    (ok : Mapping.layoutOk (loads s) size) (p : Std.U64) (seg : Mapping.Segment)
    (mem : seg ∈ loads s) (load : seg.kind = 1)
    (lo : seg.vaddr + seg.filesz ≤ p.val) (hi : p.val < seg.vaddr + seg.memsz) :
    mapped s p = Result.ok none := by
  have h := firstMapping s p ph (roomOfLayout ph ok p)
  rw [(Mapping.bss ok mem load lo hi (file s)).1] at h
  cases status : mapped s p <;> simp_all

theorem separateMappings (s : Slice Std.U8) (ph : HeaderRoom s) (size : Nat)
    (ok : Mapping.layoutOk (loads s) size) (p q : Std.U64) (n m a b : Nat)
    (left : Mapping.mapRange (loads s) size p.val n = some a)
    (right : Mapping.mapRange (loads s) size q.val m = some b)
    (apart : p.val + n ≤ q.val ∨ q.val + m ≤ p.val) :
    (mapped s p ⦃ x => x.map UScalar.val = some a ⦄) ∧
    (mapped s q ⦃ y => y.map UScalar.val = some b ⦄) ∧
    (a + n ≤ b ∨ b + m ≤ a) :=
  ⟨(contiguous s ph size ok p n a left).2.1, (contiguous s ph size ok q m b right).2.1,
    Mapping.mapRange_disjoint ok left right apart⟩

def translatedSpan (s : Slice Std.U8) (p n : Std.U64) : Result (Option (Slice Std.U8)) := do
  let result ← mapped s p
  match result with
  | some start => span s start n
  | none => ok none

/-- A certified table always fits. A file read may also succeed
past the segment end. Even an empty read needs a mapped first byte. -/
theorem fileExtent (s : Slice Std.U8) (ph : HeaderRoom s) (p n : Std.U64)
    (room : OffsetRoom (programs s) p) :
    translatedSpan s p n ⦃ r =>
      (r.isSome ↔ ∃ a, Mapping.offsetOf (loads s) p.val = some a ∧ a + n.val ≤ s.val.length) ∧
      (∀ bytes, r = some bytes → bytes.val.length = n.val ∧
        ∃ a, Mapping.offsetOf (loads s) p.val = some a ∧
          bytes.val = (s.val.drop a).take n.val) ∧
      (∀ a, Mapping.mapRange (loads s) s.val.length p.val n.val = some a → r.isSome) ⦄ := by
  unfold translatedSpan
  apply WP.spec_bind (firstMapping s p ph room)
  intro off eq
  have cert (a : Nat) (h : Mapping.mapRange (loads s) s.val.length p.val n.val = some a) :
      off.map UScalar.val = some a ∧ a + n.val ≤ s.val.length :=
    ⟨eq.trans (Mapping.mapRange_sound h).1, (Mapping.mapRange_sound h).2⟩
  rw [← eq]
  cases off with
  | none => simp at cert; simp [cert]
  | some a =>
    apply WP.spec_mono (spanSpec s a n)
    rintro r rfl
    unfold window
    split
    · rename_i h
      simp [h, List.length_take, List.length_drop]
      omega
    · rename_i h
      simp [h] at cert ⊢
      intro b hb
      obtain ⟨rfl, fits⟩ := cert b hb
      exact h fits

#print axioms firstMapping
#print axioms contiguous
#print axioms excludesBss
#print axioms separateMappings
#print axioms fileExtent
end Relr.Extracted.Reader
