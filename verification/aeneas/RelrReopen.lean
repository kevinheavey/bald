import RelrDecode
import RelrPublish

/-! Read back the bytes written by a successful ELF64 placement. The
incremental reader also checks each exclusive end, including padding. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open Reader History RustDecode

def sectionData (file : Slice Std.U8) (p : Placement) : Slice Std.U8 :=
  Slice.from ((file.val.drop p.offset.val).take p.bytes.val) (by
    have := file.property
    simp only [List.length_take, List.length_drop]
    omega)

private theorem publishedSize (file out : Slice Std.U8) (p : Placement)
    (eq : (Report.published, out.val.map UScalar.val) =
      predictPass .Eight (file.val.map UScalar.val) p) :
    (sectionData out p).val.length = p.bytes.val ∧ p.bytes.val % 8 = 0 := by
  unfold predictPass at eq
  dsimp only at eq
  split at eq
  · split at eq
    · rename_i room
      obtain ⟨aligned, slots, limit⟩ := room
      have len := congrArg List.length (Prod.mk.inj eq).2
      rw [List.length_append, List.length_append, byteSize, List.length_append,
        List.length_replicate, Nat.add_sub_of_le slots, Nat.mul_comm,
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)] at len
      refine ⟨?_, aligned⟩
      simp only [sectionData, Slice.from_val, List.length_map, List.length_take, List.length_drop] at *
      omega
    · cases eq
  · cases eq

/-- If a pass publishes, running the extracted replacement decoder on
that interval yields exactly the sorted distinct input sites, or None
precisely when the incremental cursor policy rejects the stream. -/
theorem decodePublished (hint : Std.U64) (file : Slice Std.U8) (p : Placement)
    (valid : Valid .Eight p) (room : peak (p.bytes.val / 8) ≤ Std.Usize.max) :
    attempt .Eight hint file p ⦃ r => r.1 = .published →
      let s := sectionData r.2.1 p
      decode.decode s ⦃ out =>
        out.map values =
          if readable none (readWords 8 false (p.bytes.val / 8) (bytes s))
          then some (canonical (p.sites.val.map UScalar.val)) else none ⦄ ⦄ := by
  have fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes .Eight).val :=
    fun x _ => Std.U64.lt_succ_max x
  apply WP.spec_mono (WP.spec_and (onePass .Eight hint file p valid)
    (readPublished .Eight hint file p valid fit))
  rintro r ⟨eq, recover⟩ success
  rw [success] at eq
  obtain ⟨size, aligned⟩ := publishedSize file r.2.1 p eq
  have sites : readWire 8 false (bytes (sectionData r.2.1 p)) =
      canonical (p.sites.val.map UScalar.val) := by
    simp only [bytes, sectionData, Slice.from_val, List.map_take, List.map_drop]
    exact recover success
  apply WP.spec_mono (decodeSpec (sectionData r.2.1 p) (by rw [size]; exact room))
  intro out spec
  rw [size, aligned, sites] at spec
  simpa only [true_and] using spec

#print axioms decodePublished
end Relr.Extracted
