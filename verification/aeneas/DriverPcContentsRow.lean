import DriverFieldTransferControls

/-! Identify the published share by determinism of the translated PC32 row.
Both the virtual address and the section's file position can vary. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverFieldTransfer DriverFieldTransfer.Controls FieldsWritten
namespace DriverPcContents

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]
    {S : Section (σ := σ)} {look : Lookups L} {l : L} {w : Std.U64}
    {M I : Bool} {u : Slice Std.U8}

/-- The serial placements put the provider just beyond the caller. The
symbol value and job address are observations of the same writer call. -/
theorem emit (M I : Bool) (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S 2#u32 w)
    (whole : S.base = 0#usize) (next : w.val = S.job.addr.val + 8) :
    ∃ v, row.Section.row M false I look S l false src record = ok (.Ok false,l,false,v) ∧
      v.val = resultBytes := by
  have off : localOff record S.base = 3#usize := by rw [whole]; exact localIndex
  have one : delta w.val record.r_addend.val (S.job.addr.val + record.r_offset.val) = 1 := by
    rw [delta,next]
    change (↑(S.job.addr.val + 8) : Int) + (-4) - ↑(S.job.addr.val + 3) = 1
    omega
  have h := transfer M false I false src settled ordinary (r := record) decoded.1 decoded.2
    (by rw [whole]; simp [record]) (by rw [whole,UScalar.size_def]; simp [src]; scalar_tac)
    (by rw [whole]; simp [record,src]) (by simp [src]; scalar_tac)
    (by rw [one]; decide)
  dsimp only at h
  rw [off,one] at h
  obtain ⟨v,_,run,_,_,_,patch,_⟩ := h
  exact ⟨v,run,patch⟩

theorem share (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S 2#u32 w)
    (whole : S.base = 0#usize) (next : w.val = S.job.addr.val + 8)
    (ran : row.Section.row M false I look S l false src record = ok (.Ok false,l,false,u)) :
    u.val = resultBytes := by
  obtain ⟨v,run,patch⟩ := emit M I settled ordinary whole next
  have same : u = v := congrArg (fun z => z.2.2.2) (Result.ok_injective (ran.symm.trans run))
  exact (congrArg Slice.val same).trans patch

theorem word {c : SystemLink.Meaning.Case} {s : Nat} (copy : Stored c s resultBytes) :
    c.number (s+3) 4 = some 1 := by
  have part := published (k := 3) (s := src.val) (bs := Apply.little 4 1)
    copy (by rw [Apply.little_length]; decide) (by rw [Apply.little_length]; decide +kernel)
  exact stored_number part

#print axioms emit
#print axioms share
#print axioms word
end DriverPcContents
