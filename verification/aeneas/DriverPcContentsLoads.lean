import DriverPcContents

/-! Split the two file-backed ranges at the serial contribution offsets.
All bytes are observed on the same opened file, at the reader's offsets. -/
open Aeneas Aeneas.Std SystemLink.Meaning FieldsWritten
open LinkReference.Equivalence DriverPositiveExample DriverFieldTransfer.Controls
namespace DriverPcContents

private theorem subrange {v : SystemLink.View} {flags a n : Nat}
    (ok : v.allows flags a n = true) (k len : Nat) (fits : k+len ≤ n) :
    v.allows flags (a+k) len = true := by
  obtain ⟨⟨seg,bits,align⟩,mem,access⟩ := List.any_eq_true.mp ok
  refine List.any_eq_true.mpr ⟨(seg,bits,align),mem,?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at access ⊢
  exact ⟨⟨access.1.1,by omega⟩,by omega⟩

/-- The file position of the share comes from the job. The two PT_LOAD
mappings need not use a common virtual-to-file delta. -/
theorem ranges {w : SystemLink.Meaning.Places} {f : File} {s d p q : Nat}
    (left : w.base[(0,1)]? = some s) (right : w.base[(1,1)]? = some (s+8))
    (first : w.base[(0,3)]? = some d) (second : w.base[(1,2)]? = some (d+1))
    (small : s+8 < 2^64) (rx : f.view.allows 5 s 9 = true) (rw : f.view.allows 6 d 2 = true)
    (text : f.view.offset f.bytes s 9 = some p) (data : f.view.offset f.bytes d 2 = some q)
    (ret : Relr.Elf.bytes f.bytes (p+8) = 195)
    (a : Relr.Elf.bytes f.bytes q = 5) (b : Relr.Elf.bytes f.bytes (q+1) = 6) :
    Image w f s d (d+1) ∧ (audit w f).near s 8 = some p := by
  let cut {s n p : Nat} (h : f.view.offset f.bytes s n = some p) :=
    Relr.Mapping.mapRange_subrange f.read.layout h
  exact ⟨⟨left,right,first,second,small,subrange rx 0 8 (by decide),
    ⟨subrange rx 8 1 (by decide),p+8,cut text 8 1 (by decide) (by decide),ret⟩,
    ⟨subrange rw 0 1 (by decide),q,cut data 0 1 (by decide) (by decide),a⟩,
    ⟨subrange rw 1 1 (by decide),q+1,cut data 1 1 (by decide) (by decide),b⟩⟩,
    cut text 0 8 (by decide) (by decide)⟩

open bald_output_apply_x86_64_section Aeneas.Std.Result in
theorem fromLoads {σ L : Type} [Foreign σ] [ForeignCalls σ]
    {S : bald_output_apply_x86_64_section.Section (σ := σ)} {look : Lookups L} {l : L}
    {target : Std.U64} {M I : Bool} {u : Slice Std.U8}
    {w : SystemLink.Meaning.Places} {f : File} {b : ByteArray} {a d q : Nat}
    (headers : Headers w f b a)
    (left : w.base[(0,1)]? = some S.job.addr.val) (right : w.base[(1,1)]? = some target.val)
    (first : w.base[(0,3)]? = some d) (second : w.base[(1,2)]? = some (d+1))
    (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S 2#u32 target)
    (whole : S.base = 0#usize) (next : target.val = S.job.addr.val + 8)
    (ran : row.Section.row M false I look S l false src record = ok (.Ok false,l,false,u))
    (rx : f.view.allows 5 S.job.addr.val 9 = true) (rw : f.view.allows 6 d 2 = true)
    (text : f.view.offset b S.job.addr.val 9 = some S.job.output.start.val)
    (data : f.view.offset b d 2 = some q)
    (copy : ∀ i (lt : i < u.val.length), Relr.Elf.bytes b (S.job.output.start.val+i) = u.val[i].val)
    (ret : Relr.Elf.bytes b (S.job.output.start.val+8) = 195)
    (x : Relr.Elf.bytes b q = 5) (y : Relr.Elf.bytes b (q+1) = 6) :
    DriverOwesJoin.Contents ⟨PC.program.grown [],w,f⟩ := by
  have bytes := File.open_bytes headers.read
  rw [← bytes] at text data copy ret x y
  rw [next] at right
  have small : S.job.addr.val + 8 < 2^64 := by rw [← next]; exact target.hBounds
  obtain ⟨image,near⟩ := ranges left right first second small rx rw text data ret x y
  have len : u.val.length = 8 := by rw [share settled ordinary whole next ran]; rfl
  exact (written headers image settled ordinary whole next ran
    ⟨S.job.output.start.val,by rw [len]; exact near,copy⟩).1

#print axioms ranges
#print axioms fromLoads
end DriverPcContents
