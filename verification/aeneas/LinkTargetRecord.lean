import LinkTargetRela
import LinkTargetPhysical

/-! Read a live relocation in the input object's own RELA table.
Use its fields directly in the translated target lookup and store. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Raw := bald_elf_replace_elf.Rela

def ReadsRela (b : ByteArray) (f : FileInfo) (sec : Section) (pos : Nat) (r : Raw) : Prop :=
  ∃ t ∈ f.sections.toList, t.kind = 4 ∧ t.link = f.table ∧ t.info = sec.index ∧
    t.stride = 24 ∧ t.size % 24 = 0 ∧ t.start + t.size ≤ b.size ∧
    ∃ (h : t.size ≤ Std.Usize.max) (off : Std.Usize), off.val % 24 = 0 ∧
      pos = t.start + off.val ∧
      bald_elf_replace_elf.Rela.impl.read (table b t h) off = ok (some r)

private theorem signedWord (x : Nat) (fits : x < 2^64) :
    (BitVec.ofNat 64 x).toInt = signed64 x := by
  rw [BitVec.toInt_eq_toNat_cond,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits,signed64,modulus]
  split_ifs <;> omega

theorem decode_code {n : Nat} {k : Kind}
    (decoded : kindOf n = .ok k) : code k = scalar n := by
  unfold kindOf at decoded
  split at decoded <;> cases decoded <;> rfl

theorem row_values {b t} {limit : t.size ≤ Std.Usize.max} {off : Std.Usize}
    (full : off.val + 24 ≤ t.size) :
    let s := table b t limit
    let pos := t.start + off.val
    let r := rowValues s off.val
    bald_elf_replace_elf.Rela.impl.read s off = ok (some r) ∧
      r.sym.val = number b (pos+12) 4 ∧ r.kind = scalar (number b (pos+8) 4) ∧
      r.offset.val = number b pos 8 ∧ r.addend.val = signed64 (number b (pos+16) 8) := by
  intro s pos r
  refine ⟨?_,?_⟩
  · rw [read_rela,ite_eq_left (by rw [table_length]; exact full)]
  have data (j n : Nat) (room : j + n ≤ 24) :
      field s (off.val+j) n = number b (pos+j) n := by
    rw [table_word (by omega),← Nat.add_assoc]
  have sym : field s (off.val+12) 4 < 2^32 := fieldBound _ _ 4
  have addr : field s off.val 8 < 2^64 := fieldBound _ _ 8
  have add : field s (off.val+16) 8 < 2^64 := fieldBound _ _ 8
  have offset := data 0 8 (by decide)
  simp only [Nat.add_zero] at offset
  rw [← data 8 4 (by decide),← data 12 4 (by decide),← data 16 8 (by decide),← offset]
  refine ⟨?_,rfl,?_,signedWord _ add⟩
  · exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt sym)
  · exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt addr)

theorem read_record {b f sec pos} (size : b.size ≤ Std.Usize.max)
    (file : readInfoAs 8 1 b = .ok f) (row : Rela b f sec pos) :
    ∃ r, ReadsRela b f sec pos r ∧ r.sym.val = number b (pos+12) 4 ∧
      r.kind = scalar (number b (pos+8) 4) ∧ r.offset.val = number b pos 8 ∧
      r.addend.val = signed64 (number b (pos+16) 8) := by
  obtain ⟨_,t,mem,kind,info,link,stride,width,i,fit,eq⟩ := row
  have extent := LinkObjects.extent file mem (.inr (.inl kind))
  have limit : t.size ≤ Std.Usize.max := by omega
  let off := Std.Usize.ofNatCore (i*24) (by scalar_tac)
  have idx : off.val = i*24 := by simp [off]
  let s := table b t limit
  obtain ⟨run,read⟩ := row_values (b := b) (limit := limit) (off := off) (by rw [idx];omega)
  have atPos : pos = t.start + off.val := by rw [idx,eq]
  rw [atPos]
  exact ⟨rowValues s off.val,⟨t,mem,kind,link,info,stride,width,extent,limit,off,by rw [idx];omega,
    rfl,run⟩,read⟩

end LinkReference.Binding
