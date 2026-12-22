import LinkDefiningId

/-! The static SIZE dispatch reads the input section header before
checking the local/global split. Project the complete ELF64 section
headers with their original section indices and allocation flags. -/
open Aeneas Aeneas.Std Result LinkObjects Relr.Extracted.Reader
open Relr.Elf Relr.Elf.Objects
namespace LinkReference.Defining
set_option maxHeartbeats 3000000

def header (b : ByteArray) (sec : Section) : Direct.bald_elf_abi.Shdr :=
  let off := number b 40 8 + sec.index*64
  ⟨scalar (number b off 4),scalar sec.kind,scalar sec.flags,scalar (number b (off+16) 8),
   scalar sec.start,scalar sec.size,scalar sec.link,scalar sec.info,
   scalar (number b (off+48) 8),scalar sec.stride⟩

def headers (b : ByteArray) (f : FileInfo) : Slice Direct.bald_elf_abi.Shdr :=
  .from ((f.sections.toList.take 0xffffffff).map (header b)) (by
    simp only [List.length_map,List.length_take]
    exact Nat.le_trans (Nat.min_le_left ..) (by scalar_tac))

theorem at_section {b : ByteArray} {f : FileInfo} {sec : Section}
    (read : readInfoAs 8 1 b = .ok f) (mem : sec ∈ f.sections.toList) :
    (Keys.narrow sec.index).val = sec.index ∧
    (headers b f).val[sec.index]? = some (header b sec) ∧
    (header b sec).sh_flags = scalar (number b (number b 40 8 + sec.index*64 + 8) 8) := by
  obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at pos
  have info := tables read
  have row := info.2.2.1 i sec pos
  have small := Nat.lt_trans (Array.getElem?_eq_some_iff.mp pos).choose info.2.1
  have eq := row.2.1
  refine ⟨Keys.narrow_val (by omega),?_,?_⟩
  · have len : f.sections.toList.length ≤ 0xffffffff := by
      simpa using (show f.sections.size ≤ 0xffffffff by have := info.2.1; omega)
    simp [headers,eq,List.take_of_length_le len,pos]
  · simp only [header,row.2.2.2.1,eq]

end LinkReference.Defining
