import BaldStageOutput
import HeaderReadBytes

/-! The reference reads the headers of the file as Bald meant them. -/
open Aeneas Aeneas.Std Result
namespace HeaderRead
open FileParts HeaderRows HeaderBytes
open Relr (value)
open LinkReference (readProgram)
open bald_output_program_headers
set_option linter.unusedSimpArgs false

theorem At.of (s : Slice Std.U8) : At (BaldStage.bytesOf s) 0 s.val := by
  intro i x e
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp e
  have size : i < (BaldStage.bytesOf s).size := by simpa [BaldStage.bytesOf,ByteArray.size] using lt
  rw [Nat.zero_add]
  unfold Relr.Elf.bytes
  rw [dite_eq_left size]
  simp only [BaldStage.bytesOf,ByteArray.get,List.getElem_toArray,List.getElem_map,is]
  have := x.hBounds
  simp only [Nat.toUInt8,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-! ## Program headers -/

def program (r : Phdr) : LinkReference.Program :=
  ⟨⟨r.p_type.val,r.p_offset.val,r.p_vaddr.val,r.p_filesz.val,r.p_memsz.val⟩,r.p_flags.val,r.p_align.val,r.p_paddr.val⟩

theorem read_row {b p r} (h : At b p (phdrBytes r)) :
    (⟨Relr.Elf.header b 8 p,Relr.Elf.number b (p+4) 4,Relr.Elf.number b (p+48) 8,Relr.Elf.number b (p+24) 8⟩ : LinkReference.Program) = program r := by
  unfold phdrBytes at h
  obtain ⟨h,h8⟩ := h.append
  obtain ⟨h,h7⟩ := h.append
  obtain ⟨h,h6⟩ := h.append
  obtain ⟨h,h5⟩ := h.append
  obtain ⟨h,h4⟩ := h.append
  obtain ⟨h,h3⟩ := h.append
  obtain ⟨h1,h2⟩ := h.append
  simp only [List.length_append,little_length] at h2 h3 h4 h5 h6 h7 h8
  have w4 (x : Std.U32) : x.val < 256 ^ 4 := by scalar_tac
  have w8 (x : Std.U64) : x.val < 256 ^ 8 := by scalar_tac
  simp only [Relr.Elf.header,program,h1.number (w4 _),h2.number (w4 _),h3.number (w8 _),h4.number (w8 _),h5.number (w8 _),
    h6.number (w8 _),h7.number (w8 _),h8.number (w8 _)]

/-- The program headers that the reference finds. -/
theorem read_table {b : ByteArray} {rows : List Phdr} (h : At b 64 (rows.flatMap phdrBytes)) (place : Relr.Elf.number b 32 8 = 64) (stride : Relr.Elf.number b 54 2 = 56)
    (count : Relr.Elf.number b 56 2 = rows.length) : LinkReference.loads b = rows.map program := by
  unfold LinkReference.loads
  rw [count]
  refine List.ext_getElem (by simp) fun i a c => ?_
  have lt : i < rows.length := by simpa using a
  simp only [List.getElem_map,List.getElem_range]
  unfold readProgram
  rw [place,stride]
  have := read_row (h.row phdr_length i _ (List.getElem?_eq_getElem lt))
  rw [Nat.mul_comm] at this
  exact this

/-! ## The ELF header -/

/-- The seven bytes of the magic number, with the class, byte order and version. -/
theorem magic {b l shoff shnum h} (good : Header l shoff shnum h) (a : At b 0 h.e_ident.val) :
    Relr.Elf.number b 0 8 % 2^56 = 0x00010102464c457f := by
  rw [good.ident] at a
  have g (i : Nat) (x : Std.U8) (e : ([0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8,l.osabi,l.abi_version] ++ List.replicate 7 0#u8)[i]? = some x) :
      Relr.Elf.bytes b i = x.val := by simpa using a i x e
  have r : (List.range 8).map (fun i => Relr.Elf.bytes b (0+i)) = [0x7f,0x45,0x4c,0x46,2,1,1,l.osabi.val] := by
    simp only [List.range_succ,List.range_zero,List.nil_append,List.cons_append,List.map_cons,List.map_nil,Nat.zero_add]
    rw [g 0 _ rfl,g 1 _ rfl,g 2 _ rfl,g 3 _ rfl,g 4 _ rfl,g 5 _ rfl,g 6 _ rfl,g 7 _ rfl]
    rfl
  unfold Relr.Elf.number Relr.Store.read
  rw [r]
  simp only [value]
  omega

#print axioms read_table
#print axioms magic
end HeaderRead
