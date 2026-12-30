import LayoutHeaders
import HeaderReadBytes
import SystemLinkOpened

/-! The claim's reader finds Bald's headers in the file, for every kind of output: `accepted` in SystemLinkOpened asks for this. -/
open Aeneas Aeneas.Std Result
namespace OpenedHeaders
open bald_output_program_headers FileParts HeaderRows HeaderBytes HeaderKinds LayoutHeaders
open HeaderRead (At Read read_header)
open SystemLink (View Machine)
set_option linter.unusedSimpArgs false

/-- One row of the table. -/
theorem read_row {b p r} (h : At b p (phdrBytes r)) : Machine.x86.format.readProgram b p =
    ⟨r.p_type.val,r.p_flags.val,r.p_offset.val,r.p_vaddr.val,r.p_paddr.val,r.p_filesz.val,r.p_memsz.val,r.p_align.val⟩ := by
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
  change (⟨Relr.Elf.number b p 4,Relr.Elf.number b (p+4) 4,Relr.Elf.number b (p+8) 8,Relr.Elf.number b (p+16) 8,Relr.Elf.number b (p+24) 8,
    Relr.Elf.number b (p+32) 8,Relr.Elf.number b (p+40) 8,Relr.Elf.number b (p+48) 8⟩ : Relr.Elf.Format.Program) = _
  rw [h1.number (w4 _),h2.number (w4 _),h3.number (w8 _),h4.number (w8 _),h5.number (w8 _),h6.number (w8 _),h7.number (w8 _),h8.number (w8 _)]

/-- The start of a file from Bald. -/
structure Start (b : ByteArray) (h : bald_elf_abi.Ehdr) (rows : List Phdr) : Prop where
  bytes : At b 0 (ehdrBytes h ++ rows.flatMap phdrBytes)
  room : 64+56*rows.length ≤ b.size
  ident : h.e_ident.val.take 7 = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8]
  machine : h.e_machine.val = 62
  phoff : h.e_phoff.val = 64
  stride : h.e_phentsize.val = 56
  count : h.e_phnum.val = rows.length

/-- **The reader finds these rows.** -/
theorem found {b h rows} (s : Start b h rows) :
    (b.size ≥ 64 ∧ (∀ i < 7, Relr.Elf.bytes b i = [0x7f,0x45,0x4c,0x46,2,1,1][i]!) ∧ Relr.Elf.number b 18 2 = 62 ∧ Relr.Elf.number b 54 2 = 56) ∧
    Relr.Elf.number b 32 8+56*Relr.Elf.number b 56 2 ≤ b.size ∧
    ((View.programs b).map fun h => (View.mapped h,h.flags,h.align)) = rows.map shown := by
  obtain ⟨first,table⟩ := s.bytes.append
  obtain ⟨id_,read⟩ := read_header first
  rw [ehdr_length,Nat.zero_add] at table
  have count := read.phnum.trans s.count
  have place := read.phoff.trans s.phoff
  refine ⟨⟨by have := s.room; omega,fun i lt => ?_,read.machine.trans s.machine,read.phentsize.trans s.stride⟩,by rw [place,count]; exact s.room,?_⟩
  · have at_ : h.e_ident.val[i]? = [0x7f#u8,0x45#u8,0x4c#u8,0x46#u8,2#u8,1#u8,1#u8][i]? := by rw [← s.ident,List.getElem?_take]; simp [lt]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simpa using id_ _ _ at_
  · unfold View.programs
    rw [count,place]
    refine List.ext_getElem (by simp) fun i a c => ?_
    have lt : i < rows.length := by simpa using a
    simp only [List.getElem_map,List.getElem_range]
    rw [read_row (table.row phdr_length i _ (List.getElem?_eq_getElem lt))]
    rfl

#print axioms found
end OpenedHeaders
