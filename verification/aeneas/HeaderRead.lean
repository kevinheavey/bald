import BaldStageOutput
import HeaderBytes

/-! The reference reads the headers of the file as Bald meant them. -/
open Aeneas Aeneas.Std Result
namespace HeaderRead
open FileParts HeaderRows HeaderBytes
open Relr (value)
open LinkReference (readProgram)
open bald_output_program_headers
set_option linter.unusedSimpArgs false

/-- The file has these bytes here. -/
def At (b : ByteArray) (p : Nat) (xs : List Std.U8) : Prop := ∀ i x, xs[i]? = some x → Relr.Elf.bytes b (p+i) = x.val

theorem At.append {b p xs ys} (h : At b p (xs ++ ys)) : At b p xs ∧ At b (p + xs.length) ys := by
  refine ⟨fun i x e => h i x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp e).1]; exact e),fun i x e => ?_⟩
  rw [Nat.add_assoc]
  exact h _ x (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact e)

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

theorem digits (n k : Nat) : value ((List.range n).map fun i => k / 256 ^ i % 256) = k % 256 ^ n := by
  induction n generalizing k with
  | zero => simp [value,Nat.mod_one]
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,value]
    have e : ((fun i => k / 256 ^ i % 256) ∘ Nat.succ) = fun i => k / 256 / 256 ^ i % 256 := by
      funext i
      simp only [Function.comp,Nat.pow_succ',Nat.div_div_eq_div_mul]
    rw [e,ih,Nat.pow_succ',Nat.mod_mul]
    simp

theorem At.number {b p n k} (h : At b p (little n k)) (fit : k < 256 ^ n) : Relr.Elf.number b p n = k := by
  unfold Relr.Elf.number Relr.Store.read
  rw [show (List.range n).map (fun i => Relr.Elf.bytes b (p+i)) = (List.range n).map fun i => k / 256 ^ i % 256 from ?_,digits,Nat.mod_eq_of_lt fit]
  refine List.map_congr_left fun i m => ?_
  have lt := List.mem_range.mp m
  rw [h i ⟨BitVec.ofNat 8 (k / 256 ^ i)⟩ (by simp [little,lt])]
  simp [UScalar.val]

theorem At.row {α} {b p} {f : α → List Std.U8} {n : Nat} (size : ∀ x, (f x).length = n) {xs : List α}
    (h : At b p (xs.flatMap f)) (i : Nat) (x : α) (e : xs[i]? = some x) : At b (p + n * i) (f x) := by
  induction xs generalizing p i with
  | nil => cases e
  | cons y ys ih =>
    rw [List.flatMap_cons] at h
    cases i with
    | zero => cases e; exact h.append.1
    | succ i =>
      have := ih h.append.2 i e
      rwa [size,show p + n + n * i = p + n * (i+1) by rw [Nat.mul_succ]; omega] at this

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

structure Read (b : ByteArray) (h : bald_elf_abi.Ehdr) : Prop where
  kind : Relr.Elf.number b 16 2 = h.e_type.val
  machine : Relr.Elf.number b 18 2 = h.e_machine.val
  version : Relr.Elf.number b 20 4 = h.e_version.val
  entry : Relr.Elf.number b 24 8 = h.e_entry.val
  phoff : Relr.Elf.number b 32 8 = h.e_phoff.val
  shoff : Relr.Elf.number b 40 8 = h.e_shoff.val
  ehsize : Relr.Elf.number b 52 2 = h.e_ehsize.val
  phentsize : Relr.Elf.number b 54 2 = h.e_phentsize.val
  phnum : Relr.Elf.number b 56 2 = h.e_phnum.val
  shentsize : Relr.Elf.number b 58 2 = h.e_shentsize.val
  shnum : Relr.Elf.number b 60 2 = h.e_shnum.val
  shstrndx : Relr.Elf.number b 62 2 = h.e_shstrndx.val

theorem read_header {b h} (a : At b 0 (ehdrBytes h)) : At b 0 h.e_ident.val ∧ Read b h := by
  unfold ehdrBytes at a
  obtain ⟨a,h14⟩ := a.append
  obtain ⟨a,h13⟩ := a.append
  obtain ⟨a,h12⟩ := a.append
  obtain ⟨a,h11⟩ := a.append
  obtain ⟨a,h10⟩ := a.append
  obtain ⟨a,h9⟩ := a.append
  obtain ⟨a,h8⟩ := a.append
  obtain ⟨a,h7⟩ := a.append
  obtain ⟨a,h6⟩ := a.append
  obtain ⟨a,h5⟩ := a.append
  obtain ⟨a,h4⟩ := a.append
  obtain ⟨a,h3⟩ := a.append
  obtain ⟨a,h2⟩ := a.append
  have six : h.e_ident.val.length = 16 := by simp
  simp only [List.length_append,little_length,six] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  have w2 (x : Std.U16) : x.val < 256 ^ 2 := by scalar_tac
  have w4 (x : Std.U32) : x.val < 256 ^ 4 := by scalar_tac
  have w8 (x : Std.U64) : x.val < 256 ^ 8 := by scalar_tac
  exact ⟨a,h2.number (w2 _),h3.number (w2 _),h4.number (w4 _),h5.number (w8 _),h6.number (w8 _),h7.number (w8 _),
    h9.number (w2 _),h10.number (w2 _),h11.number (w2 _),h12.number (w2 _),h13.number (w2 _),h14.number (w2 _)⟩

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
#print axioms read_header
#print axioms magic
end HeaderRead
