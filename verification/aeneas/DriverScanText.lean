import DriverScanSeedsSections
import ScanHeld

/-! The section reader in the x86 scan translation. Only a nonempty
relocation table causes it to read stored bytes. The scanner itself is
unused, so all class tables and option sets give the same section. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanText
open Scan.Static bald_reloc_scan_loop bald_reloc_records bald_layout_placement
open Relr.Elf.Objects (FileInfo Section)
open DriverScanSeeds (Inputs context Direct)

variable {τ : Type} [Foreign τ] [Calls τ]

def blank : X86Section := ⟨(Std.Array.empty Std.U8).to_slice,false,false⟩

theorem empty_section (cx : FileCx (σ := τ)) (i : Std.Usize) (r : Relocations)
    (empty : count r = 0) (x : X86 (σ := τ)) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i r = ok (.Ok blank) := by
  obtain ⟨n,len,size⟩ := len_exact r
  have zero : n = 0#usize := UScalar.eq_of_val_eq (size.trans empty)
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.section,Relocations.is_empty,len,
    zero,bind_ok,decide_true,ite_true,lift,blank]

private theorem stored {d : Slice Std.U8} {h : bald_elf_abi.Shdr}
    (plain : h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 0)
    (fits : h.sh_offset.val + h.sh_size.val ≤ d.val.length) :
    ∃ y, bald_input_types.stored d h = ok y := by
  have most := d.property
  have cast {n : Std.U64} (le : n.val ≤ d.val.length) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have off := cast (n := h.sh_offset) (by omega)
  have size := cast (n := h.sh_size) (by omega)
  obtain ⟨stop,add,wraps,sum⟩ := Straight.plusSize (UScalar.cast .Usize h.sh_offset)
    (UScalar.cast .Usize h.sh_size) (by rw [off,size]; omega)
  rw [off,size] at sum
  obtain ⟨y,cut,_⟩ := Scan.Forms.cut d (UScalar.cast .Usize h.sh_offset) stop (by omega) (by omega)
  refine ⟨y,?_⟩
  unfold bald_input_types.stored
  split
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.1
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.2
  · simp only [*,lift,bind_ok,Bool.false_eq_true,ite_false]

/-- The reader outcome includes the exact bytes (or the empty sentinel)
and the flags it uses for executable and writable text. -/
theorem section_bytes {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo}
    (read : BaldStage.Reads u b f) (raw : u.file.decompressed = none)
    (cx : FileCx (σ := τ)) (obj : cx.obj = u.file) (i : Std.Usize)
    {s : Section} (here : f.sections[i.val]? = some s)
    {h : bald_elf_abi.Shdr} (at_ : u.file.sections.val[i.val]? = some h)
    (same : BaldStage.SameSection h s) (r : Relocations)
    (plain : count r ≠ 0 → s.kind ≠ 8 ∧ s.kind ≠ 0) :
    ∃ t, (∀ x : X86 (σ := τ),
      X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x cx i r = ok (.Ok t)) ∧
      (count r = 0 → t = blank) ∧
      (count r ≠ 0 → BaldStage.bytesOf t.bytes = b.extract s.start (s.start+s.size) ∧
        t.executable = (h.sh_flags &&& 4#u64 != 0#u64) ∧
        t.writable = ((h.sh_flags &&& 1#u64 != 0#u64) || cx.common.notext_words)) := by
  by_cases empty : count r = 0
  · exact ⟨blank,empty_section cx i r empty,fun _ => rfl,fun ne => absurd empty ne⟩
  have kinds := plain empty
  have mem : s ∈ f.sections.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact here)
  have fits : s.start + s.size ≤ b.size := by
    have := ((bald_input_parse.header_of read.read).2.2 s mem).2
    omega
  have len : u.file.data.val.length = b.size := by rw [← read.bytes]; simp [BaldStage.bytesOf,ByteArray.size]
  obtain ⟨y,got⟩ := stored (d := u.file.data) (h := h) (by rw [same.kind]; exact kinds)
    (by rw [same.start,same.size,len]; exact fits)
  have bytes : bald_input_types.ObjectFile.section_bytes u.file i = ok (.Ok y) := by
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr)
        u.file.sections i = ok (some h) := by simp [core.slice.Slice.get,core.slice.index.Usize.get,at_]
    simp only [bald_input_types.ObjectFile.section_bytes,raw,get,got,bind_ok]
  have head : Slice.index_usize u.file.sections i = ok h := by
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨z,run,eq⟩ := Straight.result (Slice.index_usize_spec u.file.sections i lt)
    rw [run,eq,Option.some.inj ((List.getElem?_eq_getElem lt).symm.trans at_)]
  have nonempty : Relocations.is_empty r = ok false := by
    obtain ⟨n,run,size⟩ := len_exact r
    have nz : n ≠ 0#usize := fun eq => empty (by rw [← size,eq]; rfl)
    simp [Relocations.is_empty,run,nz]
  have exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by
    simp only [bald_elf_types.SHF_EXECINSTR]; rw [Straight.shl _ _ (by decide)]; rfl
  have write : bald_elf_types.SHF_WRITE = ok 1#u64 := by
    simp only [bald_elf_types.SHF_WRITE]; rw [Straight.shl _ _ (by decide)]; rfl
  refine ⟨⟨y,_,_⟩,?_,fun eq => absurd eq empty,fun _ =>
    ⟨Scan.Reads.bytes_read read.toReadsTables raw here kinds fits bytes,rfl,rfl⟩⟩
  intro x
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.section,nonempty,obj,bytes,head,exec,write,
    lift,bind_ok,Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry.branch]
  cases h.sh_flags &&& 1#u64 != 0#u64 <;> rfl

/-- A restriction on reference rows decoded from the original bytes. -/
def Codes (b : ByteArray) (f : FileInfo) (s : Section) : Prop :=
  ∃ rs, Edited.rowsFor b f s = some rs ∧ (∀ r ∈ rs, r.code = 2 ∨ r.code = 0) ∧
    (rs ≠ [] → s.kind ≠ 8 ∧ s.kind ≠ 0)

/-- Both translated calls and the extent of the actual byte read.
This statement is independent of the section placement service. -/
def Text (p : Inputs τ) (i : Std.Usize) (b : ByteArray) (f : FileInfo) (s : Section) : Prop :=
  ∃ h r t, p.obj.sections.val[i.val]? = some h ∧ BaldStage.SameSection h s ∧
    bald_input_types.ObjectFile.relas_for p.obj i = ok (.Ok r) ∧
    (∀ x : X86 (σ := τ),
      X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context p) i r = ok (.Ok t)) ∧
    Direct r ∧ (count r = 0 → t = blank) ∧
    (count r ≠ 0 → BaldStage.bytesOf t.bytes = b.extract s.start (s.start+s.size)) ∧
    ∃ rs, Edited.rowsFor b f s = some rs ∧ count r = rs.length ∧
      ∀ k : Std.Usize, (do
        let y ← Relocations.get r k
        ok (y.map BaldStage.record)) = ok rs[k.val]?

/-- Transport even out-of-subset codes. Relocation lookup itself does
not require that the rows will be handled by the static scan. -/
theorem relocations {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo}
    (read : BaldStage.Reads u b f) (beside : Scan.Reads.Beside u)
    (i : Std.Usize) {s : Section} (here : f.sections[i.val]? = some s)
    (loaded : s.flags &&& 2 ≠ 0) (clear : s.flags &&& 0x800 = 0)
    {rs} (decoded : Edited.rowsFor b f s = some rs) :
    ∃ h r, u.file.sections.val[i.val]? = some h ∧ BaldStage.SameSection h s ∧
      bald_input_types.ObjectFile.relas_for u.file i = ok (.Ok r) ∧ count r = rs.length ∧
      ∀ k : Std.Usize, (do
        let y ← Relocations.get r k
        ok (y.map BaldStage.record)) = ok rs[k.val]? := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp here
  have len : u.file.sections.val.length = f.sections.size := by rw [read.sections.length_eq,Array.length_toList]
  have small : i.val < u.file.sections.val.length := by omega
  have at_ := List.getElem?_eq_getElem small
  have same : BaldStage.SameSection u.file.sections.val[i.val] s := by
    simpa [eq] using (List.forall₂_iff_get.mp read.sections).2 i.val small (by simpa using lt)
  obtain ⟨r,relas,counted,each⟩ := beside i _ at_ (by rw [same.flags]; exact loaded)
  have mem : s ∈ f.sections.toList := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact here)
  have rows := read.relocations s mem loaded clear rs decoded
  rw [(Edited.read_shape read.read).1 _ _ here] at rows
  refine ⟨_,r,at_,same,relas,by rw [← rows,List.length_map,counted],?_⟩
  intro k
  rw [← rows,List.getElem?_map]
  by_cases lt : k.val < count r
  · obtain ⟨y,get,_⟩ := Scan.Static.read r k lt
    simp only [get,each k y get,bind_ok]
  · have none_ := List.getElem?_eq_none (show (u.rows i.val).length ≤ k.val by omega)
    simp only [past r k lt,none_,bind_ok]

theorem text_of (p : Inputs τ) {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo}
    (read : BaldStage.Reads u b f) (beside : Scan.Reads.Beside u)
    (raw : u.file.decompressed = none) (obj : p.obj = u.file)
    (i : Std.Usize) {s : Section} (here : f.sections[i.val]? = some s)
    (loaded : s.flags &&& 2 ≠ 0) (clear : s.flags &&& 0x800 = 0)
    (codes : Codes b f s) : Text p i b f s := by
  obtain ⟨rs,decoded,pc,stored⟩ := codes
  obtain ⟨h,r,at_,same,relas,len,each⟩ := relocations read beside i here loaded clear decoded
  obtain ⟨t,run,empty,full⟩ := section_bytes read raw (context p) obj i here at_ same r (by
    intro ne
    exact stored fun nil => ne (by rw [len,nil]; rfl))
  refine ⟨h,r,t,by rw [obj]; exact at_,same,by rw [obj]; exact relas,run,?_,empty,
    fun ne => (full ne).1,rs,decoded,len,each⟩
  intro k y found
  have atRow := each k
  simp only [found,bind_ok,Option.map_some] at atRow
  exact pc (BaldStage.record y) (List.mem_of_getElem? (i := k.val) (by simpa using atRow.symm))

/-- The placement worker supplies only the mapping and output flags. -/
theorem reads {p : Inputs τ} {i : Std.Usize} {b f s} (text : Text p i b f s)
    {place index flags} (placed : ScanTargets.get p.places i = ok (some place))
    (ordinary : place ≠ 1#u32) (output : PlacementTarget.output_index place = ok index)
    (mapped : p.common.section_flags.val[index.val]? = some flags) :
    DriverScanSeeds.Reads p i := by
  obtain ⟨h,r,t,at_,_,relas,run,direct,_⟩ := text
  exact ⟨place,placed,fun _ _ => ⟨ordinary,index,flags,h,output,mapped,at_,
    fun _ => ⟨r,t,relas,run,direct⟩⟩⟩

/-- Reuse the same witnesses for every scanner. The generated section
method inspects the file and the section index but never inspects self. -/
theorem held {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo}
    (read : BaldStage.Reads u b f) (beside : Scan.Reads.Beside u)
    (raw : u.file.decompressed = none)
    (extended : ∀ (n : Nat) y s, u.file.symbols.val[n]? = some y → f.symbols[n]? = some s →
      y.st_shndx.val = 0xffff → s.sect ≠ 0)
    (few : ∀ i < f.sections.size, (u.rows i).length < 2^32) (room : b.size + 32 ≤ Std.Usize.max)
    (p : Inputs τ) (obj : p.obj = u.file) :
    ∃ rows text, (∀ x : X86 (σ := τ), Held x (context p) rows text b f) ∧
      ∀ n, count (rows n) = Scan.Reads.loads u f n := by
  let first : X86 (σ := τ) := ⟨p.places,p.options,Array.repeat 256#usize 0#u8⟩
  obtain ⟨rows,text,one,many⟩ :=
    Scan.Reads.held_of read beside raw extended few room first (context p) obj
  exact ⟨rows,text,fun _ => ⟨one.sections,one.symbols⟩,many⟩

#print axioms held
#print axioms empty_section
#print axioms section_bytes
#print axioms relocations
#print axioms text_of
#print axioms reads
end LinkReference.Equivalence.DriverScanText
