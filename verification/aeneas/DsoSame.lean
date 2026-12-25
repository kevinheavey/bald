import DsoHeaders
import DsoReference
import SystemLinkTabulated

/-! Bald and the reference read the same headers and the same symbols from a library. -/
open Aeneas Aeneas.Std Result LinkBytes
namespace bald_dynamic
open Stub (field unsigned)
open bald_dso_tables
open bald_elf_abi (Ehdr Shdr Sym)
open Relr.Elf.Objects (FileInfo Section)
open SystemLink (Tabulated)

/-- The header that Bald read at this index, as the reference has it. -/
def section_ (i : Nat) (h : Shdr) : Section :=
  ⟨i,h.sh_type.val,h.sh_flags.val,h.sh_offset.val,h.sh_size.val,h.sh_link.val,h.sh_info.val,h.sh_entsize.val⟩

theorem number_field (d : List Std.U8) {p N : Nat} (fits : p+N ≤ d.length) (k n : Nat) (inside : k+n ≤ N) :
    Relr.Elf.number (bytes d) (p+k) n = unsigned (field (field d p N) k n) := by
  rw [field_field d p N k n inside,LinkFields.number_unsigned d (p+k) n (by omega)]

theorem sections_same {d : List Std.U8} {e : Ehdr} {hs : List Shdr} {f : FileInfo} {st strings : Section}
    (ours : Headers d e hs) (theirs : Tabulated (bytes d) f st strings) : f.sections.toList = hs.mapIdx section_ := by
  have shoff : e.e_shoff.val = Relr.Elf.number (bytes d) 40 8 := by
    rw [ours.file.shoff,← Nat.zero_add 40,number_field d (p := 0) (N := 64) (by have := ours.fits; omega) 40 8 (by decide)]
  have shnum : e.e_shnum.val = Relr.Elf.number (bytes d) 60 2 := by
    rw [ours.file.shnum,← Nat.zero_add 60,number_field d (p := 0) (N := 64) (by have := ours.fits; omega) 60 2 (by decide)]
  have count : Relr.Elf.Format.sectionCount {} (bytes d) = hs.length := by
    rw [ours.count,shoff,shnum]
    rw [SystemLink.counted]
    by_cases none_ : Relr.Elf.number (bytes d) 60 2 = 0 ∧ Relr.Elf.number (bytes d) 40 8 ≠ 0
    · rw [ite_eq_left none_,ite_eq_left none_]
      refine LinkFields.number_unsigned d (Relr.Elf.number (bytes d) 40 8+32) 8 ?_
      have := theirs.table
      have := theirs.some_
      have := bytes_size d
      omega
    · rw [ite_eq_right none_,ite_eq_right none_]
  refine List.ext_getElem? fun i => ?_
  rw [theirs.sections,count]
  by_cases h : i < hs.length
  · have row := ours.sections.row i hs[i] (List.getElem?_eq_getElem h)
    have room : e.e_shoff.val + i*64 + 64 ≤ d.length := by
      have := ours.sections.fits; omega
    have read (k n : Nat) (inside : k+n ≤ 64) := number_field d room k n inside
    simp only [Array.toList_map,Array.toList_range,List.getElem?_map,List.getElem?_range h,Option.map_some,List.getElem?_mapIdx,List.getElem?_eq_getElem h]
    refine congrArg some ?_
    rw [← shoff]
    unfold section_
    rw [SystemLink.read_section]
    rw [row.kind,row.flags,row.start,row.size,row.link,row.info,row.stride]
    simp only [← read _ _ (by decide : 4+4 ≤ 64),← read _ _ (by decide : 8+8 ≤ 64),← read _ _ (by decide : 24+8 ≤ 64),← read _ _ (by decide : 32+8 ≤ 64),
      ← read _ _ (by decide : 40+4 ≤ 64),← read _ _ (by decide : 44+4 ≤ 64),← read _ _ (by decide : 56+8 ≤ 64)]
  · simp [h]

/-- The only element with this property. -/
theorem mapped_single {hs : List Shdr} {st : Section} {k : Nat} (one : (hs.mapIdx section_).filter (·.kind == k) = [st]) :
    ∃ i h, hs[i]? = some h ∧ st = section_ i h ∧ hs.filter (fun h => h.sh_type.val = k) = [h] := by
  have mem : st ∈ (hs.mapIdx section_).filter (·.kind == k) := by rw [one]; exact List.mem_singleton_self _
  obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
  obtain ⟨i,h,rfl⟩ := List.mem_mapIdx.mp mem
  refine ⟨i,hs[i],List.getElem?_eq_getElem h,rfl,?_⟩
  have all : ∀ (g : Nat → Shdr → Section) (hs : List Shdr), (∀ i h, (g i h).kind = h.sh_type.val) →
      ((hs.mapIdx g).filter (·.kind == k)).map (·.kind) = (hs.filter fun h => h.sh_type.val = k).map (·.sh_type.val) := by
    intro g hs
    induction hs generalizing g with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro same_
      rw [List.mapIdx_cons,List.filter_cons,List.filter_cons,same_]
      have := ih (fun i => g (i+1)) fun i h => same_ (i+1) h
      by_cases h : x.sh_type.val = k <;> simp [h,same_,this]
  have len := congrArg List.length (all section_ hs fun _ _ => rfl)
  rw [one,List.length_map,List.length_map] at len
  have mem' : hs[i] ∈ hs.filter fun h => h.sh_type.val = k := List.mem_filter.mpr ⟨List.getElem_mem h,by simpa [section_] using kind⟩
  obtain ⟨x,is⟩ := List.length_eq_one_iff.mp len.symm
  rw [is] at mem' ⊢
  rw [List.mem_singleton.mp mem']

variable {σ : Type} [Foreign σ] [Calls σ]

/-- Bald's rows of the symbol table are those of the reference. -/
theorem symbols_same {d : List Std.U8} {e : Ehdr} {hs : List Shdr} {f : FileInfo} {st strings : Section}
    (ours : Headers d e hs) (theirs : Tabulated (bytes d) f st strings) :
    ∃ h, hs.filter (fun h => h.sh_type.val = 11) = [h] ∧ ∀ file versions t, Found (σ := σ) d file hs h versions t →
      f.symbols.size = t.syms.val.length ∧ ∀ i (inside : i < t.syms.val.length), Row t.strtab.val t.syms.val[i] f.symbols[i]! := by
  have secs := sections_same ours theirs
  have one := theirs.one
  rw [secs] at one
  obtain ⟨n,h,_,rfl,only_⟩ := mapped_single one
  refine ⟨h,only_,fun _ versions t found => ?_⟩
  have count := found.count
  have count : h.sh_size.val/24 = t.syms.val.length := by omega
  refine ⟨theirs.count.trans count,fun i inside => ?_⟩
  obtain ⟨name_,named_,is⟩ := theirs.rows i (by show i < h.sh_size.val/24; omega)
  have row := found.rows.row i t.syms.val[i] (List.getElem?_eq_getElem inside)
  have room : h.sh_offset.val + i*24 + 24 ≤ d.length := by have := found.rows.fits; omega
  have read (k n : Nat) (inside : k+n ≤ 24) := number_field d room k n inside
  have place : (section_ n h).start+24*i = h.sh_offset.val+i*24 := by show h.sh_offset.val+24*i = _; omega
  rw [place] at is named_
  have label : Relr.Elf.number (bytes d) (h.sh_offset.val+i*24) 4 = t.syms.val[i].st_name.val := by
    rw [row.label,← read 0 4 (by decide)]; rfl
  obtain ⟨s,linked,_,_,text_,_⟩ := found.names
  have linked' := theirs.linked
  rw [← Array.getElem?_toList,secs,List.getElem?_mapIdx,show (section_ n h).link = h.sh_link.val from rfl,linked] at linked'
  obtain rfl := Option.some.inj linked'
  rw [label] at named_
  have table : t.strtab.val = field d s.sh_offset.val s.sh_size.val := by
    rcases text_ with text_ | none_
    · exact text_
    · -- A name cannot end inside an empty table.
      obtain ⟨far,_⟩ := spelt_ok (s := section_ h.sh_link.val s) rfl named_
      have : (field d s.sh_offset.val s.sh_size.val).length ≤ 0 := by rw [none_]; simp [field]
      exact absurd far (by show ¬ _ < (field d s.sh_offset.val s.sh_size.val).length; omega)
  obtain ⟨_,spelt⟩ := spelt_ok (s := section_ h.sh_link.val s) table named_
  rw [is]
  exact ⟨spelt,(read 6 2 (by decide)).trans row.sect.symm,(read 4 1 (by decide)).trans row.info.symm,(read 5 1 (by decide)).trans row.other.symm,
    (read 8 8 (by decide)).trans row.value.symm,(read 16 8 (by decide)).trans row.size.symm⟩

#print axioms sections_same
#print axioms symbols_same

end bald_dynamic
