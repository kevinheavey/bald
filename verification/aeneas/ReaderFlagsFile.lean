import ParseSections
import ParseReference
import ReaderFlags

/-! The section headers and names that the translated Bald reader actually sees.
Keep the extra Ehdr cast field local to this proof. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.ReaderFlags
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo nameAt readInfoAs sectionNames)
open bald_input_parse_tables
open bald_elf_abi (Shdr)
open SystemLink.ReaderFlags
variable {σ : Type} [Foreign σ] [Calls σ]

def FlagCast (σ : Type) [Foreign σ] [Calls σ] :=
  Casts σ bald_elf_abi.Ehdr.Insts.BytemuckPodPod 64 fun l h => h.e_flags.val = unsigned (field l 48 4)

/-- The layout of the ELF header gives it. -/
theorem Layouts.flags {σ : Type} [Foreign σ] [Calls σ] (h : Layouts σ) : FlagCast σ :=
  ⟨h.ehdr.size,fun s t run => ⟨(h.ehdr.tried s t run).1,fun i x at_ => ((h.ehdr.tried s t run).2 i x at_).flags⟩,
    fun s t run => ⟨(h.ehdr.cast s t run).1,fun i x at_ => ((h.ehdr.cast s t run).2 i x at_).flags⟩⟩

private theorem cell {l : List Std.U8} {p k n : Nat} (fits : p+64 ≤ l.length) (room : k+n ≤ 64) :
    unsigned (field (field l p 64) k n) = number (bytes l) (p+k) n := by
  rw [field_field _ _ _ _ _ room,LinkFields.number_unsigned _ _ _ (by omega)]

theorem file_flags (layouts : Layouts σ) (cast : FlagCast σ) {par storage what} {d : Slice Std.U8} {hs} (plain : Plain (bytes d.val))
    (h : parse_headers (σ := σ) par storage what d = ok (.Ok hs)) :
    hs.ehdr.e_flags.val = number (bytes d.val) 48 4 := by
  unfold parse_headers at h
  peel h with r image
  pass h with e eq
  subst eq
  obtain rfl : d = e := (native_ok plain image).symm
  peel h with r1 _r1
  pass h with u eq
  peel h with r2 parsed
  cases r2 with
  | Err x => cases x <;> reject h
  | Ok v =>
    dsimp only at h
    peel h with r3 first
    pass h with t eq
    subst eq
    peel h with eh pick_
    skip h with _k
    obtain ⟨len,head⟩ := aligned_ok cast first (by decide)
    have lt : (0#usize : Std.Usize).val < t.val.length := by rw [len]; simp
    have at_ : t.val[(0#usize : Std.Usize).val]? = some eh := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem lt] at pick_
      rw [List.getElem?_eq_getElem lt,same pick_]
    have fits := head.fits
    rw [len] at fits
    have flags : eh.e_flags.val = number (bytes d.val) 48 4 :=
      (head.row 0 eh at_).trans (cell (by simpa using fits) (by decide))
    have machine := ((aligned_ok layouts.ehdr first (by decide)).2.row 0 eh at_).machine
    have x64 : eh.e_machine.val = 62 :=
      machine.trans ((cell (by simpa using fits) (by decide)).trans plain.machine)
    obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
    case inr => simp at no; scalar_tac
    peel h with a arch
    skip h with _a
    iterate 6 peel h with _x _eq
    pass h with secs eq
    obtain ⟨zero,_⟩ | ⟨_,h⟩ := tested h
    · rw [zero] at x64; simp at x64
    peel h with names _names
    cases same h
    exact flags

def text (tail : List Std.U8) := (tail.map (·.val)).takeWhile (· != 0)

def project (names : Slice Std.U8) (x : Shdr) : SystemLink.ReaderFlags.Header :=
  ⟨text (names.val.drop x.sh_name.val),x.sh_type.val,x.sh_flags.val⟩

private theorem byte_at {l : List Std.U8} {k : Nat} (h : k < l.length) : Relr.Elf.bytes (bytes l) k = l[k].val := by
  have h' : k < (bytes l).size := by simpa using h
  simp only [Relr.Elf.bytes,h',↓reduceDIte]
  change ((bytes l).data[k]).toNat = _
  simp [bytes,raw]

private theorem spelling {d t : Slice Std.U8} {start size off : Nat} {n : List Nat}
    (whole : t.val = field d.val start size) (h : LinkObjects.StringBytes (bytes d.val) (start+off) (start+size) n) :
    text (t.val.drop off) = n := by
  obtain ⟨fits,room,stop,each⟩ := h
  rw [bytes_size] at fits
  let l := (t.val.drop off).map (·.val)
  have len : n.length < l.length := by simp [l,whole,field]; omega
  have at_ (i : Nat) (hi : i < l.length) : l[i] = Relr.Elf.bytes (bytes d.val) (start+off+i) := by
    simp [l,whole,field] at hi
    rw [byte_at (by omega)]
    simp [l,whole,field,Nat.add_assoc]
  have pre : l.take n.length = n := by
    apply List.ext_getElem
    · simp [Nat.le_of_lt len]
    · intro i a b
      rw [List.getElem_take,at_,(each i b).1]
  change l.takeWhile _ = _
  rw [← List.take_append_drop n.length l,pre,List.drop_eq_getElem_cons len,at_,stop,List.takeWhile_append_of_pos]
  · simp
  · intro c mem
    obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    simpa using (each j lt).2

attribute [local irreducible] Relr.Elf.number

theorem directory {d : Slice Std.U8} {hs : Headers} {f : FileInfo} {cs}
    (hs_ : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (index : sectionNames (bytes d.val) ≠ 0) (names : NamedAt (bytes d.val) f cs) :
    hs.sections.val.map (project hs.shstrtab) = headers (bytes d.val) f := by
  obtain ⟨t,get,len,each⟩ := names
  have at_ := hs_.names
  rw [NamesAt,ite_eq_right index] at at_
  obtain ⟨_,_,_,whole,_⟩ := at_
  obtain ⟨_,_,_,_,start,size,_⟩ := tables.2.2.1 _ _ get
  rw [← start,← size] at whole
  rw [headers,get]
  dsimp only
  apply List.ext_getElem
  · simp [hs_.count,tables.1]
  intro i a b
  have lt : i < hs.sections.val.length := by simpa using a
  have lc : i < cs.size := by rw [len]; simpa using b
  obtain ⟨s,n,there,lookup,_⟩ := each i _ (Array.getElem?_eq_getElem lc)
  obtain ⟨_,rfl⟩ := Array.getElem?_eq_some_iff.mp there
  obtain ⟨fits,idx,kind,flags,_⟩ := tables.2.2.1 _ _ there
  rw [bytes_size] at fits
  have r := hs_.sections.row i _ (List.getElem?_eq_getElem lt)
  have label : hs.sections.val[i].sh_name.val = labelOffset (bytes d.val) f.sections[i].index := by
    rw [labelOffset,idx,Nat.mul_comm 64 i]
    exact r.label.trans (cell (k := 0) (n := 4) fits (by decide))
  simp only [List.getElem_map,Array.getElem_toList,project,row,lookup,Except.toOption,Option.getD]
  rw [label,spelling whole (LinkObjects.string_iff.mp lookup),r.kind,r.flags,cell (k := 4) (n := 4) fits (by decide),cell (k := 8) (n := 8) fits (by decide),kind,flags]

end bald_input_parse.ReaderFlags
