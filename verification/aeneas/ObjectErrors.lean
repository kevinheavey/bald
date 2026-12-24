import ParseSlim
import ReaderRefuses

/-! `object_file` returns an error only for a malformed object, apart from
two functions that it calls. `Rest` names what is assumed about these, and `Blames` what is
assumed of the relocation reader's decoders and checks. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo)
open LinkReference.Equivalence (Malformed)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the parser knows about the object when it calls one of the two. -/
structure Reached (storage : bald_input_storage.LinkStorage (σ := σ)) (nm : Str) (d : Slice Std.U8) (f : FileInfo) (hs : Headers)
    (scan : SectionScan) (t : SymbolTables) : Prop where
  read : readInfoAs 8 1 (bytes d.val) = .ok f
  data : hs.data = d
  sections : Agree hs.sections.val f
  names : NamesAt d (number (bytes d.val) 40 8) (Relr.Elf.Objects.sectionCount (bytes d.val))
    (Relr.Elf.Objects.sectionNames (bytes d.val)) hs.shstrtab
  seen : Seen hs.sections.val hs.sections.val.length scan
  symbols : SymbolsOf d hs.sections.val scan t
  walked : ∃ before policy, scan_sections (σ := σ) storage nm before policy = ok (.Ok (.Object scan),hs)

/-- Each of the two returns an error only for a malformed object. This is assumed. -/
structure Rest (storage : bald_input_storage.LinkStorage (σ := σ)) (nm : Str) (d : Slice Std.U8) (f : FileInfo) : Prop where
  contents : ∀ {par hs scan t elf32 probe e}, Reached storage nm d f hs scan t →
    bald_input_decompress.sections.parse_for_link (σ := σ) par storage nm
      { data := hs.data, headers := hs.sections, names := hs.shstrtab, elf32, lld := false, has_rewrites := scan.has_rewrites }
      probe = ok (.Err e) → Malformed (bytes d.val) f
  classes : ∀ {par hs scan t e} {p : bald_input_relocations.Parsed (σ := σ)}, Reached storage nm d f hs scan t →
    bald_input_relocations.parse_with_mode (σ := σ) par storage nm hs.data hs.sections (t.symbols.len,scan.symtab)
      scan.relocation_tables false = ok (.Ok p) →
    bald_input_section_classify.classify_object (σ := σ) par storage
      { «name» := nm, names := scan.names, e_machine := hs.ehdr.e_machine, lld := false, has_rewrites := scan.has_rewrites,
        relas := p.relas, lazy_relas := p.lazy } = ok (.Err e) → Malformed (bytes d.val) f

/-- The mark of a missing thin member starts with a zero byte, so no ELF file has it. -/
theorem file_present {d : Slice Std.U8} {f b} (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : bald_input_storage.is_missing_thin_member d = ok b) : b = false := by
  have magic := (formal_of ok_).magic
  unfold bald_input_storage.is_missing_thin_member at h
  peel h with m mark
  cases same mark
  obtain ⟨size,h⟩ | ⟨_,h⟩ := tested h
  · have long : d.val.length = 32 := by
      have := congrArg UScalar.val size
      simpa using this
    rw [LinkFields.number_unsigned _ _ _ (by omega)] at magic
    obtain ⟨w,x,y,z,l,all⟩ : ∃ w x y z l, d.val = w :: x :: y :: z :: l := by
      match d.val,long with
      | w :: x :: y :: z :: l,_ => exact ⟨w,x,y,z,l,rfl⟩
      | [],h | [_],h | [_,_],h | [_,_,_],h => simp at h
    rw [all] at magic
    simp only [Stub.field,List.drop_zero,List.take_succ_cons,List.take_zero,Stub.unsigned] at magic
    have first : (w = 0#u8) = False := eq_false fun e => by subst e; simp at magic; omega
    unfold core.array.equality.SharedSliceArray.eq core.array.equality.SliceArray.eq at h
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · rw [all] at h
      exact same (h.symm.trans (by simp [bald_input_storage.MISSING_THIN_MEMBER,Std.Array.make,List.allM,first]; rfl))
    · exact (same h).symm
  · exact (same h).symm

set_option maxHeartbeats 1000000 in
/-- An error of the parser in GNU mode means that the object is in the list of malformed ones. It says nothing about a run that
panics or does not end. -/
theorem object_refuses (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) (texts : Texts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {f e}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max) (rest : Rest storage nm d f) (blames : Blames σ d)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : object_file (σ := σ) par storage nm d options = ok (.Err e)) : Malformed (bytes d.val) f := by
  -- A file of 4 GiB is in the list.
  by_cases huge : 2^32 - 1 ≤ d.val.length
  · exact .huge (by rw [bytes_size]; exact huge)
  obtain ⟨head,chosen,inside⟩ := header_of ok_
  have tables := LinkObjects.tables ok_
  have start := head.start
  have count := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  unfold object_file at h
  peel h with b thin
  cases file_present ok_ thin
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  peel h with so _so
  peel h with nhc _n
  peel h with keys _k
  peel h with r parse
  peel h with cf go
  obtain ⟨hs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact headers_refuse layouts ok_ parse
  have headers := headers_ok layouts plain parse
  have in_ {i : Nat} {s} (h : f.sections[i]? = some s) : f.sections.toList[i]? = some s := by
    rwa [Array.getElem?_toList]
  have one : OneExtra hs.sections.val := by
    intro i j x y hx hy kx ky
    obtain ⟨_,rows⟩ := rows_agree headers tables
    obtain ⟨s,gs,_,rs⟩ := rows i x hx
    obtain ⟨w,gw,_,rw_⟩ := rows j y hy
    refine lone (l := f.sections.toList) (p := fun s => s.kind == 18) ?_ (in_ gs) (in_ gw)
      (by simp [← rs.kind,kx]) (by simp [← rw_.kind,ky])
    rcases chosen with ⟨st,_,_,extra,more⟩ | ⟨free,_⟩
    · cases extra with
      | none => rw [no_extra more]; simp
      | some t => rw [(extra_of more).1]; simp
    · have := List.all_eq_true.mp free s (List.mem_of_getElem? (in_ gs))
      simp [Relr.Elf.Objects.symbolIndependent,← rs.kind,kx] at this
  have short : hs.shstrtab.val.length < 4294967295 := by
    have names := headers.names
    unfold NamesAt at names
    split at names
    · rw [names]
      simp
    · obtain ⟨_,_,_,whole,_⟩ := names
      rw [whole]
      simp only [Stub.field,List.length_take,List.length_drop]
      omega
  peel h with probe _p
  peel h with r scan_
  obtain ⟨r,hs'⟩ := r
  peel h with cf go
  obtain ⟨walk,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    obtain ⟨x,mem,bad⟩ := scan_refuses texts (by exact gnu) short scan_
    rw [headers.data] at bad
    exact broken_malformed headers ok_ mem bad
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object scan =>
    obtain ⟨⟨l,eq,repaired⟩,seen,_⟩ := scan_ok one scan_
    have agree : Agree l.val f := agree_of headers tables repaired
    subst eq
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with r symbols
    rw [gnu] at symbols
    peel h with cf go
    obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => exact tables_refuse (hs := {hs with sections := l}) layouts ok_ headers.data agree seen symbols
    have small : hs.sections.val.length * 64 ≤ d.val.length := by
      have := headers.sections.fits
      omega
    have small : l.val.length * 64 ≤ d.val.length := by rw [← repaired.length_eq]; exact small
    have syms := tables_ok layouts (by
      dsimp only
      rw [headers.ehdr.machine,field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by have := formal_of ok_ |>.room; rw [bytes_size] at this; omega)]
      exact plain.machine) (by
      intro y mem kind
      obtain ⟨j,get⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨s,there,_,k,a,b,_⟩ := agree.rows _ _ get
      have := (inside s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there))).2
      rw [bytes_size,← k,← a,← b] at this
      dsimp only at kind ⊢
      rw [headers.data]
      omega) seen symbols
    have syms : SymbolsOf d l.val scan t := by
      have := syms
      dsimp only at this
      rwa [headers.data] at this
    have reached : Reached storage nm d f {hs with sections := l} scan t :=
      ⟨ok_,headers.data,agree,headers.names,seen,syms,_,_,scan_⟩
    peel h with slim _s
    peel h with r slim_
    peel h with cf go
    obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      exact slim_refuses (hs := {hs with sections := l}) texts ok_ headers.names (labels_of headers tables repaired) agree seen syms
        (scan_lto (by exact gnu) scan_) slim_
    peel h with r relocs
    rw [gnu] at relocs
    peel h with cf go
    obtain ⟨p,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      rw [headers.data] at relocs
      exact relocations_refuse relas_ blames gnu_ ok_ agree seen syms (by omega) (by omega) relocs
    peel h with sf _f
    peel h with i1 _i
    peel h with r contents
    rw [gnu] at contents
    peel h with cf go
    obtain ⟨dec,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => exact rest.contents reached contents
    peel h with key _k
    peel h with cr _c
    peel h with lookup _found
    peel h with on _o
    peel h with lens _l
    peel h with cached _c
    peel h with meta_ _named
    peel h with codes _v
    peel h with sigs _known
    peel h with r listed
    peel h with cf go
    obtain ⟨ct,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr =>
      exact comdats_refuse layouts ok_ headers.data agree seen syms (by dsimp only; omega) gnu_
        (by simp [alloc.vec.Vec.deref]) roomy (by dsimp only; omega) listed
    peel h with r classes
    rw [gnu] at classes
    peel h with cf go
    obtain ⟨c,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    case inr => exact rest.classes reached relocs classes
    exfalso
    repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    cases same h

#print axioms object_refuses

end bald_input_parse
