import ParseSlim
import ReaderRefuses
import ClassRefuses
import ContentsRefuse

/-! `object_file` returns an error only for a malformed object. `Blames` names what is assumed of the
decompressors and of a check in the relocation reader. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo)
open LinkReference.Equivalence (Malformed Refusal refused_gnu)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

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

/-- LLD shortens names with versions (`f@@V`). What is known of LLD mode is about objects without them: Bald's search finds no `@` in a string table. -/
def NoVersions (σ : Type) [Foreign σ] [Calls σ] (d : Slice Std.U8) (f : FileInfo) : Prop :=
  ∀ s : Slice Std.U8, s.val = [] ∨ s.val = [0#u8] ∨ (∃ t ∈ f.sections, t.kind = 3 ∧ s.val = Stub.field d.val t.start t.size) →
    bald_byte_search.find (σ := σ) 64#u8 s = ok none

theorem NoVersions.unversioned {d : Slice Std.U8} {f : FileInfo} {nm : Str} {hs : Headers} (h : NoVersions σ d f) (data : hs.data = d)
    (agree : Agree hs.sections.val f) : Unversioned (σ := σ) nm hs := by
  rintro s (none_ | ⟨i,run⟩)
  · exact h s (.inl none_)
  obtain ⟨x,here,kind,_,⟨whole,_⟩ | ⟨_,only_⟩⟩ := strings_ok run
  · obtain ⟨t,there,_,kind',start,size,_⟩ := agree.rows _ _ here
    exact h s (.inr (.inr ⟨t,Array.mem_of_getElem? there,by omega,by rw [whole,data,start,size]⟩))
  · exact h s (.inr (.inl only_))

/-- `missing_symtab` refuses only a file with a table of versions. -/
theorem symtab_missing {nm : Str} {l : Slice bald_elf_abi.Shdr} {e} (h : bald_input_policy.missing_symtab nm l = ok (.Err e)) :
    ∃ x ∈ l.val, x.sh_type.val = 0x6fffffff := by
  unfold bald_input_policy.missing_symtab at h
  peel h with it start
  cases same start
  peel h with r asked
  obtain ⟨b,_⟩ := r
  obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
  case inr => cases same h
  subst yes
  obtain ⟨x,mem,test⟩ := any_ok (fun _ _ _ _ => rfl) asked
  refine ⟨x,mem,?_⟩
  have := congrArg Prod.fst (same test)
  have : x.sh_type = bald_elf_types.SHT_GNU_VERSYM := by simpa using this
  rw [this]; simp [bald_elf_types.SHT_GNU_VERSYM]

set_option maxHeartbeats 1000000 in
/-- An error of the parser means that the object is in the list of what this mode refuses. It says nothing about a run that
panics or does not end. -/
theorem object_refuses_any [Quiet σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {par storage options} {nm : Str} {d : Slice Std.U8} {f e}
    {lld : Bool} (mode : options.lld = lld) (stored : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok lld)
    (named : lld = true → NoVersions σ d f)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max) (blames : Blames σ)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : object_file (σ := σ) par storage nm d options = ok (.Err e)) : Refusal lld (bytes d.val) f := by
  -- A file of 4 GiB is in the list.
  by_cases huge : 2^32 - 1 ≤ d.val.length
  · exact .malformed (.huge (by rw [bytes_size]; exact huge))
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
  case inr => exact .malformed (headers_refuse layouts ok_ parse)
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
    obtain ⟨x,mem,bad⟩ := scan_refuses short scan_
    dsimp only at bad
    rw [headers.data,mode] at bad
    exact broken_malformed headers ok_ mem bad
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object scan =>
    obtain ⟨⟨l,eq,repaired⟩,seen,_⟩ := scan_ok one scan_
    have agree : Agree l.val f := agree_of headers tables repaired
    subst eq
    -- Only LLD mode asks for the symbols of a table of versions.
    obtain ⟨on,h⟩ | ⟨_,h⟩ := tested h
    case' inl =>
      obtain ⟨free,h⟩ | ⟨_,h⟩ := tested h
      case' inl =>
        peel h with r asked
        peel h with cf go
        obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
        case inr =>
          rw [mode] at on
          subst on
          obtain ⟨x,mem,versions⟩ := symtab_missing asked
          obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
          obtain ⟨s,there,_,kind,_⟩ := agree.rows _ _ at_
          have none_ : scan.symtab = none := by simpa using free
          refine .versions rfl (Array.mem_of_getElem? there) ?_ (by omega)
          obtain ⟨st,only_,_⟩ | ⟨_,zero,_⟩ := chosen
          · exfalso
            have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) := by rw [only_]; exact .head _
            obtain ⟨mem,two⟩ := List.mem_filter.mp mem
            obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
            have slot : f.sections[j]? = some st := by rwa [Array.getElem?_toList] at slot
            have lt : j < l.val.length := by rw [agree.count]; exact (Array.getElem?_eq_some_iff.mp slot).1
            have here := List.getElem?_eq_getElem lt
            obtain ⟨s,get,_,k,_⟩ := agree.rows _ _ here
            cases slot.symm.trans get
            exact seen.noTable none_ _ _ lt here (k.trans (by simpa using two))
          · exact zero
    all_goals
      peel h with r symbols
      rw [mode] at symbols
      peel h with cf go
      obtain ⟨t,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr => exact tables_refuse (hs := {hs with sections := l}) layouts ok_ headers.data agree seen symbols
      have small : hs.sections.val.length * 64 ≤ d.val.length := by
        have := headers.sections.fits
        omega
      have small : l.val.length * 64 ≤ d.val.length := by rw [← repaired.length_eq]; exact small
      have syms := tables_any layouts (by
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
        omega) seen (fun on => .inr ((named on).unversioned headers.data agree)) symbols
      have syms : SymbolsOf d l.val scan t := by
        have := syms
        dsimp only at this
        rwa [headers.data] at this
      peel h with slim _s
      peel h with r slim_
      peel h with cf go
      obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        exact .malformed <| slim_refuses (hs := {hs with sections := l}) ok_ headers.names (labels_of headers tables repaired) agree seen syms
          (scan_lto scan_) slim_
      peel h with r relocs
      rw [mode] at relocs
      peel h with cf go
      obtain ⟨p,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        rw [headers.data] at relocs
        exact .malformed <| relocations_refuse relas_ blames (fun off => off ▸ stored) ok_ agree seen syms (by omega) (by omega) relocs
      peel h with sf _f
      peel h with i1 _i
      peel h with r contents
      peel h with cf go
      obtain ⟨dec,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        by_cases narrow : i1 = bald_elf_types.ELFCLASS32
        · refine .malformed (.marked (.inr ?_))
          have fifteen : bald_elf_types.EI_WIDENED_ELF32.val = 15 := by simp [bald_elf_types.EI_WIDENED_ELF32]
          obtain ⟨b,at_,is⟩ := Stub.at_byte hs.ehdr.e_ident bald_elf_types.EI_WIDENED_ELF32 (by rw [fifteen]; decide)
          cases same (at_.symm.trans _i)
          rw [headers.ehdr.ident,field_field _ _ _ _ _ (by omega),field_field _ _ _ _ _ (by omega),fifteen] at is
          have := LinkFields.number_unsigned d.val 15 1 (by have := headers.sections.fits; omega)
          rw [is] at this
          simpa [Relr.Elf.number,Relr.Store.read,Relr.value,Stub.unsigned,narrow,bald_elf_types.ELFCLASS32] using this
        rw [decide_eq_false narrow] at contents
        exact .malformed <| contents_refuse blames.stream (fun _ _ => ⟨headers.data,rfl,agree,headers.names,tables,fun s mem => by
            have := (inside s (Array.mem_toList_iff.mpr mem)).2
            rwa [bytes_size] at this,
          fun _ _ _ at_ there => (headers_at headers tables repaired at_ there).1,
          fun _ _ _ at_ there => (headers_at headers tables repaired at_ there).2⟩) contents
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
        exact comdats_refuse layouts ok_ headers.data agree seen syms (by dsimp only; omega) stored
          (by simp [alloc.vec.Vec.deref]) roomy (by dsimp only; omega) listed
      peel h with r classes
      peel h with cf go
      obtain ⟨c,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      case inr =>
        have reason := (classify_tells _ classes).1 e rfl
        rw [(scan_named short scan_).1] at reason
        exact .malformed (unordered_malformed agree reason)
      exfalso
      repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
      cases same h

/-- An error of the parser in GNU mode means that the object is in the list of malformed ones. It says nothing about a run that
panics or does not end. -/
theorem object_refuses [Quiet σ] (layouts : Layouts σ) (relas_ : Casts σ bald_elf_abi.Rela.Insts.BytemuckPodPod 24 RelaOf) {par storage options} {nm : Str} {d : Slice Std.U8} {f e}
    (gnu : options.lld = false) (gnu_ : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) storage = ok false)
    (roomy : d.val.length * d.val.length ≤ Std.Usize.max) (blames : Blames σ)
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : object_file (σ := σ) par storage nm d options = ok (.Err e)) : Malformed (bytes d.val) f :=
  refused_gnu.mp (object_refuses_any layouts relas_ gnu gnu_ nofun roomy blames ok_ h)

#print axioms object_refuses
#print axioms object_refuses_any

end bald_input_parse
