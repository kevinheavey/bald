import ParseWalkErrors
import LinkReferenceRefusal

/-! The walk over the sections refuses only objects that the list of
malformed objects names. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs)
open LinkReference.Equivalence (Refusal Malformed headerField)
open bald_elf_abi (Shdr)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

theorem usize_high {i : Std.U64} {e} (h : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from i = ok (.Err e)) :
    Std.Usize.max < i.val := by
  have spec := core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec i
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  by_contra le
  obtain ⟨y,eq,_⟩ := spec.1 (by omega)
  cases eq

theorem slice64_none {d : Slice Std.U8} {off n : Std.U64} (h : bald_binary_read.slice_u64 d off n = ok none) :
    d.val.length < off.val + n.val := by
  have small := d.property
  unfold bald_binary_read.slice_u64 at h
  peel h with r first
  cases r with
  | Err e => have := usize_high first; omega
  | Ok v =>
    peel h with o keep
    cases same keep
    peel h with cf go
    cases same go
    peel h with r second
    cases r with
    | Err e => have := usize_high second; omega
    | Ok w =>
      peel h with o keep
      cases same keep
      peel h with cf go
      cases same go
      have := slice_none h
      rwa [usize_ok first,usize_ok second] at this

omit [Calls σ] [Foreign σ] in
/-- The section has contents that the file lacks. -/
theorem truncated {d : Slice Std.U8} {x : Shdr} (h : stored_inside d x = ok false) :
    x.sh_type.val ≠ 0 ∧ x.sh_type.val ≠ 8 ∧ d.val.length < x.sh_offset.val + x.sh_size.val := by
  unfold stored_inside at h
  peel h with b kind
  obtain ⟨_,h⟩ | ⟨no,h⟩ := tested h
  · cases same h
  peel h with o cut
  have gone := same h
  cases o with
  | some s => simp at gone
  | none =>
    refine ⟨?_,?_,slice64_none cut⟩ <;>
    · intro e
      have : x.sh_type = 0#u32 ∨ x.sh_type = 8#u32 := by
        first
          | exact .inl (UScalar.eq_of_val_eq e)
          | exact .inr (UScalar.eq_of_val_eq e)
      rcases this with e | e <;> (rw [e] at kind; cases same kind; exact no rfl)

/-- What the headers of a refused object have in common, before the parser repairs their alignments. -/
def Broken (lld : Bool) (d names : Slice Std.U8) (x : Shdr) : Prop :=
  names.val.length ≤ x.sh_name.val ∨ (x.sh_addralign.val ≠ 0 ∧ x.sh_addralign.val % 2^32 = 0) ∨ stored_inside d x = ok false ∨
    (lld = true ∧ x.sh_addralign.val ≠ 0 ∧ ∀ n < 32, x.sh_addralign.val ≠ 2^n)

theorem Refused.broken {lld} {d names : Slice Std.U8} {x : Shdr} (h : Refused lld d names x) : Broken lld d names x := by
  obtain h | ⟨big,one⟩ | h | ⟨on,odd⟩ := h
  · exact .inl h
  · refine .inr (.inl ⟨by omega,high_power (by omega) ?_⟩)
    have := congrArg UScalar.val one
    have small := x.sh_addralign.hBounds
    simp only [UScalarTy.numBits] at small
    rw [UScalar.val_and] at this
    simp only [core.num.U64.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def,UScalarTy.numBits] at this
    rw [show (1#u64 : Std.U64).val = 1 by simp,show (0#u64 : Std.U64).val = 0 by simp,
      show (x.sh_addralign.val + (2^64 - 1)) % 2^64 = x.sh_addralign.val - 1 by omega] at this
    exact this
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨on,fun zero => odd (UScalar.eq_of_val_eq ?_),fun n _ is => odd (UScalar.eq_of_val_eq ?_)⟩))
    all_goals
      rw [UScalar.val_and]
      simp only [core.num.U64.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def,UScalarTy.numBits]
      rw [show (1#u64 : Std.U64).val = 1 by simp,show (0#u64 : Std.U64).val = 0 by simp]
    · rw [zero,Nat.zero_and]
    · have := Nat.two_pow_pos n
      have small := x.sh_addralign.hBounds
      simp only [UScalarTy.numBits] at small
      rw [show (x.sh_addralign.val + (2^64 - 1)) % 2^64 = x.sh_addralign.val - 1 by omega,is,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]

theorem Repaired.broken {lld} {d names : Slice Std.U8} {x y : Shdr} (r : Repaired x y) (gnu : lld = false) (h : Refused lld d names y) : Broken lld d names x := by
  unfold Repaired at r
  subst r
  obtain h | ⟨big,_⟩ | h | ⟨on,_⟩ := h
  · exact .inl h
  · refine .inr (.inl ?_)
    dsimp only at big
    have small := x.sh_addralign.hBounds
    simp only [UScalarTy.numBits] at small
    rw [UScalar.val_and,UScalar.wrapping_sub_val_eq,UScalar.size_def] at big
    simp only [UScalarTy.numBits] at big
    rw [show (0#u64 : Std.U64).val = 0 by simp] at big
    by_cases zero : x.sh_addralign.val = 0
    · rw [zero] at big; simp at big
    rw [show (0 + (2^64 - x.sh_addralign.val)) % 2^64 = 2^64 - x.sh_addralign.val by omega] at big
    exact ⟨zero,high_lowest small (by omega)⟩
  · exact .inr (.inr (.inl h))
  · rw [gnu] at on; cases on

omit [Calls σ] in
/-- Scanning the sections returns an error only for such a header. -/
theorem scan_refuses {storage} {nm : Str} {headers headers' policy err}
    (small : headers.shstrtab.val.length < 4294967295)
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Err err,headers')) :
    ∃ x ∈ headers.sections.val, Broken policy.lld headers.data headers.shstrtab x := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object s => peel h with p e; cases same e; cases same h
    | Lto => peel h with p e; cases same e; cases same h
    | Unaligned =>
      peel h with p e
      cases same e
      have gnu := (walk_ends small walk).2.1 rfl
      replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r walk
      cases same h
      obtain ⟨y,mem,bad⟩ := (walk_ends (headers := {headers with sections := l}) small walk).2.2 _ rfl
      obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      have all := repaired_ok norm
      have lt' : i < headers.sections.val.length := by rw [all.length_eq]; exact lt
      exact ⟨_,List.getElem_mem lt',Repaired.broken ((List.forall₂_iff_get.mp all).2 i lt' lt) gnu bad⟩
  · obtain ⟨x,mem,bad⟩ := (walk_ends small walk).2.2 _ rfl
    exact ⟨x,mem,bad.broken⟩

omit [Calls σ] in
/-- The scan has measured the name of each section. -/
theorem scan_named {storage} {nm : Str} {headers headers' policy scan}
    (small : headers.shstrtab.val.length < 4294967295)
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object scan),headers')) :
    scan.names.sections = headers'.sections ∧ scan.names.lengths.val.length = headers'.sections.val.length := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object s =>
      peel h with p e
      cases same e
      cases same h
      exact (walk_ends small walk).1 _ rfl
    | Lto => peel h with p e; cases same e; cases same h
    | Unaligned =>
      peel h with p e
      cases same e
      replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r walk
      cases same h
      exact (walk_ends (headers := {headers with sections := l}) small walk).1 _ rfl
  · peel h with r left
    cases same h
    cases residual left

omit [Foreign σ] [Calls σ] in
/-- The list of malformed objects names every reason of the walk. -/
theorem broken_malformed {d : Slice Std.U8} {hs f x} (headers : HeadersOf d hs) (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (mem : x ∈ hs.sections.val) {lld} (bad : Broken lld d hs.shstrtab x) : Refusal lld (bytes d.val) f := by
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have tables := LinkObjects.tables ok_
  obtain ⟨_,_,inside⟩ := header_of ok_
  have here := List.getElem?_eq_getElem lt
  obtain ⟨s,get,index,row⟩ := (rows_agree headers tables).2 i _ here
  have member : s ∈ f.sections := Array.mem_of_getElem? get
  have raw := headers.sections.row i _ here
  have fits := headers.sections.fits
  have room : number (bytes d.val) 40 8 + i*64 + 64 ≤ d.val.length := by
    have : (i+1)*64 ≤ hs.sections.val.length*64 := Nat.mul_le_mul_right _ lt
    omega
  have value (k n : Nat) (small : k+n ≤ 64) :
      headerField (bytes d.val) s k n = unsigned (field (field d.val (number (bytes d.val) 40 8 + i*64) 64) k n) := by
    unfold headerField
    rw [field_field _ _ _ _ _ small,index,LinkFields.number_unsigned _ _ _ (by omega)]
    congr 2
    omega
  obtain far | ⟨some_,high⟩ | gone | ⟨rfl,some_,odd⟩ := bad
  · have label := raw.label
    rw [← value 0 4 (by omega)] at label
    have names := headers.names
    unfold NamesAt at names
    by_cases zero : Relr.Elf.Objects.sectionNames (bytes d.val) = 0
    · rw [ite_eq_left zero] at names
      rw [names] at far
      refine .malformed (.nameless member zero ?_)
      rw [← label]
      simp at far
      omega
    · rw [ite_eq_right zero] at names
      obtain ⟨some_,_,whole,content,_⟩ := names
      have there : Relr.Elf.Objects.sectionNames (bytes d.val) < hs.sections.val.length := by rw [headers.count]; exact some_
      obtain ⟨t,got_,_,row'⟩ := (rows_agree headers tables).2 _ _ (List.getElem?_eq_getElem there)
      refine .malformed (.unnamed member zero got_ ?_)
      have size := (headers.sections.row _ _ (List.getElem?_eq_getElem there)).size
      have room' : number (bytes d.val) 40 8 + Relr.Elf.Objects.sectionNames (bytes d.val)*64 + 64 ≤ d.val.length := by
        have : (Relr.Elf.Objects.sectionNames (bytes d.val)+1)*64 ≤ hs.sections.val.length*64 := Nat.mul_le_mul_right _ there
        omega
      rw [field_field _ _ _ _ _ (by omega),← LinkFields.number_unsigned _ _ _ (by omega),row'.size] at size
      rw [content] at far
      simp only [field,List.length_take,List.length_drop] at far
      rw [← label,size]
      omega
  · have align := raw.align
    rw [← value 48 8 (by omega)] at align
    exact .malformed (.alignment member (by rw [← align]; exact some_) (by rw [← align]; exact high))
  · obtain ⟨a,b,over⟩ := truncated gone
    have := (inside s (Array.mem_toList_iff.mpr member)).2
    rw [bytes_size,← row.kind,← row.start,← row.size] at this
    omega
  · have align := raw.align
    rw [← value 48 8 (by omega)] at align
    exact .alignment rfl member (fun n small => by rw [← align]; exact odd n small) (by rw [← align]; exact some_)

end bald_input_parse
