import ParseLto
import GroupErrors

/-! The parser refuses an object of GCC only if it holds nothing but
intermediate code. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo Section sectionNames)
open LinkReference.Equivalence (Malformed headerField label)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
/-- `any` finds an element that passes the test, if the test leaves what it captured as it was. -/
theorem any_ok {T P : Type} {pred : core.ops.function.FnMut P T Bool} {l : Slice T} {p : P} {i}
    (keeps : ∀ x r q, pred.call_mut p x = ok (r,q) → q = p)
    (h : core.slice.iter.IteratorSliceIter.any pred ⟨l,0⟩ p = ok (true,i)) : ∃ x ∈ l.val, pred.call_mut p x = ok (true,p) := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default at h
  peel h with r find_
  obtain ⟨o,rest⟩ := r
  have some_ : o.isSome = true := congrArg Prod.fst (same h)
  unfold core.iter.traits.iterator.Iterator.find.default at find_
  refine loop_ok (fun a => a.1.slice = l ∧ a.2 = p) (fun a => a.1.slice.val.length - a.1.i)
    (fun r => r.1.isSome = true → ∃ x ∈ l.val, pred.call_mut p x = ok (true,p)) ?_ ?_ _ _ ⟨rfl,rfl⟩ find_ some_
  · rintro ⟨it,q⟩ y ⟨whole,rfl⟩ step
    dsimp only at step whole
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · cases same step
    peel step with r call
    obtain ⟨b,q'⟩ := r
    cases keeps _ _ _ call
    obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
    · cases same step
    · cases same step
      have := (List.getElem?_eq_some_iff.mp here).1
      exact ⟨⟨whole,rfl⟩,by dsimp only at *; omega⟩
  · rintro ⟨it,q⟩ z ⟨whole,rfl⟩ step
    dsimp only at step whole
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · cases same step
      intro no
      cases no
    peel step with r call
    obtain ⟨b,q'⟩ := r
    cases keeps _ _ _ call
    obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
    · cases same step
      subst yes
      rw [whole] at here
      exact fun _ => ⟨x,List.mem_of_getElem? here,call⟩
    · cases same step

omit [Foreign σ] [Calls σ] in
/-- The label of a section starts with the bytes that the parser found. -/
theorem gcc_label {d : Slice Std.U8} {hs : Headers} {f : FileInfo} {s : Section} {off : Nat}
    (names : NamesAt d (number (bytes d.val) 40 8) (Relr.Elf.Objects.sectionCount (bytes d.val)) (sectionNames (bytes d.val)) hs.shstrtab)
    (tables : LinkObjects.Tables (bytes d.val) f) (offset : off = headerField (bytes d.val) s 0 4)
    (found : gccPrefix <+: hs.shstrtab.val.drop off) : LinkFinish.hasPrefix (label (bytes d.val) f s) ".gnu.lto_" = true := by
  have long : 9 ≤ hs.shstrtab.val.length - off := by
    have := found.length_le
    rwa [List.length_drop,show gccPrefix.length = 9 from rfl] at this
  unfold NamesAt at names
  by_cases zero : sectionNames (bytes d.val) = 0
  · rw [ite_eq_left zero] at names
    rw [names] at long
    rw [List.length_singleton] at long
    omega
  rw [ite_eq_right zero] at names
  obtain ⟨lt,_,fits,whole,_⟩ := names
  obtain ⟨count,_,rows,_⟩ := tables
  have there : sectionNames (bytes d.val) < f.sections.size := by rw [count]; exact lt
  have get := Array.getElem?_eq_getElem there
  have row := rows _ _ get
  generalize f.sections[sectionNames (bytes d.val)] = t at get row
  obtain ⟨_,_,_,_,start,size,_⟩ := row
  rw [← start,← size] at whole fits
  have text : label (bytes d.val) f s = bytes (hs.shstrtab.val.drop off) := by
    unfold label
    rw [ite_eq_right zero,get]
    dsimp only
    rw [← offset]
    have len : hs.shstrtab.val.length = t.size := by rw [whole]; simp [field]; omega
    have le : off ≤ t.size := by omega
    rw [show t.start + t.size = t.start + off + (t.size - off) by omega,LinkFields.bytes_extract]
    refine congrArg bytes ?_
    rw [whole]
    simp only [field]
    rw [List.drop_take,List.drop_drop]
  rw [text]
  unfold LinkFinish.hasPrefix
  obtain ⟨rest,eq⟩ := found
  rw [← eq,bytes_append]
  have shape : (".gnu.lto_" : String).toUTF8 = bytes gccPrefix := by decide
  dsimp only
  rw [shape]
  have nine : (bytes gccPrefix).size = 9 := by simp [gccPrefix]
  rw [Bool.and_eq_true]
  constructor
  · simp [gccPrefix]
  · rw [beq_iff_eq,ByteArray.extract_append_eq_left rfl]

/-- Repairing an alignment keeps the offset of the name. -/
theorem labels_of {d : Slice Std.U8} {hs f} {l : List Shdr} (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (repaired : List.Forall₂ (fun x y => y = x ∨ Repaired x y) hs.sections.val l) :
    ∀ y ∈ l, ∃ s ∈ f.sections, y.sh_name.val = headerField (bytes d.val) s 0 4 := by
  intro y mem
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
  have lt' : i < hs.sections.val.length := by rw [repaired.length_eq]; exact lt
  have here := List.getElem?_eq_getElem lt'
  obtain ⟨s,get,index,_⟩ := (rows_agree headers tables).2 i _ here
  have raw := (headers.sections.row i _ here).label
  have fits := headers.sections.fits
  have : (i+1)*64 ≤ hs.sections.val.length*64 := Nat.mul_le_mul_right _ lt'
  refine ⟨s,Array.mem_of_getElem? get,?_⟩
  have keeps := (same_kind ((List.forall₂_iff_get.mp repaired).2 i lt' lt)).1
  simp only [List.get_eq_getElem] at keeps
  rw [keeps,raw]
  symm
  unfold headerField
  rw [field_field _ _ _ _ _ (by omega),index,LinkFields.number_unsigned _ _ _ (by omega)]
  congr 2
  omega

omit [Foreign σ] [Calls σ] in
/-- Bytes that compare equal are the same. -/
theorem same_bytes : ∀ {a b : List Std.U8}, a.length = b.length →
    List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = (ok true : Result Bool) → a = b
  | [],[],_,_ => rfl
  | x::a,y::b,len,h => by
    rw [List.zip_cons_cons,List.allM] at h
    dsimp only at h
    peel h with c eq
    cases c with
    | false => cases same h
    | true =>
      have : x = y := by
        have := same eq
        simpa using this
      rw [this,same_bytes (by simpa using len) h]

/-- The parser refuses GCC's intermediate code only if the object has the marker and a section with such code. -/
theorem slim_refuses (texts : Texts σ) {storage} {nm : Str} {d : Slice Std.U8} {hs : Headers} {f : FileInfo}
    {scan : SectionScan (σ := σ)} {t : SymbolTables (σ := σ)} {allow e} (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f)
    (names : NamesAt d (number (bytes d.val) 40 8) (Relr.Elf.Objects.sectionCount (bytes d.val)) (sectionNames (bytes d.val)) hs.shstrtab)
    (labels : ∀ y ∈ hs.sections.val, ∃ s ∈ f.sections, y.sh_name.val = headerField (bytes d.val) s 0 4)
    (agree : Agree hs.sections.val f) (seen : Seen hs.sections.val hs.sections.val.length scan)
    (syms : SymbolsOf d hs.sections.val scan t) (noted : Noted hs.shstrtab hs.sections.val scan)
    (h : reject_slim_lto (σ := σ) storage nm t scan.has_lto allow = ok (.Err e)) : Malformed (bytes d.val) f := by
  have tables := LinkObjects.tables ok_
  unfold reject_slim_lto at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · cases same h
  obtain ⟨lto,h⟩ | ⟨_,h⟩ := tested h
  · peel h with it start
    cases same start
    peel h with r found
    obtain ⟨b,i⟩ := r
    obtain ⟨yes,h⟩ | ⟨_,h⟩ := tested h
    · subst yes
      obtain ⟨x,mem,call⟩ := any_ok (by
        intro x r q run
        unfold reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool
          reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool.call_mut at run
        dsimp only at run
        peel run with s _s
        peel run with b _b
        exact (congrArg Prod.snd (same run)).symm) found
      obtain ⟨y,there,gcc⟩ := noted lto
      obtain ⟨s,member,offset⟩ := labels y there
      obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨_,z,inside,spelled⟩ := (names_inside ok_ agree seen syms).2 j x at_
      refine .slim inside ?_ member (gcc_label names tables offset gcc)
      rw [← spelled]
      unfold reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool
        reject_slim_lto.closure.Insts.CoreOpsFunctionFnMutTupleShared3SymBool.call_mut at call
      dsimp only at call
      peel call with n text
      peel call with b eq
      obtain rfl : b = true := congrArg Prod.fst (same call)
      rw [← texts.c_str text]
      unfold core.array.equality.SliceArray.eq at eq
      obtain ⟨len,eq⟩ | ⟨_,eq⟩ := tested eq
      · rw [same_bytes len eq]
        simp [Std.Array.make]
        decide
      · cases same eq
    · cases same h
  · cases same h

#print axioms slim_refuses

end bald_input_parse
