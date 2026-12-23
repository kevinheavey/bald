import ParseBytes
import LinkReferenceTables

/-! The ELF header and the section table of an object. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A table of records at this place of the file. -/
structure TableAt {N : Std.Usize} (d : Slice Std.U8) (p : Nat) (t : bald_binary_read.FixedRecordTable N) : Prop where
  fits : p + t.len.val * N.val ≤ d.val.length
  bytes : t.bytes.val = field d.val p (t.len.val * N.val)

theorem table_ok {N : Std.Usize} {d : Slice Std.U8} {off n : Std.Usize} {t}
    (h : bald_binary_read.FixedRecordTable.new N d off n = ok (some t)) : t.len = n ∧ TableAt d off.val t := by
  unfold bald_binary_read.FixedRecordTable.new at h
  split at h
  · reject h
  peel h with o stop
  pick h with z e
  subst e
  peel h with s cut
  obtain rfl := Option.some.inj (same h)
  unfold bald_binary_read.array_end at stop
  peel stop with o size
  pick stop with total e
  subst e
  obtain ⟨sum,le⟩ := range_ok stop
  have times := Usize.checked_mul_bv_spec n N
  simp only [lift,ok.injEq] at size
  rw [size] at times
  simp at times
  obtain ⟨_,_,eq⟩ := cut_ok cut
  refine ⟨rfl,⟨by dsimp only; omega,?_⟩⟩
  rw [eq]
  congr 1
  dsimp only
  omega

theorem row_ok {N : Std.Usize} {d : Slice Std.U8} {p : Nat} {t : bald_binary_read.FixedRecordTable N}
    (at_ : TableAt d p t) {i : Std.Usize} {r} (h : bald_binary_read.FixedRecordTable.get t i = ok (some r)) :
    i.val < t.len.val ∧ At d (p + i.val * N.val) r := by
  unfold bald_binary_read.FixedRecordTable.get at h
  split at h
  · reject h
  rename_i lt
  have lt : i.val < t.len.val := by scalar_tac
  peel h with k mul
  have room : i.val * N.val + N.val ≤ t.len.val * N.val := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ lt
  have k_ : k.val = i.val * N.val := by
    have := at_.fits
    product mul in_slice d
  obtain ⟨le,eq⟩ := record_ok h
  refine ⟨lt,by have := at_.fits; omega,?_⟩
  rw [eq,at_.bytes,field_field _ _ _ _ _ (by omega),k_]

theorem rows_ok {d : Slice Std.U8} {off : Std.Usize} {n : Std.U16} {t} (start : off.val ≠ 0)
    (h : bald_elf64_view.section_records d off n = ok (.Ok t)) : TableAt d off.val t ∧
      t.len.val = if n.val = 0 then number (bytes d.val) (off.val+32) 8 else n.val := by
  have direct {m : Std.Usize} {o} (made : bald_binary_read.FixedRecordTable.new 64#usize d off m = ok o)
      (h : core.option.Option.ok_or o bald_elf64_view.Error.SectionHeadersOutOfBounds = ok (.Ok t)) :
      t.len = m ∧ TableAt d off.val t := by
    obtain rfl := supplied h
    exact table_ok made
  unfold bald_elf64_view.section_records at h
  split at h
  · rename_i zero
    split at h
    · peel h with o first
      peel h with r some_
      pass h with fr e
      subst e
      peel h with i size
      peel h with r1 fits
      peel h with r2 kept
      pass h with m e
      subst e
      peel h with o1 made
      obtain ⟨len,at_⟩ := direct made h
      obtain rfl := supplied some_
      obtain rfl := mapped kept
      refine ⟨at_,?_⟩
      rw [len,usize_ok fits,u64_ok (record_ok first) size]
      simp [zero]
    · rename_i none_
      have : off.val = 0 := by simpa using none_
      omega
  · rename_i some_
    peel h with m same_
    peel h with o made
    obtain ⟨len,at_⟩ := direct made h
    refine ⟨at_,?_⟩
    rw [len,← same same_]
    have : n.val ≠ 0 := by scalar_tac
    simp only [this,ite_false,core.convert.num.FromUsizeU16.from_val_eq]

theorem names_index {d : Slice Std.U8} {p : Nat} {t : bald_binary_read.FixedRecordTable 64#usize}
    (at_ : TableAt d p t) (some_ : t.len.val ≠ 0) {n : Std.U16} {i}
    (h : bald_elf64_view.section_name_index t n = ok i) :
    i.val = if n.val = 0xffff then number (bytes d.val) (p+40) 4 else n.val := by
  have wide : (bald_elf_types.SHN_XINDEX).val = 0xffff := by simp [bald_elf_types.SHN_XINDEX]
  unfold bald_elf64_view.section_name_index at h
  split at h
  · rename_i eq
    peel h with o first
    cases o with
    | none =>
      unfold bald_binary_read.FixedRecordTable.get at first
      split at first
      · scalar_tac
      · peel first with k mul
        have := record_none first
        have : k.val = (0#usize : Std.Usize).val * (64#usize : Std.Usize).val := by product mul in_slice d
        have size : t.bytes.val.length = t.len.val * 64 := by
          rw [at_.bytes]
          have := at_.fits
          simp [field] at this ⊢
          omega
        simp at *
        omega
    | some r =>
      obtain ⟨_,here⟩ := row_ok at_ first
      simp only [core.option.Option.map_or] at h
      simp only [bald_elf64_view.section_name_index.closure.Insts.CoreOpsFunctionFnOnceTupleFixedRecord164Usize.call_once] at h
      peel h with l link
      rw [eq,wide,← same h,widened,u32_ok here link]
      simp
  · rename_i ne
    have : n.val ≠ 0xffff := fun e => ne (UScalar.eq_of_val_eq (e.trans wide.symm))
    rw [← same h]
    simp only [this,ite_false,core.convert.num.FromUsizeU16.from_val_eq]

/-- The string table begins and ends with a NUL. -/
def Bounded (l : List Std.U8) : Prop := l.head? = some 0#u8 ∧ l.getLast? = some 0#u8

theorem bounded_ok {s : Slice Std.U8} (h : bald_binary_read.nul_strings.nul_bounded s = ok true) : Bounded s.val := by
  unfold bald_binary_read.nul_strings.nul_bounded at h
  peel h with a first
  peel h with b one
  need h with yes
  peel h with c last
  subst yes
  simp only [core.slice.Slice.last] at last
  have first : a = s.val.head? := by
    simp only [core.slice.Slice.first] at first
    exact (same first).symm
  have last := same last
  constructor
  · rw [← first]
    cases a <;> simp [core.option.Option.is_some_and,
      bald_binary_read.nul_strings.nul_bounded.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once] at one ⊢
    exact one
  · rw [last]
    cases c <;> simp [core.option.Option.is_some_and,
      bald_binary_read.nul_strings.nul_bounded.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once] at h ⊢
    exact h

/-- The section names: those of the section that the header names, or only
the empty name. -/
def NamesAt (d : Slice Std.U8) (shoff count index : Nat) (names : Slice Std.U8) : Prop :=
  if index = 0 then names.val = [0#u8] else
    let p := shoff + index*64
    index < count ∧ number (bytes d.val) (p+4) 4 = 3 ∧
      number (bytes d.val) (p+24) 8 + number (bytes d.val) (p+32) 8 ≤ d.val.length ∧
      names.val = field d.val (number (bytes d.val) (p+24) 8) (number (bytes d.val) (p+32) 8) ∧ Bounded names.val

theorem range_of {d : Slice Std.U8} {p : Nat} {hd : bald_elf64_view.SectionHeader} (at_ : At d p hd.record) {n r}
    (h : bald_elf64_view.SectionHeader.file_range hd n = ok (some r)) :
    r.start.val = number (bytes d.val) (p+24) 8 ∧
      r.end.val = number (bytes d.val) (p+24) 8 + number (bytes d.val) (p+32) 8 := by
  unfold bald_elf64_view.SectionHeader.file_range at h
  peel h with i off
  peel h with r0 fits
  peel h with o kept
  pick h with x e
  subst e
  peel h with j size
  peel h with r1 fits1
  peel h with o1 kept1
  pick h with y e
  subst e
  cases r0 <;> simp at kept
  cases r1 <;> simp at kept1
  subst kept kept1
  peel h with o2 sum
  peel h with o3 kept2
  pick h with z e
  subst e
  have := same h
  cases this
  have a := u64_ok at_ off
  have b := u64_ok at_ size
  simp at a b
  cases o2 with
  | none => simp [core.option.Option.filter] at kept2
  | some w =>
    simp only [core.option.Option.filter] at kept2
    peel kept2 with keep test
    have := same kept2
    split at this <;> cases this
    refine ⟨by dsimp only; rw [usize_ok fits,a],by dsimp only; rw [added sum,usize_ok fits,usize_ok fits1,a,b]⟩

theorem names_ok {d : Slice Std.U8} {p : Nat} {t : bald_binary_read.FixedRecordTable 64#usize}
    (at_ : TableAt d p t) {i names} (h : bald_elf64_view.section_name_table d t i = ok (.Ok names)) :
    NamesAt d p t.len.val i.val names := by
  unfold bald_elf64_view.section_name_table at h
  unfold NamesAt
  split at h
  · rename_i zero
    have := same h
    cases this
    simp [zero,bald_binary_read.nul_strings.EMPTY_NAMES]
  · rename_i ne
    have ne : i.val ≠ 0 := by scalar_tac
    simp only [ne,ite_false]
    peel h with o got
    peel h with count_ _c
    peel h with r0 some_
    pass h with fr e
    subst e
    obtain rfl := supplied some_
    obtain ⟨lt,here⟩ := row_ok at_ got
    peel h with hd made
    obtain rfl := same made
    peel h with ty kind
    skip h with str
    peel h with o1 range
    peel h with r1 some_
    pass h with r e
    subst e
    obtain rfl := supplied some_
    peel h with s cut
    peel h with b test
    need h with yes
    subst yes
    have := same h
    cases this
    have kind := u32_ok here kind
    obtain ⟨from_,to_⟩ := range_of (p := p+i.val*64) here range
    obtain ⟨le,fits,eq⟩ := cut_ok cut
    have size : r.end.val - r.start.val = number (bytes d.val) (p+i.val*64+32) 8 := by omega
    rw [size,from_] at eq
    refine ⟨lt,?_,by omega,eq,bounded_ok test⟩
    have : ty.val = (bald_elf_types.SHT_STRTAB).val := by simpa using str
    rw [this] at kind
    simp [bald_elf_types.SHT_STRTAB] at kind
    omega

/-- What a parsed view says about the file. -/
structure ViewOf (d : Slice Std.U8) (v : bald_elf64_view.Elf64View) : Prop where
  start : v.section_table_offset.val = number (bytes d.val) 40 8
  table : TableAt d (number (bytes d.val) 40 8) v.section_headers
  count : v.section_headers.len.val = Relr.Elf.Objects.sectionCount (bytes d.val)
  names : NamesAt d (number (bytes d.val) 40 8) (Relr.Elf.Objects.sectionCount (bytes d.val))
    (Relr.Elf.Objects.sectionNames (bytes d.val)) v.section_names

theorem view_ok {d : Slice Std.U8} {v} (start : number (bytes d.val) 40 8 ≠ 0)
    (some_ : Relr.Elf.Objects.sectionCount (bytes d.val) ≠ 0)
    (h : bald_elf64_view.Elf64View.parse (σ := σ) d = ok (.Ok v)) : ViewOf d v := by
  unfold bald_elf64_view.Elf64View.parse at h
  peel h with o first
  peel h with r got
  pass h with fr e
  subst e
  obtain rfl := supplied got
  have at_ := record_ok first
  peel h with a ha
  peel h with s hs
  peel h with b hb
  skip h with n1
  peel h with i1 h1
  skip h with n2
  peel h with i2 h2
  skip h with n3
  peel h with i3 h3
  skip h with n4
  peel h with i4 h4
  skip h with n5
  peel h with i5 h5
  skip h with n6
  peel h with off hoff
  peel h with r1 fits
  peel h with r2 kept
  pass h with x e
  subst e
  obtain rfl := mapped kept
  have off_ : x.val = number (bytes d.val) 40 8 := by
    rw [usize_ok fits,u64_ok at_ hoff]
    simp
  have ne : ¬x = 0#usize := by scalar_tac
  have some' : (x != 0#usize) = true := by simpa using ne
  peel h with sz hsz
  rw [ite_eq_left some'] at h
  peel h with w1 _w1
  peel h with w2 _w2
  skip h with n7
  peel h with n hn
  rw [ite_eq_right ne,ite_eq_left some'] at h
  skip h with n8
  peel h with r3 records
  pass h with t e
  subst e
  peel h with k hk
  peel h with idx hidx
  peel h with r4 names
  pass h with nm e
  subst e
  peel h with m1 _m1
  peel h with m2 _m2
  have := same h
  cases this
  obtain ⟨table,len⟩ := rows_ok (by omega) records
  have n_ := u16_ok at_ hn
  have k_ := u16_ok at_ hk
  simp at n_ k_
  have count : t.len.val = Relr.Elf.Objects.sectionCount (bytes d.val) := by
    rw [len,Relr.Elf.Objects.sectionCount,off_,n_]
    simp
  rw [off_] at table
  refine ⟨off_,table,count,?_⟩
  have found := names_ok table names
  rw [names_index table (by omega) hidx,k_] at found
  rw [← count]
  simpa [Relr.Elf.Objects.sectionNames] using found

#print axioms names_index

end bald_input_parse
