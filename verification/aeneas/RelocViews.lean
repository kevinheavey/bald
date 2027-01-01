import Straight
import RelocFields
import RelocRecords

/-! Relocation tables are full 24-byte records or compact 8-byte ones. Both show the same numbers. -/
open Aeneas Aeneas.Std Result bald_reloc_records RelocFields
namespace RelocViews
set_option linter.unusedSimpArgs false

abbrev Rela := bald_elf_abi.Rela

def native (r : Rela) : Row := wide r.r_offset r.r_info r.r_addend
def compact (c : CompactRela) : Row := packed c

theorem native_inj {a b : Rela} (h : native a = native b) : a = b := by
  obtain ⟨x,y,z⟩ := wide_inj h
  cases a; cases b; simp_all

theorem decoded (c : CompactRela) :
    CompactRela.decode c = ok ⟨⟨((c.bv.setWidth 32) >>> 10).setWidth 64⟩,
      ⟨c.bv &&& RelocWord.mask⟩, ⟨c.bv.sshiftRight 48⟩⟩ := by
  straight [CompactRela.decode, CompactRela.INFO, RelocWord.mask]

theorem encoding (r : bald_elf_abi.Rela) :
    CompactRela.encode r =
    if r.r_info &&& ~~~CompactRela.INFO ||| (⟨r.r_offset.bv >>> 22⟩ : Std.U64) |||
        (⟨(r.r_addend.bv + 32768#64) >>> 16⟩ : Std.U64) != 0#u64 then ok none
    else ok (some (r.r_info ||| (⟨r.r_offset.bv <<< 10⟩ : Std.U64) ||| (⟨r.r_addend.bv <<< 48⟩ : Std.U64))) := by
  have cast (x : Std.I64) : (IScalar.hcast .U64 x).bv = x.bv := BitVec.signExtend_eq x.bv
  straight [CompactRela.encode, cast]

theorem decode_exact (c : CompactRela) : ∃ r, CompactRela.decode c = ok r ∧ native r = compact c := by
  exact ⟨_,decoded c,rfl⟩

/-- The ranges of the four fields in one word. -/
def Fits (r : Row) : Prop :=
  r.offset < 2 ^ 22 ∧ r.sym < 2 ^ 16 ∧ r.kind < 2 ^ 10 ∧ -2 ^ 15 ≤ r.addend ∧ r.addend < 2 ^ 15

theorem fits_exact (r : Rela) :
    (r.r_info &&& ~~~CompactRela.INFO ||| (⟨r.r_offset.bv >>> 22⟩ : Std.U64) |||
      (⟨(r.r_addend.bv + 32768#64) >>> 16⟩ : Std.U64) = 0#u64) ↔ Fits (native r) := by
  rw [UScalar.eq_equiv_bv_eq]
  unfold CompactRela.INFO
  exact RelocWord.fits r.r_info.bv r.r_offset.bv r.r_addend.bv

/-- Exactly the records that fit are encoded, and decoding gives the record back. -/
theorem encode_exact (r : Rela) : ∃ o, CompactRela.encode r = ok o ∧ (o.isSome = true ↔ Fits (native r)) ∧
    ∀ c, o = some c → CompactRela.decode c = ok r := by
  rw [encoding]
  split
  · rename_i tooLarge
    simp only [bne_iff_ne] at tooLarge
    refine ⟨none,rfl,?_,by simp⟩
    simp [← fits_exact,tooLarge]
  · rename_i small
    simp only [bne_iff_ne,ne_eq,not_not] at small
    refine ⟨_,rfl,by simp [← fits_exact,small],?_⟩
    intro c h
    cases Option.some.inj h
    rw [decoded]
    unfold CompactRela.INFO at small
    obtain ⟨off, info, add⟩ := RelocWord.recover r.r_info.bv r.r_offset.bv r.r_addend.bv
      ((UScalar.eq_equiv_bv_eq _ _).mp small)
    cases r
    congr 2
    · exact (UScalar.eq_equiv_bv_eq _ _).mpr off
    · exact (UScalar.eq_equiv_bv_eq _ _).mpr info
    · exact (IScalar.eq_equiv_bv_eq _ _).mpr add

/-- The numbers in a table. -/
def rows : Relocations → List Row
  | .Full s => s.val.map native
  | .Compact s => s.val.map compact

/-- A lookup in either form finds the record with the numbers at that place. -/
theorem get_exact (t : Relocations) (i : Std.Usize) : ∃ o, Relocations.get t i = ok o ∧ o.map native = (rows t)[i.val]? := by
  unfold Relocations.get
  cases t with
  | Full s =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Rela) s i = ok s.val[i.val]? := rfl
    exact ⟨s.val[i.val]?,(Straight.pass got _).trans rfl,by simp [rows]⟩
  | Compact s =>
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) s i = ok s.val[i.val]? := rfl
    simp only [got,bind_ok,rows,List.getElem?_map]
    cases s.val[i.val]? with
    | none => exact ⟨none,rfl,rfl⟩
    | some c =>
      obtain ⟨r,run,is⟩ := decode_exact c
      exact ⟨some r,(Straight.pass run _).trans rfl,by simp [is]⟩

/-- A borrowed record has the same numbers. Compact records go through the scratch space. -/
theorem at_with_scratch_exact (t : Relocations) (i : Std.Usize) (scratch : core.mem.maybe_uninit.MaybeUninit Rela)
    (inside : i.val < (rows t).length) : ∃ r scratch', Relocations.at_with_scratch t i scratch = ok (r,scratch') ∧ some (native r) = (rows t)[i.val]? := by
  unfold Relocations.at_with_scratch
  cases t with
  | Full s =>
    have lt : i.val < s.val.length := by simpa [rows] using inside
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Rela) s i = ok (some s.val[i.val]) :=
      congrArg ok (List.getElem?_eq_getElem lt)
    exact ⟨s.val[i.val],scratch,by simp only [got,bind_ok,core.option.Option.expect,ofOption],by simp [rows,lt]⟩
  | Compact s =>
    have lt : i.val < s.val.length := by simpa [rows] using inside
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice CompactRela) s i = ok (some s.val[i.val]) :=
      congrArg ok (List.getElem?_eq_getElem lt)
    obtain ⟨r,run,is⟩ := decode_exact s.val[i.val]
    refine ⟨r,some r,?_,by simp [rows,lt,is]⟩
    simp only [got,bind_ok,core.option.Option.expect,ofOption]
    refine (Straight.pass run _).trans ?_
    exact Straight.pass (x := (r,some)) rfl _

abbrev part (t : Relocations) (a b : Std.Usize) : Result (Option Relocations) :=
  Relocations.get_range (core.slice.index.SliceIndexRangeUsizeSlice Rela) (core.slice.index.SliceIndexRangeUsizeSlice CompactRela) t ⟨a,b⟩

/-- A range has the numbers of its places, and exists exactly when it lies in the table. -/
theorem get_range_exact (t : Relocations) (a b : Std.Usize) : ∃ o, part t a b = ok o ∧
    o.map rows = if a.val ≤ b.val ∧ b.val ≤ (rows t).length then some (((rows t).take b.val).drop a.val) else none := by
  unfold part Relocations.get_range
  cases t with
  | Full s =>
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,rows,List.length_map]
    by_cases h : a.val ≤ b.val ∧ b.val ≤ s.val.length
    · rw [ite_eq_left (show a ≤ b ∧ b ≤ s.length from h),ite_eq_left h]
      refine ⟨_,by simp only [bind_ok,core.option.Option.map]; exact Straight.pass (x := Relocations.Full _) rfl _,?_⟩
      simp [rows,List.slice,List.map_drop,List.map_take,List.drop_take]
    · rw [ite_eq_right (show ¬ (a ≤ b ∧ b ≤ s.length) from h),ite_eq_right h]
      exact ⟨none,by simp only [bind_ok,core.option.Option.map],rfl⟩
  | Compact s =>
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,rows,List.length_map]
    by_cases h : a.val ≤ b.val ∧ b.val ≤ s.val.length
    · rw [ite_eq_left (show a ≤ b ∧ b ≤ s.length from h),ite_eq_left h]
      refine ⟨_,by simp only [bind_ok,core.option.Option.map]; exact Straight.pass (x := Relocations.Compact _) rfl _,?_⟩
      simp [rows,List.slice,List.map_drop,List.map_take,List.drop_take]
    · rw [ite_eq_right (show ¬ (a ≤ b ∧ b ≤ s.length) from h),ite_eq_right h]
      exact ⟨none,by simp only [bind_ok,core.option.Option.map],rfl⟩

/-- The numbers an iterator has yet to give. -/
def left : iter.Iter → List Row
  | .Full i => (i.slice.val.drop i.i).map native
  | .Compact i => (i.slice.val.drop i.i).map compact

theorem iter_exact (t : Relocations) : ∃ i, Relocations.iter t = ok i ∧ left i = rows t := by
  unfold Relocations.iter
  cases t with
  | Full s => exact ⟨.Full ⟨s,0⟩,Straight.pass (x := (⟨s,0⟩ : core.slice.iter.Iter _)) rfl _,by simp [left,rows]⟩
  | Compact s => exact ⟨.Compact ⟨s,0⟩,Straight.pass (x := (⟨s,0⟩ : core.slice.iter.Iter _)) rfl _,by simp [left,rows]⟩

abbrev next := iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
abbrev next_back := iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorRela.next_back

theorem front {T : Type} (i : core.slice.iter.Iter T) : ∃ o j, core.slice.iter.IteratorSliceIter.next i = ok (o,j) ∧
    o = (i.slice.val.drop i.i).head? ∧ j.slice.val.drop j.i = (i.slice.val.drop i.i).tail := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases h : i.i < i.slice.val.length
  · rw [dite_eq_left (show i.i < i.slice.len by simpa using h)]
    exact ⟨_,_,rfl,by rw [List.head?_drop,List.getElem?_eq_getElem h]; rfl,by simp⟩
  · rw [dite_eq_right (show ¬ i.i < i.slice.len by simpa using h)]
    have : i.slice.val.drop i.i = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨_,_,rfl,by simp [this],by simp [this]⟩

theorem back {T : Type} (i : core.slice.iter.Iter T) : ∃ o j, core.slice.iter.IteratorSliceIter.next_back i = ok (o,j) ∧
    o = (i.slice.val.drop i.i).getLast? ∧ j.slice.val.drop j.i = (i.slice.val.drop i.i).dropLast := by
  by_cases h : i.i < i.slice.val.length
  · obtain ⟨⟨o,j⟩,run,a,b,c⟩ := Straight.result (core.slice.iter.IteratorSliceIter.next_back.spec i h)
    refine ⟨o,j,run,?_,?_⟩
    · change o = _ at a
      rw [a,List.getLast?_drop]; simp [h]
    · change j.slice.val = _ at b
      change j.i = _ at c
      rw [b,c,List.dropLast_eq_take,List.length_drop,List.drop_take]
      congr 1; omega
  · unfold core.slice.iter.IteratorSliceIter.next_back
    rw [dite_eq_right h]
    have : i.slice.val.drop i.i = [] := List.drop_eq_nil_of_le (by omega)
    exact ⟨_,_,rfl,by simp [this],by simp [this]⟩

/-- `next` gives the first record left. -/
theorem next_exact (i : iter.Iter) : ∃ o j, next i = ok (o,j) ∧ o.map native = (left i).head? ∧ left j = (left i).tail := by
  unfold next iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
  cases i with
  | Full i =>
    obtain ⟨o,j,run,a,b⟩ := front i
    refine ⟨o,.Full j,(Straight.pass run _).trans ?_,by simp only [left,List.head?_map,a],by simp only [left,b,List.map_tail]⟩
    cases o with
    | none => exact Straight.pass (x := (none : Option Rela)) rfl _
    | some r => exact Straight.pass (x := some r) rfl _
  | Compact i =>
    obtain ⟨o,j,run,a,b⟩ := front i
    cases o with
    | none =>
      refine ⟨none,.Compact j,(Straight.pass run _).trans ?_,by simp only [left,List.head?_map,← a,Option.map],by simp only [left,b,List.map_tail]⟩
      exact Straight.pass (x := (none : Option Rela)) rfl _
    | some c =>
      obtain ⟨r,decode,is⟩ := decode_exact c
      refine ⟨some r,.Compact j,(Straight.pass run _).trans ?_,by simp only [left,List.head?_map,← a,Option.map,is],by simp only [left,b,List.map_tail]⟩
      exact Straight.pass (x := some r) (Straight.pass decode _) _

/-- `next_back` gives the last record left. -/
theorem next_back_exact (i : iter.Iter) :
    ∃ o j, next_back i = ok (o,j) ∧ o.map native = (left i).getLast? ∧ left j = (left i).dropLast := by
  unfold next_back iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorRela.next_back
  cases i with
  | Full i =>
    obtain ⟨o,j,run,a,b⟩ := back i
    refine ⟨o,.Full j,(Straight.pass run _).trans ?_,by simp only [left,List.getLast?_map,a],by simp only [left,b,List.map_dropLast]⟩
    cases o with
    | none => exact Straight.pass (x := (none : Option Rela)) rfl _
    | some r => exact Straight.pass (x := some r) rfl _
  | Compact i =>
    obtain ⟨o,j,run,a,b⟩ := back i
    cases o with
    | none =>
      refine ⟨none,.Compact j,(Straight.pass run _).trans ?_,by simp only [left,List.getLast?_map,← a,Option.map],by simp only [left,b,List.map_dropLast]⟩
      exact Straight.pass (x := (none : Option Rela)) rfl _
    | some c =>
      obtain ⟨r,decode,is⟩ := decode_exact c
      refine ⟨some r,.Compact j,(Straight.pass run _).trans ?_,by simp only [left,List.getLast?_map,← a,Option.map,is],by simp only [left,b,List.map_dropLast]⟩
      exact Straight.pass (x := some r) (Straight.pass decode _) _

#print axioms decode_exact
#print axioms encode_exact
#print axioms get_exact
#print axioms at_with_scratch_exact
#print axioms get_range_exact
#print axioms iter_exact
#print axioms next_exact
#print axioms next_back_exact

end RelocViews
