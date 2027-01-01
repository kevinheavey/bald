import EhField

/-! The fields of an FDE. Each is where its CIE's encodings place it, and all are in the record. -/
open Aeneas Aeneas.Std Result bald_elf_replace_eh
namespace EhParse
open EhField RelativeWord
set_option linter.unusedSimpArgs false

abbrev Cie := bald_eh_frame_read.augmentation.Cie

/-- What the LEB128 reader finds at an offset: the value if there is one, and where it ends. -/
abbrev Reader := Slice Std.U8 → Std.Usize → Option Std.U64 × Std.Usize

/-- The reader, which `LebUnsigned` proves to be LEB128's, stops in its input. -/
structure Reads (leb : Reader) : Prop where
  runs : ∀ d a, uleb d a = ok (leb d a)
  forward : ∀ (d : Slice Std.U8) (a : Std.Usize) v, (leb d a).1 = some v → a.val < (leb d a).2.val
  stops : ∀ (d : Slice Std.U8) (a : Std.Usize) v, (leb d a).1 = some v → (leb d a).2.val ≤ d.val.length

def size (encoding : Nat) : Option Nat := (form encoding).map (·.1)

theorem width_ok (e : Std.U8) : ∃ w, width e = ok w ∧ w.map (·.val) = size e.val := by
  have low := nibble e
  unfold width
  simp only [lift,bind_ok,size]
  generalize e &&& 15#u8 = k at low
  split
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 0 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 4 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 12 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 2 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 10 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 3 from low.symm]⟩
  · exact ⟨_,rfl,by simp [form,show e.val % 16 = 11 from low.symm]⟩
  · rename_i a b c d e' f g
    exact ⟨none,rfl,by simp [no_form low d e' f g a b c]⟩

/-- The start of a section. -/
def upto (s : Slice Std.U8) (k : Nat) : Slice Std.U8 :=
  .from (s.val.slice 0 k) (by have := s.property; simp only [List.slice,List.length_take,List.length_drop]; omega)

theorem upto_val (s : Slice Std.U8) (k : Nat) : (upto s k).val = s.val.take k := by simp [upto,List.slice]

theorem upto_ok (s : Slice Std.U8) (k : Std.Usize) (le : k.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨k⟩ = ok (upto s k.val) := by
  simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,le,upto]

/-- A pointer of this encoding, which starts at an offset, ends in the input. -/
def Skips (leb : Reader) (d : Slice Std.U8) (a : Std.Usize) (e : Nat) : Prop :=
  if e % 16 = 1 ∨ e % 16 = 9 then ∃ v, (leb d a).1 = some v else ∃ w, size e = some w ∧ a.val + w ≤ d.val.length

theorem skip_ok {leb : Reader} (reads : Reads leb) (d : Slice Std.U8) (a : Std.Usize) (e : Std.U8) :
    ∃ o m, skip_encoded d a e = ok (o,m) ∧ (o = .Ok () ↔ Skips leb d a e.val) := by
  have low := nibble e
  have most := d.property
  unfold skip_encoded
  simp only [lift,bind_ok]
  generalize e &&& 15#u8 = k at low
  have variable_ (h : e.val % 16 = 1 ∨ e.val % 16 = 9) : ∃ o m, (do
      let (o,at1) ← uleb d a
      let r ← core.option.Option.ok_or o bald_failure.Failure.Malformed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (),at1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit
          (core.convert.FromSame bald_failure.Failure) residual
        ok (r1,at1)) = ok (o,m) ∧ (o = .Ok () ↔ Skips leb d a e.val) := by
    rw [Skips,ite_eq_left h,reads.runs]
    simp only [bind_ok,uncurry]
    cases r : (leb d a).1 with
    | none => exact ⟨.Err .Malformed,_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]; rfl,by simp⟩
    | some v => exact ⟨.Ok (),_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]; rfl,by simp⟩
  split
  · exact variable_ (.inl low.symm)
  · exact variable_ (.inr low.symm)
  · rename_i one nine
    have not_ : ¬(e.val % 16 = 1 ∨ e.val % 16 = 9) := by
      rintro (h | h)
      · exact one (UScalar.eq_of_val_eq (low.trans h))
      · exact nine (UScalar.eq_of_val_eq (low.trans h))
    rw [Skips,ite_eq_right not_]
    obtain ⟨w,run,is⟩ := width_ok e
    rw [← is]
    cases w with
    | none => exact ⟨.Err .Malformed,a,by simp [run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],by simp⟩
    | some w =>
      have spec := Std.Usize.checked_add_bv_spec a w
      cases c : Usize.checked_add a w with
      | none =>
        rw [c] at spec; simp only at spec
        refine ⟨.Err .DoesNotFit,a,by simp [run,c,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from],?_⟩
        simp only [Option.map_some,Option.some.injEq,exists_eq_left',reduceCtorEq,false_iff]
        scalar_tac
      | some b =>
        rw [c] at spec; simp only at spec
        have bv : b.val = a.val + w.val := by scalar_tac
        have got : ∃ g, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨b⟩ = ok g ∧
            (g.isSome = decide (b.val ≤ d.val.length)) := by
          by_cases le : b.val ≤ d.val.length
          · exact ⟨some (upto d b.val),by
              simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,le,upto],by simp [le]⟩
          · exact ⟨none,by simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,le],by simp [le]⟩
        obtain ⟨g,take,there⟩ := got
        refine ⟨if b.val ≤ d.val.length then .Ok () else .Err .Malformed,b,?_,?_⟩
        · by_cases le : b.val ≤ d.val.length <;>
            simp [run,c,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,take,there,core.bool.Bool.then_some,le]
        · simp only [Option.map_some,Option.some.injEq,exists_eq_left',← bv]
          split <;> simp_all

/-- What an FDE at `at_` that ends at `stop` must hold, `w` being the width of its address and range. An augmentation starts
with its length, and holds the pointer to the exception table if the function has one. -/
def Holds (leb : Reader) (data : Slice Std.U8) (at_ stop : Nat) (cie : Cie) (w : Nat) (lsda : Option (Std.Usize × Std.U8)) : Prop :=
  size cie.fde.val = some w ∧ at_ + 8 + 2 * w ≤ stop ∧
  if cie.augmented = true then ∃ (a : Std.Usize) (len : Std.U64), a.val = at_ + 8 + 2 * w ∧
      (leb (upto data stop) a).1 = some len ∧ (leb (upto data stop) a).2.val + len.val ≤ stop ∧
      lsda = (cie.lsda.filter fun e => decide (e.val ≠ 255 ∧ 0 < len.val)).map (fun e => ((leb (upto data stop) a).2,e)) ∧
      ∀ p ∈ lsda, Skips leb (upto data ((leb (upto data stop) a).2.val + len.val)) p.1 p.2.val
  else lsda = none

theorem parse_exact {leb : Reader} (reads : Reads leb) (data : Slice Std.U8) (at_ stop cie_at : Std.Usize) (cie : Cie)
    (order : at_.val + 8 ≤ stop.val) (inner : stop.val ≤ data.val.length) :
    ∃ r, parse_fde data at_ stop cie_at cie = ok r ∧ match r with
      | .Ok f => f.start = at_ ∧ f.end = stop ∧ f.cie = cie_at ∧ f.encoding = cie.fde ∧ f.begin.val = at_.val + 8 ∧
          ∃ w, f.range.val = at_.val + 8 + w ∧ Holds leb data at_.val stop.val cie w f.lsda
      | .Err _ => ∀ w lsda, ¬Holds leb data at_.val stop.val cie w lsda := by
  have most := data.property
  obtain ⟨b,b1,b2,bv⟩ := Straight.plusSize at_ 8#usize (by scalar_tac)
  replace bv : b.val = at_.val + 8 := bv
  obtain ⟨w,run,is⟩ := width_ok cie.fde
  cases w with
  | none =>
    refine ⟨.Err (toStr "an FDE address encoding is not fixed-width"),?_,?_⟩
    · simp [parse_fde,b1,b2,lift,run,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · intro w lsda h
      have := is.trans h.1; simp at this
  | some w =>
    simp only [Option.map_some] at is
    have small : 0 < w.val ∧ w.val ≤ 8 := by
      have := is.symm
      simp only [size,form] at this
      split at this <;> simp at this <;> omega
    have two : (2#usize : Std.Usize).val = 2 := rfl
    have one {w' lsda} (h : Holds leb data at_.val stop.val cie w' lsda) : w' = w.val := Option.some.inj (h.1.symm.trans is.symm)
    obtain ⟨i,i1,i2,iv⟩ := Straight.minusSize stop b (by omega)
    obtain ⟨j,j1,j2,jv⟩ := Straight.timesSize 2#usize w (by rw [two]; scalar_tac)
    rw [two] at jv
    have lt : i < j ↔ stop.val < at_.val + 8 + 2 * w.val := by rw [UScalar.lt_equiv,iv,jv,bv]; omega
    by_cases short : stop.val < at_.val + 8 + 2 * w.val
    · refine ⟨.Err (toStr "an FDE is shorter than its address and range fields"),?_,?_⟩
      · simp only [parse_fde,b1,b2,lift,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,i1,i2,j1,j2,
          ite_eq_left (lt.mpr short)]
      · intro w' lsda h
        obtain rfl := one h
        have := h.2.1; omega
    obtain ⟨c,c1,c2,cv⟩ := Straight.plusSize b w (by omega)
    obtain ⟨a,a1,a2,av⟩ := Straight.plusSize c w (by omega)
    have aw : a.val = at_.val + 8 + 2 * w.val := by omega
    have bad (m : Str) (h : ∀ w' lsda, ¬Holds leb data at_.val stop.val cie w' lsda) : ∃ r : core.result.Result Fde Str, ok (.Err m) = ok r ∧ match r with
      | .Ok f => f.start = at_ ∧ f.end = stop ∧ f.cie = cie_at ∧ f.encoding = cie.fde ∧ f.begin.val = at_.val + 8 ∧
          ∃ w, f.range.val = at_.val + 8 + w ∧ Holds leb data at_.val stop.val cie w f.lsda
      | .Err _ => ∀ w lsda, ¬Holds leb data at_.val stop.val cie w lsda := ⟨_,rfl,h⟩
    have good (lsda : Option (Std.Usize × Std.U8)) (h : Holds leb data at_.val stop.val cie w.val lsda) :
        ∃ r : core.result.Result Fde Str, ok (.Ok ⟨at_,stop,cie_at,b,c,cie.fde,lsda⟩) = ok r ∧ match r with
      | .Ok f => f.start = at_ ∧ f.end = stop ∧ f.cie = cie_at ∧ f.encoding = cie.fde ∧ f.begin.val = at_.val + 8 ∧
          ∃ w, f.range.val = at_.val + 8 + w ∧ Holds leb data at_.val stop.val cie w f.lsda
      | .Err _ => ∀ w lsda, ¬Holds leb data at_.val stop.val cie w lsda :=
      ⟨_,rfl,rfl,rfl,rfl,rfl,bv,w.val,by simp only [cv,bv],h⟩
    simp only [parse_fde,b1,b2,lift,run,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,i1,i2,j1,j2,
      ite_eq_right (mt lt.mp short),c1,c2,a1,a2]
    by_cases aug : cie.augmented = true
    · simp only [ite_eq_left aug,upto_ok data stop inner,reads.runs,uncurry,bind_ok]
      have whole : (upto data stop.val).val.length = stop.val := by rw [upto_val]; simp; omega
      have there {w' lsda} (h : Holds leb data at_.val stop.val cie w' lsda) : ∃ (len : Std.U64),
          (leb (upto data stop.val) a).1 = some len ∧ (leb (upto data stop.val) a).2.val + len.val ≤ stop.val ∧
          lsda = (cie.lsda.filter fun e => decide (e.val ≠ 255 ∧ 0 < len.val)).map (fun e => ((leb (upto data stop.val) a).2,e)) ∧
          ∀ p ∈ lsda, Skips leb (upto data ((leb (upto data stop.val) a).2.val + len.val)) p.1 p.2.val := by
        obtain rfl := one h
        have h := h.2.2
        rw [ite_eq_left aug] at h
        obtain ⟨a',len,v,h⟩ := h
        obtain rfl : a' = a := UScalar.eq_of_val_eq (by omega)
        exact ⟨len,h⟩
      have stops := reads.stops (upto data stop.val) a
      rw [whole] at stops
      cases r : (leb (upto data stop.val) a).1 with
      | none =>
        simp only [bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        refine bad _ fun w' lsda h => ?_
        obtain ⟨_,h,_⟩ := there h
        rw [r] at h; cases h
      | some len =>
        have near := stops _ r
        rw [r] at there
        simp only [Option.some.injEq,exists_eq_left'] at there
        generalize leb_ : (leb (upto data stop.val) a).2 = n at near there ⊢
        obtain ⟨x,conv,ok_,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec len)
        by_cases room : len.val ≤ Std.Usize.max
        · obtain ⟨x,rfl,xv⟩ := ok_ room
          obtain ⟨k,k1,k2,kv⟩ := Straight.minusSize stop n near
          simp only [bind_ok,bind_tc_ok,conv,core.result.Result.map_err,k1,k2]
          by_cases over : x > k
          · simp only [ite_eq_left over]
            refine bad _ fun w' lsda h => ?_
            obtain ⟨h,_⟩ := there h
            have : k.val < x.val := over
            omega
          have fits : n.val + x.val ≤ stop.val := by
            have : ¬k.val < x.val := over
            omega
          obtain ⟨m,m1,m2,mv⟩ := Straight.plusSize n x (by omega)
          rw [← xv,← mv] at there
          have holds (lsda) (h1 : lsda = (cie.lsda.filter fun e => decide (e.val ≠ 255 ∧ 0 < len.val)).map (fun e => (n,e)))
              (h2 : ∀ p ∈ lsda, Skips leb (upto data m.val) p.1 p.2.val) : Holds leb data at_.val stop.val cie w.val lsda := by
            refine ⟨is.symm,by omega,?_⟩
            rw [ite_eq_left aug]
            refine ⟨a,len,aw,r,by rw [leb_]; omega,by rw [leb_]; exact h1,?_⟩
            rw [leb_,← xv,← mv]; exact h2
          simp only [ite_eq_right over,m1,m2,bind_ok]
          have pick : core.option.Option.filter parse_fde.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool cie.lsda x =
              ok (cie.lsda.filter fun e => decide (e.val ≠ 255 ∧ 0 < x.val)) := by
            cases cie.lsda with
            | none => rfl
            | some e =>
              have omit_ : e = OMIT ↔ e.val = 255 := by
                unfold OMIT; exact ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
              by_cases o : e.val = 255 <;>
                simp [core.option.Option.filter,parse_fde.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2U8Bool.call_once,omit_,o,
                  Option.filter]
          rw [xv] at pick
          simp only [pick,bind_ok,bind_tc_ok]
          rw [xv] at there
          cases f : cie.lsda.filter fun e => decide (e.val ≠ 255 ∧ 0 < len.val) with
          | none => exact good none (holds none (by rw [f]; rfl) (by simp))
          | some e =>
            obtain ⟨o,m',skip,tells⟩ := skip_ok reads (upto data m.val) n e
            simp only [upto_ok data m (by omega),bind_ok,skip,uncurry]
            cases o with
            | Ok u =>
              simp only [bind_ok,bind_tc_ok,core.result.Result.map_err]
              exact good _ (holds (some (n,e)) (by rw [f]; rfl) (by
                intro p h; obtain rfl := Option.some.inj h; exact tells.mp rfl))
            | Err e' =>
              simp only [bind_ok,bind_tc_ok,core.result.Result.map_err,parse_fde.closure_2.Insts.CoreOpsFunctionFnOnceTupleFailureShared1Str.call_once,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
              refine bad _ fun w' lsda h => ?_
              obtain ⟨_,l,h⟩ := there h
              rw [f] at l
              have := tells.mpr (h (n,e) (by rw [l]; rfl))
              cases this
        · simp only [bind_ok,bind_tc_ok,conv,big (by omega),core.result.Result.map_err,
            parse_fde.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorShared1Str.call_once,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          refine bad _ fun w' lsda h => ?_
          obtain ⟨h,_⟩ := there h
          have := stop.hmax
          scalar_tac
    · simp only [ite_eq_right aug]
      exact good none ⟨is.symm,by omega,by rw [ite_eq_right aug]⟩

/-- The pointer to the exception table shares no byte with the address and the range. -/
theorem table_apart {leb : Reader} (reads : Reads leb) {data : Slice Std.U8} {at_ stop : Nat} {cie : Cie} {w : Nat}
    {lsda : Option (Std.Usize × Std.U8)} (h : Holds leb data at_ stop cie w lsda) : ∀ p ∈ lsda, at_ + 8 + 2 * w < p.1.val := by
  obtain ⟨_,_,h⟩ := h
  intro p m
  split at h
  · obtain ⟨a,len,av,r,_,l,_⟩ := h
    rw [l] at m
    obtain ⟨e,_,rfl⟩ := Option.map_eq_some_iff.mp m
    have := reads.forward _ _ _ r
    simp only; omega
  · rw [h] at m; cases m

#print axioms parse_exact
#print axioms table_apart

end EhParse
