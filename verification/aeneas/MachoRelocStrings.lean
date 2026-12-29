import MachoTargets

/-! When an offset from a symbol leads to another string.

Bald cuts a section of strings into pieces and places each on its own. An offset from a string can then lead to a place that belongs to another
piece. One past the end of the symbol's own string it does not, though the next string starts there. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open MachoTargets (Object Sect at_vec type_is)
namespace MachoRelocStrings
set_option linter.unusedSimpArgs false

/-- No string ends in the bytes from `k` on, save at the last one. -/
def Last (bytes : List Std.U8) (k : Nat) : Prop := ∀ i, k ≤ i → i+1 < bytes.length → bytes[i]? ≠ some 0#u8

instance (bytes : List Std.U8) (k : Nat) : Decidable (Last bytes k) :=
  decidable_of_iff (∀ i < bytes.length, k ≤ i → i+1 < bytes.length → bytes[i]? ≠ some 0#u8)
    ⟨fun h i a b => h i (by omega) a b,fun h i _ => h i⟩

/-- The offset stays with the string that holds the address `a`: it leads into the same piece, or to the end of that string. -/
def Stays (s : Sect) (bytes : List Std.U8) (a t : Nat) : Prop :=
  s.addr.val ≤ t ∧ (t < s.addr.val+s.size.val ∨ t = s.addr.val+s.size.val ∧ Last bytes (a-s.addr.val))

private theorem ends_last (rest : List Std.U8) :
    (rest.findIdx (fun b => decide (b = 0#u8)) < rest.length → rest.findIdx (fun b => decide (b = 0#u8)) + 1 = rest.length) ↔ Last rest 0 := by
  constructor
  · intro ends i _ inside zero
    have here : rest[i]'(by omega) = 0#u8 := by
      rw [List.getElem?_eq_getElem (by omega)] at zero; simpa using zero
    have le : rest.findIdx (fun b => decide (b = 0#u8)) ≤ i := by
      by_contra later
      have no := List.not_of_lt_findIdx (p := fun b => decide (b = 0#u8)) (xs := rest) (i := i) (by omega)
      simp [here] at no
    have := ends (by omega)
    omega
  · intro last found
    by_contra other
    have zero := List.findIdx_getElem (w := found)
    exact last (rest.findIdx fun b => decide (b = 0#u8)) (Nat.zero_le _) (by omega) (by rw [List.getElem?_eq_getElem found]; simpa using zero)

theorem stays_is {x : Object} {s : Sect} {bytes : Slice Std.U8} {a t : Std.U64} (held : bald_macho_input.MachoObject.section_bytes x s = ok bytes)
    (whole : bytes.val.length = s.size.val) (start : s.addr.val ≤ a.val) (inside : a.val ≤ s.addr.val+s.size.val) :
    ∃ b, liveness.within_own_string x s a t = ok b ∧ (b = true ↔ Stays s bytes.val a.val t.val) := by
  unfold liveness.within_own_string Stays
  by_cases before : t.val < s.addr.val
  · exact ⟨false,by simp [before],by simp; omega⟩
  obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t s.addr (by omega)
  by_cases beyond : s.addr.val+s.size.val < t.val
  · exact ⟨false,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show s.size.val < d.val by omega,ite_true],by simp; omega⟩
  by_cases in_ : t.val < s.addr.val+s.size.val
  · exact ⟨true,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show ¬s.size.val < d.val by omega,show d.val < s.size.val by omega,ite_true],
      by simp; omega⟩
  have at_end : t.val = s.addr.val+s.size.val := by omega
  have k : (UScalar.cast .Usize (core.num.U64.wrapping_sub a s.addr)).val = a.val-s.addr.val := by
    obtain ⟨e,_,wraps,ve⟩ := Straight.minus64 a s.addr start
    have small : a.val-s.addr.val ≤ Usize.max := by have := bytes.property; omega
    change (UScalar.cast .Usize (U64.wrapping_sub a s.addr)).val = _
    rw [wraps,UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac),ve]
  let rest : Slice Std.U8 := bytes.drop (UScalar.cast .Usize (core.num.U64.wrapping_sub a s.addr))
  have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := UScalar.cast .Usize (core.num.U64.wrapping_sub a s.addr) } = ok (some rest) := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,k,show a.val-s.addr.val ≤ bytes.length from by
      show _ ≤ bytes.val.length; omega,ite_true]
    rfl
  have rest_is : rest.val = bytes.val.drop (a.val-s.addr.val) := by
    rw [← k]; exact Slice.getElem!_val_drop bytes _
  have search := core.slice.iter.IteratorSliceIter.position_eq
    liveness.within_own_string.closure.Insts.CoreOpsFunctionFnMutTupleShared3U8Bool () (fun b => decide (b = 0#u8)) (fun _ => rfl) rest
  have shifted : Last bytes.val (a.val-s.addr.val) ↔ Last rest.val 0 := by
    rw [rest_is]
    constructor
    · intro last i _ i_in
      rw [List.getElem?_drop]
      rw [List.length_drop] at i_in
      exact last _ (by omega) (by omega)
    · intro last i from_ i_in
      have := last (i-(a.val-s.addr.val)) (Nat.zero_le _) (by rw [List.length_drop]; omega)
      rwa [List.getElem?_drop,show a.val-s.addr.val+(i-(a.val-s.addr.val)) = i by omega] at this
  have after : (if rest.val.findIdx (fun b => decide (b = 0#u8)) < rest.val.length then
      rest.val.findIdx (fun b => decide (b = 0#u8))+1 = rest.val.length else True) ↔ Last rest.val 0 := by
    rw [← ends_last]; split <;> simp_all
  refine ⟨decide (Last rest.val 0),?_,by rw [decide_eq_true_iff,← shifted]; simp [at_end]⟩
  simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show ¬s.size.val < d.val by omega,show ¬d.val < s.size.val by omega,held,got,
    core.option.Option.unwrap_or,core.slice.Slice.iter]
  change (do
    let (o1,_) ← core.slice.iter.IteratorSliceIter.position _ ⟨rest,0⟩ ()
    core.option.Option.is_none_or _ o1 rest : Result Bool) = _
  rw [search]
  by_cases found : rest.val.findIdx (fun b => decide (b = 0#u8)) < rest.val.length
  · obtain ⟨z,hz,vz⟩ : ∃ z : Std.Usize, z = Usize.ofNatCore (rest.val.findIdx fun b => decide (b = 0#u8)) (by have := rest.property; scalar_tac) ∧
        z.val = rest.val.findIdx fun b => decide (b = 0#u8) := ⟨_,rfl,by simp⟩
    obtain ⟨n,sum,wraps,vn⟩ := Straight.plusSize z 1#usize (by have := rest.property; simp; scalar_tac)
    simp only [found,ite_true] at after
    have ends : n = rest.len ↔ Last rest.val 0 := by
      rw [← after,UScalar.eq_equiv,vn,vz]
      simp [Slice.len]
    have asked : liveness.within_own_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once rest z = ok (decide (Last rest.val 0)) := by
      simp only [liveness.within_own_string.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,sum,wraps,lift,bind_ok]
      rw [decide_eq_decide.mpr ends]
    simp only [found,_root_.dite_true,bind_ok,← hz]
    exact asked
  · simp only [found,_root_.dite_false,bind_ok,core.option.Option.is_none_or]
    simp only [found,ite_false,true_iff] at after
    simp [after]

/-- The pieces of a section are next to each other, in the order of their addresses, and sections come in the order of the file. -/
def Sorted (x : Object) : Prop := x.sections.val.Pairwise fun a b =>
  a.input_section.val < b.input_section.val ∨ a.input_section = b.input_section ∧ a.addr.val ≤ b.addr.val

/-- Piece `q` has the address `t`, or the section of piece `s` ends there with it. -/
def Holds (x : Object) (s : Sect) (t q : Nat) : Prop :=
  ∃ p, x.sections.val[q]? = some p ∧ p.input_section = s.input_section ∧ p.addr.val ≤ t ∧ t ≤ p.addr.val+p.size.val ∧
    ∀ (j : Nat) (n : Sect), q < j → x.sections.val[j]? = some n → n.input_section = s.input_section → t < n.addr.val

/-- What `partition_point` asks of a piece. -/
private def before (s : Sect) (t : Std.U64) (p : Sect) : Prop :=
  p.input_section.val < s.input_section.val ∨ p.input_section = s.input_section ∧ p.addr.val ≤ t.val

private instance (s : Sect) (t : Std.U64) (p : Sect) : Decidable (before s t p) := inferInstanceAs (Decidable (_ ∨ _))

private theorem asks (s : Sect) (t : Std.U64) (p : Sect) :
    liveness.other_string.closure.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionBool.call_mut (s.input_section,t) p =
      ok (decide (before s t p),(s.input_section,t)) := by
  simp only [liveness.other_string.closure.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionBool.call_mut,
    liveness.other_string.closure.Insts.CoreOpsFunctionFnTupleShared4MachoSectionBool.call,core.cmp.PartialOrd.lt.trait_default,
    core.cmp.PartialOrd.lt.default,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId.partial_cmp,
    bald_macho_ids.InputSectionId.Insts.CoreCmpOrd.cmp,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
  simp only [core.cmp.PartialOrd.lt_body,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId.partial_cmp,
    bald_macho_ids.InputSectionId.Insts.CoreCmpOrd.cmp,bind_ok]
  unfold before
  by_cases one : p.input_section.val < s.input_section.val
  · simp [Nat.compare_eq_lt,one]; rfl
  · by_cases two : p.input_section = s.input_section <;> simp [Nat.compare_eq_lt,one,two] <;> rfl

private theorem before_down {s : Sect} {t : Std.U64} {a b : Sect}
    (le : a.input_section.val < b.input_section.val ∨ a.input_section = b.input_section ∧ a.addr.val ≤ b.addr.val) (h : before s t b) : before s t a := by
  unfold before at *
  rcases le with lt | ⟨same,le⟩
  · rcases h with h | ⟨h,_⟩
    · exact .inl (by omega)
    · exact .inl (by rw [← h]; exact lt)
  · rw [same]; exact h.imp id fun h => ⟨h.1,by omega⟩

private theorem cut (x : Object) (sorted : Sorted x) (s : Sect) (t : Std.U64) : ∃ k ≤ x.sections.val.length,
    ∀ (i : Nat) (p : Sect), x.sections.val[i]? = some p → (before s t p ↔ i < k) := by
  refine ⟨x.sections.val.findIdx fun p => decide ¬before s t p,List.findIdx_le_length,fun i p at_ => ?_⟩
  obtain ⟨i_in,is⟩ := List.getElem?_eq_some_iff.mp at_
  constructor
  · intro yes
    by_contra le
    have found : (x.sections.val.findIdx fun p => decide ¬before s t p) < x.sections.val.length := by omega
    have no := List.findIdx_getElem (w := found)
    simp only [decide_eq_true_eq] at no
    rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt le) with same | later
    · simp only [same,is] at no; exact no yes
    · refine no (before_down (List.pairwise_iff_getElem.mp sorted _ i found i_in later) ?_)
      rw [is]; exact yes
  · intro lt
    have no := List.not_of_lt_findIdx lt
    simpa [is] using no

private theorem holds_iff {x : Object} (sorted : Sorted x) {s : Sect} {t : Std.U64} {k : Nat}
    (cut : ∀ (i : Nat) (p : Sect), x.sections.val[i]? = some p → (before s t p ↔ i < k)) (k_in : k ≤ x.sections.val.length) {q : Nat} :
    Holds x s t.val q ↔ q+1 = k ∧ ∃ p, x.sections.val[q]? = some p ∧ p.input_section = s.input_section ∧ t.val ≤ p.addr.val+p.size.val := by
  constructor
  · rintro ⟨p,at_,same,low,high,next⟩
    have lt := (cut q p at_).mp (.inr ⟨same,low⟩)
    refine ⟨?_,p,at_,same,high⟩
    by_contra other
    have n_at : x.sections.val[k-1]? = some x.sections.val[k-1] := List.getElem?_eq_getElem (by omega)
    obtain ⟨q_in,is⟩ := List.getElem?_eq_some_iff.mp at_
    have order := List.pairwise_iff_getElem.mp sorted q (k-1) q_in (by omega) (by omega)
    rcases (cut _ _ n_at).mpr (by omega) with less | ⟨same',low'⟩
    · rw [is,same] at order
      rcases order with h | ⟨h,_⟩
      · omega
      · rw [← h] at less; omega
    · exact absurd (next _ _ (by omega) n_at same') (by omega)
  · rintro ⟨rfl,p,at_,same,high⟩
    have low : p.addr.val ≤ t.val := by
      rcases (cut q p at_).mpr (by omega) with less | ⟨_,low⟩
      · rw [same] at less; omega
      · exact low
    refine ⟨p,at_,same,low,high,fun j n later n_at same' => ?_⟩
    by_contra le
    have := (cut j n n_at).mp (.inr ⟨same',by omega⟩)
    omega

/-- **Another string.** Bald finds the piece that an offset leads to, unless it stays with the symbol's own string. -/
theorem other_is {x : Object} {own : bald_macho_ids.InputSectionId} {s : Sect} {bytes : Slice Std.U8} {a t : Std.U64} (sorted : Sorted x)
    (many : x.sections.val.length ≤ U32.max) (sect : x.sections.val[own.val]? = some s)
    (held : s.flags.val % 256 = 2 → bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ bytes.val.length = s.size.val)
    (start : s.addr.val ≤ a.val) (inside : a.val ≤ s.addr.val+s.size.val) :
    ∃ o, liveness.other_string x own a t = ok o ∧
      ∀ q : bald_macho_ids.InputSectionId, o = some q ↔ s.flags.val % 256 = 2 ∧ ¬Stays s bytes.val a.val t.val ∧ q ≠ own ∧ Holds x s t.val q.val := by
  obtain ⟨u,typed,vu⟩ := type_is s
  have index : (UScalar.cast .Usize own : Std.Usize).val = own.val := MachoTargets.wide own
  have sect' : x.sections.val[(UScalar.cast .Usize own : Std.Usize).val]? = some s := by rw [index]; exact sect
  unfold liveness.other_string
  simp only [bald_macho_ids.InputSectionId.index,lift,bind_ok,at_vec sect',typed]
  by_cases strings : s.flags.val % 256 = 2
  swap
  · have : (u != bald_macho_types.S_CSTRING_LITERALS) = true := by
      rw [bne_iff_ne,ne_eq,UScalar.eq_equiv,vu,bald_macho_types.S_CSTRING_LITERALS]; exact strings
    exact ⟨none,by simp only [this,ite_true],by simp [strings]⟩
  have : (u != bald_macho_types.S_CSTRING_LITERALS) = false := by
    rw [bne_eq_false_iff_eq,UScalar.eq_equiv,vu,bald_macho_types.S_CSTRING_LITERALS]; exact strings
  obtain ⟨content,whole⟩ := held strings
  obtain ⟨b,stays,hb⟩ := stays_is (t := t) content whole start inside
  simp only [this,Bool.false_eq_true,ite_false,stays,bind_ok]
  cases b with
  | true => exact ⟨none,by simp only [ite_true],by simp [hb.mp rfl]⟩
  | false =>
  have leaves : ¬Stays s bytes.val a.val t.val := by simpa using mt hb.mpr
  obtain ⟨k,k_in,cut_⟩ := cut x sorted s t
  have same : (alloc.vec.Vec.deref x.sections).val = x.sections.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨c,search,vc⟩ := Straight.result (core.slice.Slice.partition_point.spec
    liveness.other_string.closure.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionBool (alloc.vec.Vec.deref x.sections) (s.input_section,t) k
    (by rw [same]; exact k_in) fun i hi => (asks s t _).trans (by
      rw [decide_eq_decide.mpr (cut_ i _ (by rw [← same]; exact List.getElem?_eq_getElem hi))]; rfl))
  simp only [Bool.false_eq_true,ite_false,search,bind_ok]
  simp only [strings,leaves,not_false_eq_true,true_and,holds_iff sorted cut_ k_in]
  by_cases none_ : k = 0
  · refine ⟨none,?_,by simp [none_]⟩
    have := Usize.checked_sub_bv_spec c 1#usize
    cases e : Usize.checked_sub c 1#usize with
    | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | some z => rw [e] at this; exact absurd this.1 (by simp; omega)
  obtain ⟨v,sub,vv⟩ : ∃ v : Std.Usize, Usize.checked_sub c 1#usize = some v ∧ v.val = k-1 := by
    have := Usize.checked_sub_bv_spec c 1#usize
    cases e : Usize.checked_sub c 1#usize with
    | none => rw [e] at this; exact absurd this (by simp; omega)
    | some z => rw [e] at this; exact ⟨z,rfl,by have := this.2.1; simp at this; omega⟩
  obtain ⟨p,at_⟩ : ∃ p, x.sections.val[v.val]? = some p := ⟨_,List.getElem?_eq_getElem (by omega)⟩
  have low := (cut_ _ _ at_).mpr (by omega)
  simp only [sub,core.option.Try.branch,bind_ok,at_vec at_,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
  -- Whatever the answer is, it can only be this piece.
  have single {q : bald_macho_ids.InputSectionId} (is : q.val+1 = k) {n : Sect} (n_at : x.sections.val[q.val]? = some n) : n = p := by
    rw [show q.val = v.val by omega,at_] at n_at; simpa using n_at.symm
  by_cases mine : v = UScalar.cast .Usize own
  · refine ⟨none,by simp [mine],fun q => ⟨nofun,fun h => absurd ?_ h.1⟩⟩
    exact UScalar.eq_of_val_eq (by have := h.2.1; rw [← index,← mine]; omega)
  by_cases other : p.input_section = s.input_section
  swap
  · refine ⟨none,by simp [mine,other],fun q => ⟨nofun,fun h => ?_⟩⟩
    obtain ⟨_,is,n,n_at,same',_⟩ := h
    cases single is n_at
    exact absurd same' other
  have le : p.addr.val ≤ t.val := by
    rcases low with less | ⟨_,le⟩
    · rw [other] at less; omega
    · exact le
  obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t p.addr le
  by_cases beyond : p.size.val < d.val
  · refine ⟨none,by simp [mine,other,run,wraps,lift,beyond],fun q => ⟨nofun,fun h => ?_⟩⟩
    obtain ⟨_,is,n,n_at,_,high⟩ := h
    cases single is n_at
    omega
  · have small : v.val ≤ U32.max := by omega
    have asked : v.val ≤ U32.rMax := by rwa [show U32.rMax = U32.max by simp [U32.rMax,U32.max,U32.numBits]]
    have made : bald_macho_ids.InputSectionId.from_usize_unchecked v = ok (UScalar.cast .U32 v) := by
      simp [bald_macho_ids.InputSectionId.from_usize_unchecked,lift,massert,asked]
    have back : (UScalar.cast .U32 v : Std.U32).val = v.val := by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
    refine ⟨some (UScalar.cast .U32 v),by simp [mine,other,run,wraps,lift,beyond,made],fun q => ⟨?_,fun h => ?_⟩⟩
    · rintro ⟨⟩
      refine ⟨fun same' => mine (UScalar.eq_of_val_eq ?_),by rw [back]; omega,p,by rw [back]; exact at_,other,by omega⟩
      rw [index,← same',back]
    · exact congrArg some (UScalar.eq_of_val_eq (by rw [back]; have := h.2.1; omega))

#print axioms stays_is
#print axioms other_is

end MachoRelocStrings
