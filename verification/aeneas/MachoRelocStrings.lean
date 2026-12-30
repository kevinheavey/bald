import MachoTargets

/-! When an offset from a symbol leads to another string.

Bald cuts a section of strings into pieces and places each on its own. An offset from a string can then lead to a place that belongs to another
piece. One past the end of the symbol's own string it does not, though the next string starts there. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open MachoTargets (Object Sect at_vec type_is)
namespace MachoRelocStrings
set_option linter.unusedSimpArgs false

/-- No string ends in these bytes. -/
def Joined (bytes : List Std.U8) (low high : Nat) : Prop := ∀ i, low ≤ i → i < high → bytes[i]? ≠ some 0#u8

instance (bytes : List Std.U8) (low high : Nat) : Decidable (Joined bytes low high) :=
  decidable_of_iff (∀ i < high, low ≤ i → bytes[i]? ≠ some 0#u8) ⟨fun h i a b => h i b a,fun h i a b => h i b a⟩

/-- The address `t` is in the string that holds the address `a`, or at its end: between the two, only the last byte before `t` may be a NUL. The
address after a section's last string is that string's. -/
def Within (s : Sect) (bytes : List Std.U8) (a t : Nat) : Prop :=
  let a := min (a-s.addr.val) (s.size.val-1)
  s.addr.val ≤ t ∧ t ≤ s.addr.val+s.size.val ∧
    if t-s.addr.val < a then Joined bytes (t-s.addr.val) a else Joined bytes a (t-s.addr.val-1)

/-- The offset stays with the string that holds the address `a`: it leads into the same piece, or to the end of that string. -/
def Stays (s : Sect) (bytes : List Std.U8) (a t : Nat) : Prop :=
  s.addr.val ≤ t ∧ (t < s.addr.val+s.size.val ∨ Within s bytes a t)

private theorem any_is {α : Type} (f : α → Result Bool) (p : α → Bool) (is : ∀ b, f b = ok (p b)) (l : List α) : List.anyM f l = ok (l.any p) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases h : p b
    · simp [List.anyM,is,h,ih]
    · simp [List.anyM,is,h]; rfl

theorem within_is {x : Object} {s : Sect} {bytes : Slice Std.U8} {a t : Std.U64} (held : bald_macho_input.MachoObject.section_bytes x s = ok bytes)
    (whole : bytes.val.length = s.size.val) (start : s.addr.val ≤ a.val) :
    ∃ b, liveness.within_own_string x s a t = ok b ∧ (b = true ↔ Within s bytes.val a.val t.val) := by
  unfold liveness.within_own_string Within
  by_cases before : t.val < s.addr.val
  · exact ⟨false,by simp [before],by simp; omega⟩
  obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t s.addr (by omega)
  by_cases beyond : s.addr.val+s.size.val < t.val
  · exact ⟨false,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show s.size.val < d.val by omega,ite_true],by simp; omega⟩
  obtain ⟨e,run',wraps',ve⟩ := Straight.minus64 a s.addr start
  have fits : s.size.val ≤ Usize.max := by have := bytes.property; omega
  obtain ⟨l,sat,vl⟩ : ∃ l : Std.U64, core.num.U64.saturating_sub s.size 1#u64 = l ∧ l.val = s.size.val-1 := by
    refine ⟨_,rfl,?_⟩
    simp only [core.num.U64.saturating_sub,UScalar.saturating_sub]
    change (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := s.size.hBounds; scalar_tac)]; rfl
  obtain ⟨m,least,vm⟩ : ∃ m : Std.U64, core.cmp.impls.OrdU64.min e l = m ∧ m.val = min (a.val-s.addr.val) (s.size.val-1) := by
    refine ⟨_,rfl,?_⟩
    simp only [core.cmp.impls.OrdU64.min]
    split <;> rename_i h <;> simp only [UScalar.lt_equiv] at h <;> omega
  obtain ⟨m',cast_m,vm'⟩ : ∃ m' : Std.Usize, UScalar.cast .Usize m = m' ∧ m'.val = m.val := ⟨_,rfl,by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]⟩
  obtain ⟨d',cast_d,vd'⟩ : ∃ d' : Std.Usize, UScalar.cast .Usize d = d' ∧ d'.val = d.val := ⟨_,rfl,by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]⟩
  -- The bytes between them.
  have rest (low high : Std.Usize) (inside : high.val ≤ s.size.val) : ∃ b, (if low >= high then ok true else do
      let s ← bald_macho_input.MachoObject.section_bytes x s
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := low, «end» := high }
      core.option.Option.is_some_and liveness.within_own_string.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8Bool o ()) = ok b ∧
      (b = true ↔ Joined bytes.val low.val high.val) := by
    by_cases empty : high.val ≤ low.val
    · exact ⟨true,by simp [empty],by simp only [true_iff]; intro i _ _; omega⟩
    have fit : low.val ≤ high.val ∧ high.val ≤ bytes.length := ⟨by omega,by rw [Slice.length]; omega⟩
    have got : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) bytes { start := low, «end» := high } =
        ok (some (.from (bytes.val.slice low.val high.val) (by scalar_tac))) := by
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,UScalar.le_equiv,fit,and_self,ite_true]
    refine ⟨!(bytes.val.slice low.val high.val).any (fun b => decide (0#u8 = b)),?_,?_⟩
    · simp only [ge_iff_le,UScalar.le_equiv,empty,ite_false,held,bind_ok,got,core.option.Option.is_some_and,
        liveness.within_own_string.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SliceU8Bool.call_once,core.slice.Slice.contains,Slice.from_val]
      rw [any_is _ (fun b => decide (0#u8 = b)) fun _ => rfl]
      simp
    · simp only [Bool.not_eq_true',List.any_eq_false,decide_eq_true_eq]
      constructor
      · intro none_ i from_ to_ zero
        refine none_ 0#u8 (List.mem_iff_getElem?.mpr ⟨i-low.val,?_⟩) rfl
        simp only [List.slice,List.getElem?_take,List.getElem?_drop,show low.val+(i-low.val) = i by omega,zero]
        split <;> first | rfl | omega
      · rintro none_ b mem rfl
        obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
        simp only [List.slice,List.getElem?_take,List.getElem?_drop] at at_
        split at at_
        · exact none_ _ (by omega) (by omega) at_
        · cases at_
  have order : (d' < m') = (t.val-s.addr.val < min (a.val-s.addr.val) (s.size.val-1)) := by
    rw [UScalar.lt_equiv,vd',vm',vd,vm]
  simp only [UScalar.lt_equiv,before,run,wraps,run',wraps',lift,bind_ok,ite_false,gt_iff_lt,show ¬s.size.val < d.val by omega,sat,least,cast_m,cast_d]
  simp only [← UScalar.lt_equiv,order,show s.addr.val ≤ t.val by omega,show t.val ≤ s.addr.val+s.size.val by omega,true_and]
  by_cases back : t.val-s.addr.val < min (a.val-s.addr.val) (s.size.val-1)
  · simp only [back,ite_true,bind_ok,uncurry]
    rw [← vd,← vd',← vm,← vm']
    exact rest d' m' (by omega)
  · obtain ⟨g,most,vg⟩ : ∃ g : Std.Usize, core.cmp.impls.OrdUsize.max d' 1#usize = g ∧ g.val = max d'.val 1 := by
      refine ⟨_,rfl,?_⟩
      have one : (1#usize : Std.Usize).val = 1 := by simp
      simp only [core.cmp.impls.OrdUsize.max]
      split <;> rename_i h <;> simp only [UScalar.lt_equiv,one] at h <;> omega
    obtain ⟨h,less,wraps2,vh⟩ := Straight.minusSize g 1#usize (by simp; omega)
    have vh : h.val = t.val-s.addr.val-1 := by simp at vh; omega
    simp only [back,ite_false,bind_ok,uncurry,most,less,wraps2,lift]
    rw [← vm,← vm',← vh]
    exact rest m' h (by omega)

theorem stays_is {x : Object} {s : Sect} {bytes : Slice Std.U8} {a t : Std.U64} (held : bald_macho_input.MachoObject.section_bytes x s = ok bytes)
    (whole : bytes.val.length = s.size.val) (start : s.addr.val ≤ a.val) :
    ∃ b, liveness.within_own_piece x s a t = ok b ∧ (b = true ↔ Stays s bytes.val a.val t.val) := by
  unfold liveness.within_own_piece Stays
  by_cases before : t.val < s.addr.val
  · exact ⟨false,by simp [before],by simp; omega⟩
  obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t s.addr (by omega)
  by_cases beyond : s.addr.val+s.size.val < t.val
  · refine ⟨false,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show s.size.val < d.val by omega,ite_true],?_⟩
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨_,h | ⟨_,h,_⟩⟩ <;> omega
  by_cases in_ : t.val < s.addr.val+s.size.val
  · exact ⟨true,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show ¬s.size.val < d.val by omega,show d.val < s.size.val by omega,ite_true],
      by simp only [true_iff]; exact ⟨by omega,.inl in_⟩⟩
  obtain ⟨b,ran,is⟩ := within_is (t := t) held whole start
  exact ⟨b,by simp only [UScalar.lt_equiv,before,run,wraps,lift,bind_ok,ite_false,gt_iff_lt,show ¬s.size.val < d.val by omega,show ¬d.val < s.size.val by omega,ran],
    by rw [is]; exact ⟨fun h => ⟨by omega,.inr h⟩,fun h => h.2.resolve_left in_⟩⟩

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
    liveness.string_at.closure.Insts.CoreOpsFunctionFnMutTupleShared5MachoSectionBool.call_mut (s.input_section,t) p =
      ok (decide (before s t p),(s.input_section,t)) := by
  simp only [liveness.string_at.closure.Insts.CoreOpsFunctionFnMutTupleShared5MachoSectionBool.call_mut,
    liveness.string_at.closure.Insts.CoreOpsFunctionFnTupleShared5MachoSectionBool.call,core.cmp.PartialOrd.lt.trait_default,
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

/-- The piece at an address of the section. -/
theorem at_is {x : Object} {s : Sect} {t : Std.U64} (sorted : Sorted x) (many : x.sections.val.length ≤ U32.max) :
    ∃ o, liveness.string_at x s t = ok o ∧ ∀ q : bald_macho_ids.InputSectionId, o = some q ↔ Holds x s t.val q.val := by
  unfold liveness.string_at
  obtain ⟨k,k_in,cut_⟩ := cut x sorted s t
  have same : (alloc.vec.Vec.deref x.sections).val = x.sections.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨c,search,vc⟩ := Straight.result (core.slice.Slice.partition_point.spec
    liveness.string_at.closure.Insts.CoreOpsFunctionFnMutTupleShared5MachoSectionBool (alloc.vec.Vec.deref x.sections) (s.input_section,t) k
    (by rw [same]; exact k_in) fun i hi => (asks s t _).trans (by
      rw [decide_eq_decide.mpr (cut_ i _ (by rw [← same]; exact List.getElem?_eq_getElem hi))]; rfl))
  simp only [search,bind_ok,lift,holds_iff sorted cut_ k_in]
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
  by_cases other : p.input_section = s.input_section
  swap
  · refine ⟨none,by simp [other],fun q => ⟨nofun,fun h => ?_⟩⟩
    obtain ⟨is,n,n_at,same',_⟩ := h
    cases single is n_at
    exact absurd same' other
  have le : p.addr.val ≤ t.val := by
    rcases low with less | ⟨_,le⟩
    · rw [other] at less; omega
    · exact le
  obtain ⟨d,run,wraps,vd⟩ := Straight.minus64 t p.addr le
  by_cases beyond : p.size.val < d.val
  · refine ⟨none,by simp [other,run,wraps,lift,beyond],fun q => ⟨nofun,fun h => ?_⟩⟩
    obtain ⟨is,n,n_at,_,high⟩ := h
    cases single is n_at
    omega
  · have small : v.val ≤ U32.max := by omega
    have asked : v.val ≤ U32.rMax := by rwa [show U32.rMax = U32.max by simp [U32.rMax,U32.max,U32.numBits]]
    have made : bald_macho_ids.InputSectionId.from_usize_unchecked v = ok (UScalar.cast .U32 v) := by
      simp [bald_macho_ids.InputSectionId.from_usize_unchecked,lift,massert,asked]
    have back : (UScalar.cast .U32 v : Std.U32).val = v.val := by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by scalar_tac)]
    refine ⟨some (UScalar.cast .U32 v),by simp [other,run,wraps,lift,beyond,made],fun q => ⟨?_,fun h => ?_⟩⟩
    · rintro ⟨⟩
      exact ⟨by rw [back]; omega,p,by rw [back]; exact at_,other,by omega⟩
    · exact congrArg some (UScalar.eq_of_val_eq (by rw [back]; have := h.1; omega))

/-- **Another string.** Bald finds the piece that an offset leads to, unless it stays with the symbol's own string. -/
theorem other_is {x : Object} {own : bald_macho_ids.InputSectionId} {s : Sect} {bytes : Slice Std.U8} {a t : Std.U64} (sorted : Sorted x)
    (many : x.sections.val.length ≤ U32.max) (sect : x.sections.val[own.val]? = some s)
    (held : s.flags.val % 256 = 2 → bald_macho_input.MachoObject.section_bytes x s = ok bytes ∧ bytes.val.length = s.size.val)
    (start : s.addr.val ≤ a.val) :
    ∃ o, liveness.other_string x own a t = ok o ∧
      ∀ q : bald_macho_ids.InputSectionId, o = some q ↔ s.flags.val % 256 = 2 ∧ ¬Stays s bytes.val a.val t.val ∧ q ≠ own ∧ Holds x s t.val q.val := by
  obtain ⟨u,typed,vu⟩ := type_is s
  have sect' : x.sections.val[(UScalar.cast .Usize own : Std.Usize).val]? = some s := by rw [MachoTargets.wide own]; exact sect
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
  obtain ⟨b,stays,hb⟩ := stays_is (t := t) content whole start
  simp only [this,Bool.false_eq_true,ite_false,stays,bind_ok]
  cases b with
  | true => exact ⟨none,by simp only [ite_true],by simp [hb.mp rfl]⟩
  | false =>
  have leaves : ¬Stays s bytes.val a.val t.val := by simpa using mt hb.mpr
  obtain ⟨o,found,which⟩ := at_is (s := s) (t := t) sorted many
  simp only [Bool.false_eq_true,ite_false,found,bind_ok,strings,leaves,not_false_eq_true,true_and]
  cases o with
  | none =>
    refine ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],fun q => ⟨nofun,fun h => ?_⟩⟩
    exact absurd ((which q).mpr h.2) nofun
  | some v =>
    by_cases mine : v = own
    · refine ⟨none,by simp [core.option.Try.branch,mine,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq],fun q => ⟨nofun,fun h => ?_⟩⟩
      exact absurd (Option.some.inj ((which q).mpr h.2)) fun e => h.1 (e ▸ mine)
    · refine ⟨some v,by simp [core.option.Try.branch,mine,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq],fun q => ?_⟩
      rw [which q]
      exact ⟨fun h => ⟨fun e => mine (by have := (which q).mpr h; rw [← e]; exact Option.some.inj this),h⟩,And.right⟩

/-- **The end of a difference**, counted from the symbol at `a` or from the field, which lies `behind` the symbol that is taken away. -/
theorem difference_is {x : Object} {own : bald_macho_ids.InputSectionId} {s : Sect} {bytes : Slice Std.U8} {a behind : Std.U64} {addend : Std.I64}
    (sorted : Sorted x) (many : x.sections.val.length ≤ U32.max) (sect : x.sections.val[own.val]? = some s)
    (held : bald_macho_input.MachoObject.section_bytes x s = ok bytes) (whole : bytes.val.length = s.size.val) (start : s.addr.val ≤ a.val)
    {plain here : Std.U64} (plain_is : Std.U64.wrapping_add_signed a addend = plain) (here_is : core.num.U64.wrapping_add plain behind = here) :
    ∃ o, liveness.difference_string x own a addend behind = ok o ∧ ∀ (q : bald_macho_ids.InputSectionId) (t less : Std.U64), o = some (q,t,less) ↔
      ¬Within s bytes.val a.val plain.val ∧ ¬Within s bytes.val a.val here.val ∧
        (behind ≠ 0#u64 ∧ Holds x s here.val q.val ∧ t = here ∧ less = behind ∨
          (behind = 0#u64 ∨ ∀ q' : bald_macho_ids.InputSectionId, ¬Holds x s here.val q'.val) ∧ Holds x s plain.val q.val ∧ t = plain ∧ less = 0#u64) := by
  have sect' : x.sections.val[(UScalar.cast .Usize own : Std.Usize).val]? = some s := by rw [MachoTargets.wide own]; exact sect
  obtain ⟨b,first,hb⟩ := within_is (t := plain) held whole start
  obtain ⟨b',second,hb'⟩ := within_is (t := here) held whole start
  obtain ⟨o,found,which⟩ := at_is (s := s) (t := plain) sorted many
  obtain ⟨o',found',which'⟩ := at_is (s := s) (t := here) sorted many
  unfold liveness.difference_string
  change ∃ o, (do
    let _ ← _
    _ : Result _) = _ ∧ _
  simp only [bald_macho_ids.InputSectionId.index,lift,bind_ok,at_vec sect',plain_is,here_is,first,second,found,found']
  cases b with
  | true => exact ⟨none,by simp,by simp [hb.mp rfl]⟩
  | false =>
  cases b' with
  | true => exact ⟨none,by simp,by simp [hb'.mp rfl]⟩
  | false =>
  have out : ¬Within s bytes.val a.val plain.val := by simpa using mt hb.mpr
  have out' : ¬Within s bytes.val a.val here.val := by simpa using mt hb'.mpr
  simp only [Bool.false_eq_true,ite_false,out,out',not_false_eq_true,true_and,← which,← which']
  have continue_ {A : Type} (y : A) : core.option.Try.branch (some y) = ok (.Continue y) := rfl
  have break_ {A : Type} : core.option.Try.branch (none : Option A) = ok (.Break none) := rfl
  -- The plain reading.
  have second_ : ∃ r, (do
      let cf ← core.option.Try.branch o
      match cf with
      | .Continue val => ok (some (val,plain,0#u64))
      | .Break residual => core.option.FromResidual.from_residual (bald_macho_ids.InputSectionId × Std.U64 × Std.U64) residual) = ok r ∧
      ∀ q t less, r = some (q,t,less) ↔ o = some q ∧ t = plain ∧ less = 0#u64 := by
    cases o with
    | none => exact ⟨none,by simp [break_,core.option.FromResidual.from_residual],by simp⟩
    | some v => exact ⟨some (v,plain,0#u64),by simp only [continue_,bind_ok],fun q t less => ⟨by rintro ⟨⟩; exact ⟨rfl,rfl,rfl⟩,by rintro ⟨⟨⟩,rfl,rfl⟩; rfl⟩⟩
  obtain ⟨r,ran,is⟩ := second_
  by_cases zero : behind = 0#u64
  · refine ⟨r,by simp only [zero,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok]; exact ran,fun q t less => ?_⟩
    rw [is]
    simp [zero]
  · have test : (behind != 0#u64) = true := bne_iff_ne.mpr zero
    cases o' with
    | none =>
      refine ⟨r,by simp only [test,ite_true,bind_ok]; exact ran,fun q t less => ?_⟩
      rw [is]
      simp [zero]
    | some v =>
      refine ⟨some (v,here,behind),by simp only [test,ite_true,bind_ok],fun q t less => ⟨?_,?_⟩⟩
      · rintro ⟨⟩; exact .inl ⟨zero,rfl,rfl,rfl⟩
      · rintro (⟨_,⟨⟩,rfl,rfl⟩ | ⟨none_ | none_,_⟩)
        · rfl
        · exact absurd none_ zero
        · exact absurd rfl (none_ v)

#print axioms stays_is
#print axioms other_is
#print axioms difference_is

end MachoRelocStrings
