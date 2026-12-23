import NativeHex

/-! Where the native token starts in a word, and the option spelling that stays readable before it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_native_argv
namespace NativeMarks
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

/-- The marker of a native path. -/
def mark : List Std.U8 := Slice.val FILE

theorem mark_bytes : mark = [45#u8,45#u8,98#u8,97#u8,108#u8,100#u8,45#u8,105#u8,110#u8,116#u8,101#u8,114#u8,110#u8,97#u8,108#u8,
    45#u8,110#u8,97#u8,116#u8,105#u8,118#u8,101#u8,45#u8,102#u8,105#u8,108#u8,101#u8,61#u8] := by
  have : mark.map (·.val) = [45,45,98,97,108,100,45,105,110,116,101,114,110,97,108,45,110,97,116,105,118,101,45,102,105,108,101,61] := by
    decide +kernel
  exact List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) this

theorem mark_length : mark.length = 28 := by rw [mark_bytes]; rfl

theorem starts (x w : Slice Std.U8) : core.slice.Slice.starts_with core.cmp.PartialEqU8 x w = ok (decide (w.val <+: x.val)) := by
  rw [core.slice.Slice.starts_with_u8]
  congr 1
  rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,decide_eq_true_eq,List.prefix_iff_eq_take,List.prefix_iff_eq_take,
    List.length_map,← List.map_take]
  exact ⟨fun h => List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) h,fun h => congrArg _ h⟩

theorem at_exact (bytes : Slice Std.U8) (i : Std.Usize) (inside : i.val ≤ bytes.val.length) :
    file_at bytes i = ok (decide (mark <+: bytes.val.drop i.val)) := by
  have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes { start := i } =
      ok (bytes.drop i) := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,inside]
  unfold file_at
  rw [cut]
  simp only [bind_ok,lift]
  rw [starts]
  congr 1
  rw [mark_bytes]
  simp [Slice.drop,Array.make]

/-- The place that the search finds. -/
structure Last (l : List Std.U8) (u : Nat) : Prop where
  inside : u ≤ l.length
  marked : u < l.length → mark <+: l.drop u
  later : ∀ j < l.length, u < j ∨ u = l.length → ¬ mark <+: l.drop j

private theorem search (bytes : Slice Std.U8) (a : Nat) (i : Std.Usize) (is : i.val = a) (inside : a ≤ bytes.val.length)
    (later : ∀ j < bytes.val.length, a ≤ j → ¬ mark <+: bytes.val.drop j) :
    ∃ u, last_file_loop bytes (Slice.len bytes) i = ok u ∧ Last bytes.val u.val := by
  have len : (Slice.len bytes).val = bytes.val.length := by simp
  induction a generalizing i with
  | zero =>
    have : i = 0#usize := UScalar.eq_of_val_eq (by simp [is])
    refine ⟨Slice.len bytes,?_,⟨by omega,by omega,fun j h _ => later j h (by omega)⟩⟩
    unfold last_file_loop
    rw [loop.eq_def]
    simp [last_file_loop.body,this]
  | succ a ih =>
    have some_ : (i != 0#usize) = true := by
      rw [bne_iff_ne]; intro e; rw [e] at is; simp at is
    obtain ⟨j,sub,subw,jv⟩ := Straight.minusSize i 1#usize (by rw [is]; simp)
    have jv : j.val = a := by rw [jv,is]; simp
    have found := at_exact bytes j (by omega)
    by_cases h : mark <+: bytes.val.drop j.val
    · refine ⟨j,?_,⟨by omega,fun _ => h,fun k hk far => later k hk (by omega)⟩⟩
      have ne : ¬ j = Slice.len bytes := by intro e; rw [e] at jv; omega
      have step : last_file_loop.body bytes (Slice.len bytes) i = ok (cont (j,j)) := by
        simp only [last_file_loop.body,some_,ite_true,sub,subw,lift,bind_ok,found,h,decide_true]
      have stop : last_file_loop.body bytes j j = ok (done j) := by
        simp [last_file_loop.body,ne]
      unfold last_file_loop
      rw [loop.eq_def]
      simp only [step,bind_ok]
      rw [loop.eq_def]
      simp only [stop,bind_ok]
    · obtain ⟨u,run,last⟩ := ih j jv (by omega) (fun k hk far => by
        by_cases e : k = a
        · rw [e,← jv]; exact h
        · exact later k hk (by omega))
      refine ⟨u,?_,last⟩
      have step : last_file_loop.body bytes (Slice.len bytes) i = ok (cont (Slice.len bytes,j)) := by
        simp only [last_file_loop.body,some_,ite_true,sub,subw,lift,bind_ok,found,h,decide_false,Bool.false_eq_true,ite_false]
      unfold last_file_loop
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run

theorem cut_at (s : Str) (u : Std.Usize) (marked : mark <+: (Slice.val s).drop u.val) :
    ∃ p t : Str, core.str.Str.split_at s u = ok (p,t) ∧ Slice.val p = (Slice.val s).take u.val ∧ Slice.val t = (Slice.val s).drop u.val := by
  have dash : (Slice.val s)[u.val]? = some 45#u8 := by
    obtain ⟨tail,eq⟩ := marked
    have := congrArg (·[0]?) eq
    rw [mark_bytes] at this
    simpa using this.symm
  have bound : Str.boundary s u.val = true := by simp [Str.boundary,dash]
  obtain ⟨⟨p,t⟩,cut,pv,tv⟩ := Straight.result (core.str.Str.split_at.spec s u bound)
  exact ⟨p,t,cut,pv,tv⟩

/-- The word is cut where its last native token starts. -/
theorem embedded (s : Str) : ∃ r, embedded_file s = ok r ∧
    match r with
    | none => ∀ j < (Slice.val s).length, ¬ mark <+: (Slice.val s).drop j
    | some (p,t) => Slice.val s = Slice.val p ++ Slice.val t ∧ mark <+: Slice.val t ∧
        ∀ j < (Slice.val s).length, (Slice.val p).length < j → ¬ mark <+: (Slice.val s).drop j := by
  obtain ⟨u,run,last⟩ := search s (Slice.val s).length (Slice.len s) (by simp) (le_refl _) (fun _ _ far => absurd far (by omega))
  have len : (Slice.len s).val = (Slice.val s).length := by simp
  have start : embedded_file s = (if u < Slice.len s then do
      let (s1,s2) ← core.str.Str.split_at s u
      ok (some (s1,s2)) else ok none) := by
    unfold embedded_file
    refine (Straight.pass (x := (s : Slice Std.U8)) rfl _).trans ?_
    refine (Straight.pass (x := u) run _).trans ?_
    simp only [core.str.Str.len,bind_ok]
  rw [start]
  by_cases h : u.val < (Slice.val s).length
  · have lt : u < Slice.len s := by change u.val < _; omega
    have marked := last.marked h
    obtain ⟨p,t,cut,pv,tv⟩ := cut_at s u marked
    refine ⟨some (p,t),by simp only [lt,ite_true,cut,bind_ok,uncurry],?_,?_,?_⟩
    · rw [pv,tv,List.take_append_drop]
    · rw [tv]; exact marked
    · intro j hj far
      exact last.later j hj (.inl (by rw [pv,List.length_take] at far; omega))
  · have lt : ¬ u < Slice.len s := by change ¬ u.val < _; omega
    have e : u.val = (Slice.val s).length := by have := last.inside; omega
    exact ⟨none,by simp only [lt,ite_false],fun j hj => last.later j hj (.inr e)⟩

/-- The digits after a token hold no other marker, so its own is found. -/
theorem embedded_exact (s : Str) (pre rest : List Std.U8) (is : Slice.val s = pre ++ mark ++ rest) (plain : ∀ d ∈ rest, d.val ≠ 61) :
    ∃ p t, embedded_file s = ok (some (p,t)) ∧ Slice.val p = pre ∧ Slice.val t = mark ++ rest := by
  obtain ⟨r,run,shape⟩ := embedded s
  have size : (Slice.val s).length = pre.length + 28 + rest.length := by rw [is]; simp [mark_length]; omega
  have here : mark <+: (Slice.val s).drop pre.length := by rw [is,List.append_assoc,List.drop_left]; exact List.prefix_append ..
  cases r with
  | none => exact absurd here (shape _ (by omega))
  | some r =>
    obtain ⟨p,t⟩ := r
    obtain ⟨whole,marked,later⟩ := shape
    have le : (Slice.val p).length ≤ (Slice.val s).length := by rw [whole]; simp
    have reach : pre.length ≤ (Slice.val p).length := by
      by_contra h
      exact later pre.length (by omega) (by omega) here
    have same : (Slice.val p).length = pre.length := by
      by_contra h
      have last : (Slice.val s)[(Slice.val p).length + 27]? = some 61#u8 := by
        obtain ⟨tail,eq⟩ := marked
        rw [whole,List.getElem?_append_right (by omega),← eq,mark_bytes]
        simp
      rw [is,List.getElem?_append_right (by simp [mark_length]; omega)] at last
      exact plain _ (List.mem_of_getElem? last) rfl
    rw [is,List.append_assoc] at whole
    obtain ⟨a,b⟩ := List.append_inj whole same.symm
    exact ⟨p,t,run,a.symm,b.symm⟩

end NativeMarks

open NativeMarks
#print axioms embedded_exact
