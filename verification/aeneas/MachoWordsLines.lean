import ArgsMachoWords
import SliceScan
import SymbolLines

/-! The names in a list of symbols. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_args_macho_words
open RustText SliceScan SymbolLines
open bald_args_macho_settings.lists
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem is_space_ok (b : Std.U8) : is_space b = ok (blank b) := by
  unfold is_space
  split <;> try rfl
  rename_i h1 h2 h3 h4 h5 h6
  have n (k : Std.U8) (h : b = k → False) : b.val ≠ k.val := fun e => h (UScalar.eq_of_val_eq e)
  have w1 : b.val ≠ 32 := n _ h1
  have w2 : b.val ≠ 9 := n _ h2
  have w3 : b.val ≠ 10 := n _ h3
  have w4 : b.val ≠ 13 := n _ h4
  have w5 : b.val ≠ 11 := n _ h5
  have w6 : b.val ≠ 12 := n _ h6
  have : blank b = false := by simp [blank]; omega
  rw [this]

theorem byte_at (text : Slice Std.U8) (i : Std.Usize) (h : i.val < text.val.length) : Slice.index_usize text i = ok text.val[i.val] := by
  simp [Slice.index_usize,h]

theorem one_on (i : Std.Usize) {n : Nat} (h : i.val < n) (le : n ≤ Std.Usize.max) : ∃ j : Std.Usize, i + 1#usize = ok j ∧ Std.Usize.wrapping_add i 1#usize = j ∧ j.val = i.val+1 :=
  adds i 1#usize (by scalar_tac)

theorem one_back (i : Std.Usize) (h : 0 < i.val) : ∃ j : Std.Usize, i - 1#usize = ok j ∧ Std.Usize.wrapping_sub i 1#usize = j ∧ j.val = i.val-1 :=
  subs i 1#usize (by scalar_tac)

theorem name_at_ok (text : Slice Std.U8) (at_ : Std.Usize) (inside : at_.val < text.val.length) : ∃ n next, name_at text at_ = ok (n,next) ∧
    n.val = name_ (text.val.drop at_.val) ∧ next.val = min (at_.val + (line (text.val.drop at_.val)).length + 1) text.val.length := by
  have room := text.property
  have len : (Slice.len text).val = text.val.length := by simp [Slice.len]
  obtain ⟨a,a1,a2,a3,a4,a5⟩ := ahead (q := (· ≠ 10#u8)) text.val (Slice.len text) (by omega) (body := name_at_loop0.body text)
    (fun i h t => by
      obtain ⟨j,j1,j2,j3⟩ := one_on i h (by omega)
      have h' : i < Slice.len text := h
      have t : (text.val[i.val] != 10#u8) = true := bne_iff_ne.mpr (of_decide_eq_true t)
      exact ⟨j,by simp only [name_at_loop0.body,h',↓reduceIte,byte_at text i (by omega),j1,j2,lift,bind_ok,bind_tc_ok]; exact ite_eq_left t,j3⟩)
    (fun i h t => by
      have h' : i < Slice.len text := h
      have t : (text.val[i.val] != 10#u8) = false := bne_eq_false_iff_eq.mpr (Decidable.not_not.mp (of_decide_eq_false t))
      simp only [name_at_loop0.body,h',↓reduceIte,byte_at text i (by omega),bind_ok,bind_tc_ok]; exact ite_eq_right (Bool.eq_false_iff.mp t))
    (fun i h => by
      have h' : ¬ i < Slice.len text := h
      simp only [name_at_loop0.body,h',↓reduceIte]) at_ (by omega)
  obtain ⟨b,b1,b2,b3,b4,_⟩ := ahead (q := (· ≠ 35#u8)) text.val a (by omega) (body := name_at_loop1.body text a)
    (fun i h t => by
      obtain ⟨j,j1,j2,j3⟩ := one_on i h (by omega)
      have h' : i < a := h
      have t : (text.val[i.val] != 35#u8) = true := bne_iff_ne.mpr (of_decide_eq_true t)
      exact ⟨j,by simp only [name_at_loop1.body,h',↓reduceIte,byte_at text i (by omega),j1,j2,lift,bind_ok,bind_tc_ok]; exact ite_eq_left t,j3⟩)
    (fun i h t => by
      have h' : i < a := h
      have t : (text.val[i.val] != 35#u8) = false := bne_eq_false_iff_eq.mpr (Decidable.not_not.mp (of_decide_eq_false t))
      simp only [name_at_loop1.body,h',↓reduceIte,byte_at text i (by omega),bind_ok,bind_tc_ok]; exact ite_eq_right (Bool.eq_false_iff.mp t))
    (fun i h => by
      have h' : ¬ i < a := h
      simp only [name_at_loop1.body,h',↓reduceIte]) at_ (by omega)
  obtain ⟨c,c1,c2,c3,_,c5⟩ := ahead (q := blank) text.val b (by omega) (body := name_at_loop2.body text b)
    (fun i h t => by
      obtain ⟨j,j1,j2,j3⟩ := one_on i h (by omega)
      have h' : i < b := h
      exact ⟨j,by simp only [name_at_loop2.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,t,j1,j2,lift,bind_ok,bind_tc_ok],j3⟩)
    (fun i h t => by
      have h' : i < b := h
      simp only [name_at_loop2.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,t,bind_ok,bind_tc_ok,Bool.false_eq_true])
    (fun i h => by
      have h' : ¬ i < b := h
      simp only [name_at_loop2.body,h',↓reduceIte]) at_ (by omega)
  obtain ⟨e,e1,e2,e3,e4⟩ := back (q := blank) text.val c (body := name_at_loop3.body text c)
    (fun i h le t => by
      obtain ⟨j,j1,j2,j3⟩ := one_back i (by omega)
      have h' : c < i := h
      have at_j : Slice.index_usize text j = ok text.val[i.val-1] := by rw [byte_at text j (by omega)]; simp only [j3]
      exact ⟨j,by simp only [name_at_loop3.body,h',↓reduceIte,j1,j2,lift,at_j,is_space_ok,t,bind_ok,bind_tc_ok],j3⟩)
    (fun i h le t => by
      obtain ⟨j,j1,j2,j3⟩ := one_back i (by omega)
      have h' : c < i := h
      have at_j : Slice.index_usize text j = ok text.val[i.val-1] := by rw [byte_at text j (by omega)]; simp only [j3]
      simp only [name_at_loop3.body,h',↓reduceIte,j1,j2,lift,at_j,is_space_ok,t,bind_ok,bind_tc_ok,Bool.false_eq_true])
    (fun i h => by
      have h' : ¬ c < i := h
      simp only [name_at_loop3.body,h',↓reduceIte]) b (by omega) (by omega)
  have after : ∃ k : Std.Usize, (∀ s : Slice Std.U8, (if a < Slice.len text then (do let j ← a + 1#usize; ok (s,j)) else ok (s,a)) = ok (s,k)) ∧
      (∀ s : Slice Std.U8, (if a < Slice.len text then (do let j ← lift (Std.Usize.wrapping_add a 1#usize); ok (s,j)) else ok (s,a)) = ok (s,k)) ∧ k.val = min (a.val+1) text.val.length := by
    by_cases h : a.val < text.val.length
    · obtain ⟨k,k1,k2,k3⟩ := one_on a h (by omega)
      have h' : a < Slice.len text := by show a.val < _; omega
      exact ⟨k,fun s => by rw [ite_eq_left h',k1,bind_ok],fun s => by rw [ite_eq_left h',k2,lift,bind_ok],by omega⟩
    · have h' : ¬ a < Slice.len text := by show ¬ a.val < _; omega
      exact ⟨a,fun s => ite_eq_right h',fun s => ite_eq_right h',by omega⟩
  obtain ⟨k,k1,k2,k3⟩ := after
  have cut : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) text ⟨c,e⟩ = ok s ∧ s.val = part text.val c.val e.val := by
    have r1 : c ≤ e := e2
    have r2 : e.val ≤ text.length := by simp [Slice.length]; omega
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,r1,r2,and_self,↓reduceIte]
    exact ⟨_,rfl,by rw [Slice.from_val]; simp only [List.slice,part]⟩
  obtain ⟨s,s1,s2⟩ := cut
  refine ⟨s,k,?_,?_,?_⟩
  · simp only [name_at,name_at_loop0,name_at_loop1,name_at_loop2,name_at_loop3,a1,b1,c1,e1,s1,bind_ok,bind_tc_ok]
    first | exact k1 s | exact k2 s
  · rw [s2,e4,c5,b4,a4,len,part_full,name_,line]
  · have : (line (text.val.drop at_.val)).length = a.val - at_.val := by
      rw [line,← part_full,← len,← a4,part,List.length_take,List.length_drop]; omega
    rw [k3]; omega

theorem cut_to (text : Slice Std.U8) (a : Std.Usize) (h : a.val ≤ text.val.length) :
    ∃ x, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) text ⟨a⟩ = ok x ∧ x.val = text.val.take a.val := by
  have h : a.val ≤ text.length := by simpa [Slice.length] using h
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeToUsizeSlice.index,h,↓reduceIte]
  exact ⟨_,rfl,by rw [Slice.from_val]; simp [List.slice]⟩

theorem cut_from (text : Slice Std.U8) (a : Std.Usize) (h : a.val ≤ text.val.length) :
    ∃ x, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) text ⟨a⟩ = ok x ∧ x.val = text.val.drop a.val := by
  have h : a.val ≤ text.length := by simpa [Slice.length] using h
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice.index,h,↓reduceIte]
  exact ⟨_,rfl,by simp [Slice.drop]⟩

/-- The two names on a line. -/
theorem pair_ok (text : Slice Std.U8) : ∃ r, pair text = ok r ∧ r.map (fun p => (p.1.val,p.2.val)) = pair_ text.val := by
  have room := text.property
  have len : (Slice.len text).val = text.val.length := by simp [Slice.len]
  obtain ⟨a,a1,a2,a3,a4,a5⟩ := ahead (q := (!blank ·)) text.val (Slice.len text) (by omega) (body := pair_loop0.body text)
    (fun i h t => by
      obtain ⟨j,j1,j2,j3⟩ := one_on i h (by omega)
      have h' : i < Slice.len text := h
      have t : blank text.val[i.val] = false := (Bool.not_eq_true' _).mp t
      exact ⟨j,by simp only [pair_loop0.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,j1,j2,lift,bind_ok,bind_tc_ok]; exact ite_eq_right (Bool.eq_false_iff.mp t),j3⟩)
    (fun i h t => by
      have h' : i < Slice.len text := h
      have t : blank text.val[i.val] = true := (Bool.not_eq_false' _).mp t
      simp only [pair_loop0.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,bind_ok,bind_tc_ok]; exact ite_eq_left t)
    (fun i h => by
      have h' : ¬ i < Slice.len text := h
      simp only [pair_loop0.body,h',↓reduceIte]) 0#usize (Nat.zero_le _)
  obtain ⟨b,b1,b2,b3,_,b5⟩ := ahead (q := blank) text.val (Slice.len text) (by omega) (body := pair_loop1.body text)
    (fun i h t => by
      obtain ⟨j,j1,j2,j3⟩ := one_on i h (by omega)
      have h' : i < Slice.len text := h
      exact ⟨j,by simp only [pair_loop1.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,t,j1,j2,lift,bind_ok,bind_tc_ok],j3⟩)
    (fun i h t => by
      have h' : i < Slice.len text := h
      simp only [pair_loop1.body,h',↓reduceIte,byte_at text i (by omega),is_space_ok,t,bind_ok,bind_tc_ok,Bool.false_eq_true])
    (fun i h => by
      have h' : ¬ i < Slice.len text := h
      simp only [pair_loop1.body,h',↓reduceIte]) a a3
  rw [a5] at b5
  rw [len] at a4 a5 b5
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  have whole : part text.val 0 text.val.length = text.val := part_full _ _
  rw [zero,whole] at a4 b5
  rw [part_full] at b5
  -- The last loop only looks for more space.
  have last : ∀ (n : Nat) (i : Std.Usize), text.val.length - i.val = n → i.val ≤ text.val.length →
      ∃ r, pair_loop2 text a b i = ok r ∧ if (text.val.drop i.val).any blank ∨ b.val = text.val.length then r = none
        else ∃ x y : Slice Std.U8, r = some (x,y) ∧ x.val = text.val.take a.val ∧ y.val = text.val.drop b.val := by
    intro n
    induction n with
    | zero =>
      intro i e le
      have h' : ¬ i < Slice.len text := by show ¬ i.val < _; omega
      have none_ : text.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
      rw [none_]
      by_cases same : b.val = text.val.length
      · have same' : b = Slice.len text := UScalar.eq_of_val_eq (by omega)
        refine ⟨none,LoopRounds.last ?_,by simp [same]⟩
        simp only [pair_loop2.body,h',↓reduceIte,same']
      · have same' : ¬ b = Slice.len text := fun e => same (by rw [e,len])
        obtain ⟨x,x1,x2⟩ := cut_to text a (by omega)
        obtain ⟨y,y1,y2⟩ := cut_from text b (by omega)
        refine ⟨some (x,y),LoopRounds.last ?_,?_⟩
        · simp only [pair_loop2.body,h',↓reduceIte,same',x1,y1,bind_ok,bind_tc_ok]
        · simp only [List.any_nil,Bool.false_eq_true,same,or_self,↓reduceIte]
          exact ⟨_,_,rfl,x2,y2⟩
    | succ n step =>
      intro i e le
      have inside : i.val < text.val.length := by omega
      have h' : i < Slice.len text := by show i.val < _; omega
      rw [List.drop_eq_getElem_cons inside,List.any_cons]
      cases t : blank text.val[i.val] with
      | true =>
        refine ⟨none,LoopRounds.last ?_,by simp⟩
        simp only [pair_loop2.body,h',↓reduceIte,byte_at text i inside,is_space_ok,bind_ok,bind_tc_ok]
        exact ite_eq_left t
      | false =>
        obtain ⟨j,j1,j2,j3⟩ := one_on i inside (by omega)
        obtain ⟨r,r1,r2⟩ := step j (by omega) (by omega)
        refine ⟨r,(LoopRounds.more ?_).trans r1,by rw [j3] at r2; simpa using r2⟩
        simp only [pair_loop2.body,h',↓reduceIte,byte_at text i inside,is_space_ok,j1,j2,lift,bind_ok,bind_tc_ok]
        exact ite_eq_right (Bool.eq_false_iff.mp t)
  obtain ⟨r,r1,r2⟩ := last _ b rfl (by omega)
  refine ⟨r,by simp only [pair,pair_loop0,pair_loop1,a1,b1,r1,bind_ok,bind_tc_ok],?_⟩
  simp only [pair_]
  rw [← b5]
  by_cases stop : (text.val.drop b.val).any blank ∨ b.val = text.val.length
  · rw [ite_eq_left stop] at r2
    subst r2
    rw [ite_eq_left]
    · rfl
    · rcases stop with h | h
      · simp only [Bool.or_eq_true]; exact .inr h
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  · rw [ite_eq_right stop] at r2
    obtain ⟨x,y,rfl,x1,y1⟩ := r2
    rw [ite_eq_right]
    · simp only [Option.map_some,x1,y1,← a4,part,List.drop_zero,Nat.sub_zero]
    · intro h
      rw [Bool.or_eq_true,List.isEmpty_iff] at h
      rcases h with h | h
      · have := List.drop_eq_nil_iff.mp h; exact stop (.inr (by omega))
      · exact stop (.inl h)
#print axioms name_at_ok
#print axioms pair_ok
end bald_args_macho_words
