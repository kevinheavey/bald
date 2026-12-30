import WasmImportNames
import ParseRun

/-! The order of imported functions and tags has each of them once, and those of one kind by their numbers. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_import_names ParseRun
namespace WasmImportOrder

abbrev Rank := Option (Std.Usize × Std.Usize)
abbrev Order := alloc.vec.Vec (Std.U8 × Std.U32)

/-- The order has the functions below `f` and the tags below `t`. -/
def Has (o : List (Std.U8 × Std.U32)) (f t : Nat) : Prop :=
  (o.filter fun p => p.1 = 0#u8).map (·.2.val) = List.range f ∧ (o.filter fun p => ¬p.1 = 0#u8).map (·.2.val) = List.range t

theorem Has.function {o : List (Std.U8 × Std.U32)} {f t : Nat} (h : Has o f t) {n : Std.U32} (is : n.val = f) : Has (o ++ [(0#u8,n)]) (f+1) t := by
  constructor
  · simp only [List.filter_append,List.map_append,h.1,List.range_succ]; simp [is]
  · simp only [List.filter_append,List.map_append,h.2]; simp

theorem Has.tag {o : List (Std.U8 × Std.U32)} {f t : Nat} (h : Has o f t) {n : Std.U32} (is : n.val = t) : Has (o ++ [(4#u8,n)]) f (t+1) := by
  constructor
  · simp only [List.filter_append,List.map_append,h.1]; simp
  · simp only [List.filter_append,List.map_append,h.2,List.range_succ]; simp [is]

private theorem pushed {v w : Order} {x} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases same h; simp
  · cases failed h

private theorem next {i j : Std.Usize} {n : Nat} (below : i.val < n) (small : n < 2^32) (h : i + 1#usize = ok j ∨ ok (Std.Usize.wrapping_add i 1#usize) = ok j) :
    j.val = i.val+1 := by
  rcases h with h | h
  · simpa using plus h
  · rw [← same h]
    have wide : i.val+1 < UScalar.size .Usize := by
      have : 2^32 ≤ Std.Usize.max+1 := by scalar_tac
      have big := Std.Usize.max_def
      have : UScalar.size .Usize = Std.Usize.max+1 := by
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.size,big,h,Std.Usize.size,Std.Usize.numBits]
      omega
    rw [show (Std.Usize.wrapping_add i 1#usize).val = (i.val+1) % UScalar.size .Usize from UScalar.wrapping_add_val_eq _ _]
    exact Nat.mod_eq_of_lt wide

private theorem narrow {i : Std.Usize} {n : Nat} (below : i.val < n) (small : n < 2^32) : (UScalar.cast .U32 i : Std.U32).val = i.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)

theorem step_ok {fs ts : Slice Rank} {o : Order} {f t : Std.Usize} {r} (few : fs.val.length < 2^32 ∧ ts.val.length < 2^32)
    (inside : f.val ≤ fs.val.length ∧ t.val ≤ ts.val.length) (has : Has o.val f.val t.val) (run : type_import_order.merge_loop.body fs ts o f t = ok r) :
    (∃ o' f' t', r = cont (o',f',t') ∧ f'.val+t'.val = f.val+t.val+1 ∧ f'.val ≤ fs.val.length ∧ t'.val ≤ ts.val.length ∧ Has o'.val f'.val t'.val) ∨
      r = done o ∧ f.val = fs.val.length ∧ t.val = ts.val.length := by
  have len (s : Slice Rank) : (Slice.len s).val = s.val.length := by simp
  unfold type_import_order.merge_loop.body at run
  have function {o'} {i : Std.U32} {f'} (below : f.val < fs.val.length) (cast : lift (UScalar.cast .U32 f) = ok i) (push : alloc.vec.Vec.push o (0#u8,i) = ok o')
      (more : f + 1#usize = ok f' ∨ ok (Std.Usize.wrapping_add f 1#usize) = ok f') :
      f'.val+t.val = f.val+t.val+1 ∧ f'.val ≤ fs.val.length ∧ t.val ≤ ts.val.length ∧ Has o'.val f'.val t.val := by
    have is := next below few.1 more
    refine ⟨by omega,by omega,inside.2,?_⟩
    cases same cast
    rw [pushed push,is]
    exact has.function (narrow below few.1)
  have tag {o'} {i : Std.U32} {t'} (below : t.val < ts.val.length) (cast : lift (UScalar.cast .U32 t) = ok i) (push : alloc.vec.Vec.push o (4#u8,i) = ok o')
      (more : t + 1#usize = ok t' ∨ ok (Std.Usize.wrapping_add t 1#usize) = ok t') :
      f.val+t'.val = f.val+t.val+1 ∧ f.val ≤ fs.val.length ∧ t'.val ≤ ts.val.length ∧ Has o'.val f.val t'.val := by
    have is := next below few.2 more
    refine ⟨by omega,inside.1,by omega,?_⟩
    cases same cast
    rw [pushed push,is]
    exact has.tag (narrow below few.2)
  have different (h : ¬t = Slice.len ts) : t.val < ts.val.length := by
    have : t.val ≠ (Slice.len ts).val := fun e => h (UScalar.eq_of_val_eq e)
    rw [len] at this
    omega
  have full (h : ¬f < Slice.len fs) : f.val = fs.val.length := by
    have : ¬f.val < (Slice.len fs).val := h
    rw [len] at this
    omega
  have some_ (h : f < Slice.len fs) : f.val < fs.val.length := by
    have : f.val < (Slice.len fs).val := h
    rwa [len] at this
  have all (h : ¬t < Slice.len ts) : t.val = ts.val.length := by
    have : ¬t.val < (Slice.len ts).val := h
    rw [len] at this
    omega
  dsimp only at run
  split at run
  · rename_i below
    split at run
    · obtain ⟨_,cast,run⟩ := bind_ok.mp run
      obtain ⟨_,push,run⟩ := bind_ok.mp run
      obtain ⟨_,more,run⟩ := bind_ok.mp run
      cases same run
      exact .inl ⟨_,_,_,rfl,function (some_ below) cast push (by first | exact .inl more | exact .inr more)⟩
    · rename_i left_
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      split at run <;>
      · obtain ⟨_,cast,run⟩ := bind_ok.mp run
        obtain ⟨_,push,run⟩ := bind_ok.mp run
        obtain ⟨_,more,run⟩ := bind_ok.mp run
        cases same run
        first
        | exact .inl ⟨_,_,_,rfl,function (some_ below) cast push (by first | exact .inl more | exact .inr more)⟩
        | exact .inl ⟨_,_,_,rfl,tag (different left_) cast push (by first | exact .inl more | exact .inr more)⟩
  · rename_i above
    split at run
    · rename_i below
      have low : t.val < ts.val.length := by
        have : t.val < (Slice.len ts).val := below
        rwa [len] at this
      have : ¬t = Slice.len ts := fun e => by rw [e,len] at low; omega
      rw [ite_eq_right this] at run
      obtain ⟨_,cast,run⟩ := bind_ok.mp run
      obtain ⟨_,push,run⟩ := bind_ok.mp run
      obtain ⟨_,more,run⟩ := bind_ok.mp run
      cases same run
      exact .inl ⟨_,_,_,rfl,tag low cast push (by first | exact .inl more | exact .inr more)⟩
    · cases same run
      exact .inr ⟨rfl,full above,all (by assumption)⟩

theorem loop_ok {fs ts : Slice Rank} (few : fs.val.length < 2^32 ∧ ts.val.length < 2^32) (n : Nat) : ∀ {o w : Order} {f t : Std.Usize},
    fs.val.length+ts.val.length = f.val+t.val+n → (f.val ≤ fs.val.length ∧ t.val ≤ ts.val.length) → Has o.val f.val t.val →
    type_import_order.merge_loop fs ts o f t = ok w → Has w.val fs.val.length ts.val.length := by
  induction n with
  | zero =>
    intro o w f t left_ inside has run
    unfold type_import_order.merge_loop at run
    rw [loop.eq_def] at run
    obtain ⟨r,go,run⟩ := bind_ok.mp run
    rcases step_ok few inside has go with ⟨o',f',t',rfl,sum,h1,h2,_⟩ | ⟨rfl,h1,h2⟩
    · omega
    · cases same run
      rwa [h1,h2] at has
  | succ n ih =>
    intro o w f t left_ inside has run
    unfold type_import_order.merge_loop at run
    rw [loop.eq_def] at run
    obtain ⟨r,go,run⟩ := bind_ok.mp run
    rcases step_ok few inside has go with ⟨o',f',t',rfl,sum,h1,h2,more⟩ | ⟨rfl,h1,h2⟩
    · exact ih (by omega) ⟨h1,h2⟩ more run
    · omega

/-- **Each import is in the order once.** -/
theorem merge_ok {fs ts : Slice Rank} {o : Order} (few : fs.val.length < 2^32 ∧ ts.val.length < 2^32)
    (run : type_import_order.merge fs ts = ok o) : Has o.val fs.val.length ts.val.length := by
  unfold type_import_order.merge at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  exact loop_ok few _ (by simp; rfl) ⟨by simp,by simp⟩ (by simp [Has,alloc.vec.Vec.with_capacity]) run

#print axioms merge_ok
end WasmImportOrder
