import OutputBuild
import Straight

/-! The tables of per-section counts behind the copy schedule: what each step of the schedule leaves in them. -/
open Aeneas Aeneas.Std Result
namespace bald_output_build
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Table := Slice Std.U32

/-- The table has a row for each of `n` sections, and the row of section `i` is `f i`. -/
structure Holds (s : Table) (n : Nat) (f : Nat → Nat) : Prop where
  size : s.val.length = n
  row : ∀ i (h : i < s.val.length), s.val[i].val = f i

theorem Holds.congr {s : Table} {n : Nat} {f g : Nat → Nat} (h : Holds s n f) (same : ∀ i < n, f i = g i) : Holds s n g :=
  ⟨h.size,fun i lt => (h.row i lt).trans (same i (h.size ▸ lt))⟩

theorem Holds.read {s : Table} {n : Nat} {f : Nat → Nat} (h : Holds s n f) (i : Std.Usize) (lt : i.val < n) :
    ∃ x, Slice.index_usize s i = ok x ∧ x.val = f i.val := by
  have lt : i.val < s.val.length := h.size ▸ lt
  obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec s i lt)
  exact ⟨x,run,by rw [is]; exact h.row _ lt⟩

theorem Holds.write {s : Table} {n : Nat} {f : Nat → Nat} (h : Holds s n f) (i : Std.Usize) (lt : i.val < n) (v : Std.U32) :
    ∃ t, Slice.update s i v = ok t ∧ t = Slice.set s i v ∧ Holds t n (fun j => if j = i.val then v.val else f j) := by
  have lt : i.val < s.val.length := h.size ▸ lt
  obtain ⟨t,run,is⟩ := Straight.result (Slice.update_spec s i v lt)
  have val : t.val = s.val.set i.val v := by rw [is]; simp
  refine ⟨t,run,is,by rw [val,List.length_set]; exact h.size,fun j hj => ?_⟩
  have old : j < s.val.length := by rw [val,List.length_set] at hj; exact hj
  simp only [val,List.getElem_set]
  by_cases e : i.val = j
  · simp [e]
  · simp [e,Ne.symm e,h.row j old]

theorem top32 : (UScalar.cast .Usize core.num.U32.MAX).val = Std.U32.max := by
  have a : (UScalar.cast .Usize core.num.U32.MAX).val = core.num.U32.MAX.val := by simp
  have b : core.num.U32.MAX.val = Std.U32.rMax := by simp [core.num.U32.MAX]
  have c : Std.U32.max = 4294967295 := by scalar_tac
  rw [a,b,c]; rfl

theorem zeros (n : Std.Usize) : ∃ v, alloc.vec.from_elem_global core.clone.CloneU32 0#u32 n = ok v ∧ Holds v.slice n.val (fun _ => 0) := by
  obtain ⟨v,run,val,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 0#u32 n rfl)
  have val : v.slice.val = List.replicate n.val 0#u32 := val
  exact ⟨v,run,by rw [val]; simp,fun i h => by simp [val]⟩

theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

theorem advance (lo hi : Std.Usize) (h : lo.val < hi.val) :
    ∃ j : Std.Usize, j.val = lo.val + 1 ∧
      core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  have small : lo.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]; omega
  let j := UScalar.ofNatCore (ty := .Usize) (lo.val + 1) (Nat.lt_of_le_of_lt h hi.bv.isLt)
  have val : j.val = lo.val + 1 := rfl
  refine ⟨j,val,?_⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,h,small]
  apply UScalar.eq_of_val_eq
  simp [val]

/-- Taking the first rows of a table with as many rows takes all of it. -/
theorem whole (s : Table) (m : Std.Usize) (h : s.val.length = m.val) :
    ∃ back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) s { «end» := m } = ok (s,back) ∧
      ∀ t : Table, t.val.length = m.val → back t = t := by
  obtain ⟨⟨u,back⟩,run,val,_,put⟩ := Straight.result
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨m⟩ s (by change m.val ≤ s.val.length; omega))
  have same : u = s := by
    apply Slice.ext
    simp only at val
    rw [val]; simp [List.slice,← h]
  subst same
  refine ⟨back,run,fun t ht => Slice.ext _ _ ?_⟩
  rw [put t]
  simp [List.setSlice!,h,ht]

theorem add_loop (n : Std.Usize) (c : Table) (f g : Nat → Nat) (hc : Holds c n.val g)
    (room : ∀ i < n.val, f i + g i ≤ Std.U32.max) (k : Nat) : ∀ (i : Std.Usize) (t : Table), n.val - i.val = k → i.val ≤ n.val →
      Holds t n.val (fun j => if j < i.val then f j + g j else f j) →
      ∃ out, add_counts_loop ⟨i,n⟩ c t = ok out ∧ Holds out n.val (fun j => f j + g j) := by
  induction k with
  | zero =>
    intro i t left le ht
    have step : add_counts_loop.body c ⟨i,n⟩ t = ok (.done t) := by
      unfold add_counts_loop.body; exact Straight.pass (stop i n (by omega)) _
    refine ⟨t,?_,ht.congr fun j hj => by simp [show j < i.val by omega]⟩
    unfold add_counts_loop; rw [loop.eq_def]; simp only [step,bind_ok]
  | succ k ih =>
    intro i t left le ht
    have lt : i.val < n.val := by omega
    obtain ⟨j,jv,next⟩ := advance i n lt
    obtain ⟨x,xr,xv⟩ := hc.read i lt
    obtain ⟨y,yr,yv⟩ := ht.read i lt
    simp only [Nat.lt_irrefl,ite_false] at yv
    obtain ⟨z,zr,zw,zv⟩ := Straight.plus32 y x (by rw [xv,yv]; exact room _ lt)
    obtain ⟨u,ur,_,hu⟩ := ht.write i lt z
    have step : add_counts_loop.body c ⟨i,n⟩ t = ok (.cont (⟨j,n⟩,u)) := by
      unfold add_counts_loop.body
      refine (Straight.pass next _).trans ((Straight.pass xr _).trans ((Straight.pass yr _).trans ?_))
      refine (Straight.pass (x := z) (by first | exact zr | exact congrArg ok zw) _).trans ?_
      exact Straight.pass ur _
    obtain ⟨out,run,is⟩ := ih j u (by omega) (by omega) (hu.congr fun a ha => by
      by_cases e : a = i.val
      · subst e; simp [jv,zv,xv,yv]
      · simp only [e,ite_false,jv]
        by_cases b : a < i.val
        · simp [b,show a < i.val + 1 by omega]
        · simp [b,show ¬ a < i.val + 1 by omega])
    refine ⟨out,?_,is⟩
    unfold add_counts_loop at run ⊢; rw [loop.eq_def]; simp only [step,bind_ok]; exact run

/-- Counts add up section by section. -/
theorem counts_add (t c : Table) (n : Nat) (f g : Nat → Nat) (ht : Holds t n f) (hc : Holds c n g)
    (room : ∀ i < n, f i + g i ≤ Std.U32.max) : ∃ out, add_counts t c = ok out ∧ Holds out n (fun i => f i + g i) := by
  have len : (Slice.len c).val = n := by simp; exact hc.size
  obtain ⟨back,run,put⟩ := whole t (Slice.len c) (by rw [len]; exact ht.size)
  obtain ⟨out,done_,is⟩ := add_loop (Slice.len c) c f g (len ▸ hc) (len ▸ room) _ 0#usize t rfl (by simp) (by
    rw [len]; exact ht.congr fun j _ => by simp)
  rw [len] at is
  refine ⟨out,?_,is⟩
  unfold add_counts
  refine (Straight.pass run _).trans ((Straight.pass done_ _).trans ?_)
  rw [put out (by rw [len]; exact is.size)]

/-- A chunk of files starts where the ones before it end, and moves the end past its own jobs. -/
theorem chunk_begins (b c : Table) (n : Nat) (f g : Nat → Nat) (hb : Holds b n f) (hc : Holds c n g)
    (room : ∀ i < n, f i + g i ≤ Std.U32.max) :
    ∃ start out, chunk_start b c = ok (start,out) ∧ Holds start.slice n f ∧ Holds out n (fun i => f i + g i) := by
  obtain ⟨start,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU32 b (fun _ _ => rfl))
  obtain ⟨out,run,is⟩ := counts_add b c n f g hb hc room
  exact ⟨start,out,(Straight.pass copy _).trans (Straight.pass run _),same ▸ hb,is⟩

theorem starts_loop (n : Std.Usize) (c : Table) (f g : Nat → Nat) (hc : Holds c n.val g)
    (room : ∀ i < n.val, f i + g i ≤ Std.U32.max) (k : Nat) : ∀ (i : Std.Usize) (r b : Table) (old : Nat → Nat), n.val - i.val = k → i.val ≤ n.val →
      Holds r n.val (fun j => if j < i.val then f j else old j) →
      Holds b n.val (fun j => if j < i.val then f j + g j else f j) →
      ∃ row out, file_starts_loop ⟨i,n⟩ c r b = ok (row,out) ∧ Holds row n.val f ∧ Holds out n.val (fun j => f j + g j) := by
  induction k with
  | zero =>
    intro i r b old left le hr hb
    have step : file_starts_loop.body c ⟨i,n⟩ r b = ok (.done (r,b)) := by
      unfold file_starts_loop.body; exact Straight.pass (stop i n (by omega)) _
    refine ⟨r,b,?_,hr.congr fun j hj => by simp [show j < i.val by omega],hb.congr fun j hj => by simp [show j < i.val by omega]⟩
    unfold file_starts_loop; rw [loop.eq_def]; simp only [step,bind_ok]
  | succ k ih =>
    intro i r b old left le hr hb
    have lt : i.val < n.val := by omega
    obtain ⟨j,jv,next⟩ := advance i n lt
    obtain ⟨x,xr,xv⟩ := hc.read i lt
    obtain ⟨y,yr,yv⟩ := hb.read i lt
    simp only [Nat.lt_irrefl,ite_false] at yv
    obtain ⟨z,zr,zw,zv⟩ := Straight.plus32 y x (by rw [xv,yv]; exact room _ lt)
    obtain ⟨s,sr,_,hs⟩ := hr.write i lt y
    obtain ⟨u,ur,_,hu⟩ := hb.write i lt z
    have step : file_starts_loop.body c ⟨i,n⟩ r b = ok (.cont (⟨j,n⟩,s,u)) := by
      unfold file_starts_loop.body
      refine (Straight.pass next _).trans ((Straight.pass yr _).trans ((Straight.pass sr _).trans ((Straight.pass xr _).trans ?_)))
      refine (Straight.pass (x := z) (by first | exact zr | exact congrArg ok zw) _).trans ?_
      exact Straight.pass ur _
    obtain ⟨row,out,run,is⟩ := ih j s u old (by omega) (by omega) (hs.congr fun a ha => by
        by_cases e : a = i.val
        · subst e; simp [jv,yv]
        · simp only [e,ite_false,jv]
          by_cases b : a < i.val
          · simp [b,show a < i.val + 1 by omega]
          · simp [b,show ¬ a < i.val + 1 by omega])
      (hu.congr fun a ha => by
        by_cases e : a = i.val
        · subst e; simp [jv,zv,xv,yv]
        · simp only [e,ite_false,jv]
          by_cases b : a < i.val
          · simp [b,show a < i.val + 1 by omega]
          · simp [b,show ¬ a < i.val + 1 by omega])
    refine ⟨row,out,?_,is⟩
    unfold file_starts_loop at run ⊢; rw [loop.eq_def]; simp only [step,bind_ok]; exact run

/-- Each file starts where the ones before it end. -/
theorem file_begins (r b c : Table) (n : Nat) (f g : Nat → Nat) (hr : r.val.length = n) (hb : Holds b n f) (hc : Holds c n g)
    (room : ∀ i < n, f i + g i ≤ Std.U32.max) :
    ∃ row out, file_starts r b c = ok (row,out) ∧ Holds row n f ∧ Holds out n (fun i => f i + g i) := by
  have len : (Slice.len c).val = n := by simp; exact hc.size
  obtain ⟨back,run,put⟩ := whole r (Slice.len c) (by rw [len]; exact hr)
  obtain ⟨back',run',put'⟩ := whole b (Slice.len c) (by rw [len]; exact hb.size)
  obtain ⟨row,out,done_,is,is'⟩ := starts_loop (Slice.len c) c f g (len ▸ hc) (len ▸ room) _ 0#usize r b
    (fun j => if h : j < r.val.length then r.val[j].val else 0) rfl (by simp)
    ⟨by rw [len]; exact hr,fun j h => by simp [h]⟩ (by rw [len]; exact hb.congr fun j _ => by simp)
  rw [len] at is is'
  refine ⟨row,out,?_,is,is'⟩
  unfold file_starts
  refine (Straight.pass run _).trans ((Straight.pass run' _).trans ((Straight.pass done_ _).trans ?_))
  change ok (back row,back' out) = _
  rw [put row (by rw [len]; exact is.size),put' out (by rw [len]; exact is'.size)]

#print axioms counts_add
#print axioms chunk_begins
#print axioms file_begins
end bald_output_build
