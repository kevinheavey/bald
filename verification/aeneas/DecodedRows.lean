import InputCacheIndex
import Straight

/-! The rows of a relink cache are decoded in order by one worker, or into
separate slots by several. Both give the same rows and hashes. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow
open bald_input_cache_index
namespace DecodedRows

variable {T F G : Type}

def entry : Decision T → Option T
  | .Index t => some t
  | _ => none

/-- The hash slot of a row. A row left out has hash zero. -/
def code (h : T → Std.U64) : Decision T → Std.U64
  | .Index t => h t
  | _ => 0#u64

def good : Decision T → Bool
  | .Invalid => false
  | _ => true

theorem keep_exact (I : core.ops.function.Fn G T Std.U64) (hash : G) (h : T → Std.U64) (hashes : ∀ t, I.call hash t = ok (h t))
    (d : Decision T) (valid : Bool) : keep_row I d hash valid = ok ((entry d,code h d),valid && good d) := by
  cases d <;> simp [keep_row,entry,code,good,hashes]

private theorem unroll_collect (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (count : Std.Usize) (f : F) (g : G)
    (es : alloc.vec.Vec (Option T)) (hs : alloc.vec.Vec Std.U64) (v : Bool) (a : Std.Usize) :
    collect_rows_loop D I count f g es hs v a = (do
      let r ← collect_rows_loop.body D I count f g es hs v a
      match r with
      | cont x => collect_rows_loop D I count f g x.1 x.2.1 x.2.2.1 x.2.2.2
      | done r => ok r) := by
  unfold collect_rows_loop
  rw [loop.eq_def]
  refine congrArg (collect_rows_loop.body D I count f g es hs v a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem unroll_fill (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (first : Std.Usize) (f : F) (g : G)
    (es : Slice (Option T)) (hs : Slice Std.U64) (v : Bool) (a : Std.Usize) :
    fill_rows_loop D I first es hs f g v a = (do
      let r ← fill_rows_loop.body D I first f g es hs v a
      match r with
      | cont x => fill_rows_loop D I first x.1 x.2.1 f g x.2.2.1 x.2.2.2
      | done r => ok r) := by
  unfold fill_rows_loop
  rw [loop.eq_def]
  refine congrArg (fill_rows_loop.body D I first f g es hs v a >>= ·) (funext fun r => ?_)
  cases r <;> rfl

private theorem range_split {α : Type} (g : Nat → α) (a n : Nat) :
    (List.range (n + 1)).map (fun i => g (a + i)) = g a :: (List.range n).map fun i => g (a + 1 + i) := by
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  refine congrArg₂ _ rfl (List.map_congr_left fun i _ => congrArg g ?_)
  change a + (i + 1) = _
  omega

private theorem all_split (g : Nat → Bool) (a n : Nat) :
    (List.range (n + 1)).all (fun i => g (a + i)) = (g a && (List.range n).all fun i => g (a + 1 + i)) := by
  have h := congrArg (fun l : List Bool => l.all id) (range_split g a n)
  rw [List.all_map,List.all_cons,List.all_map] at h
  exact h

private theorem collect_from (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (f : F) (g : G)
    (count : Std.Usize) (d : Nat → Decision T) (h : T → Std.U64) (decodes : ∀ i : Std.Usize, i.val < count.val → D.call f i = ok (d i.val))
    (hashes : ∀ t, I.call g t = ok (h t)) : ∀ (n : Nat) (a : Std.Usize) (es : alloc.vec.Vec (Option T)) (hs : alloc.vec.Vec Std.U64) (v : Bool),
      a.val + n = count.val → es.val.length = a.val → hs.val.length = a.val →
      ∃ es' hs', collect_rows_loop D I count f g es hs v a = ok (es',hs',v && (List.range n).all fun i => good (d (a.val + i))) ∧
        es'.val = es.val ++ (List.range n).map (fun i => entry (d (a.val + i))) ∧ hs'.val = hs.val ++ (List.range n).map fun i => code h (d (a.val + i)) := by
  intro n
  have top : count.val ≤ Usize.max := by scalar_tac
  induction n with
  | zero =>
    intro a es hs v e _ _
    refine ⟨es,hs,?_,by simp,by simp⟩
    rw [unroll_collect]
    unfold collect_rows_loop.body
    have : ¬ a < count := by rw [UScalar.lt_equiv]; omega
    simp [this]
  | succ n ih =>
    intro a es hs v e l1 l2
    have lt : a.val < count.val := by omega
    have lt' : a < count := (UScalar.lt_equiv _ _).mpr lt
    obtain ⟨es1,p1,e1⟩ := Straight.result (alloc.vec.Vec.push_spec es (entry (d a.val)) (by scalar_tac))
    obtain ⟨hs1,p2,e2⟩ := Straight.result (alloc.vec.Vec.push_spec hs (code h (d a.val)) (by scalar_tac))
    obtain ⟨b,add,wrap,eb⟩ := Straight.plusSize a 1#usize (by change a.val + 1 ≤ _; omega)
    change b.val = a.val + 1 at eb
    obtain ⟨es',hs',run,x,y⟩ := ih b es1 hs1 (v && good (d a.val)) (by omega) (by rw [e1,List.length_append,l1,eb]; rfl) (by rw [e2,List.length_append,l2,eb]; rfl)
    refine ⟨es',hs',?_,?_,?_⟩
    · rw [unroll_collect]
      unfold collect_rows_loop.body
      simp only [lt',ite_true,decodes a lt,keep_exact I g h hashes,p1,p2,add,wrap,lift,uncurry,bind_ok,bind_tc_ok]
      rw [run,all_split (fun i => good (d i)),eb,Bool.and_assoc]
    · rw [x,e1,range_split (fun i => entry (d i)),eb,List.append_assoc]; rfl
    · rw [y,e2,range_split (fun i => code h (d i)),eb,List.append_assoc]; rfl

/-- One worker gives every row in order, and the flag tells whether all are valid. -/
theorem collect_exact (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (f : F) (g : G)
    (count : Std.Usize) (d : Nat → Decision T) (h : T → Std.U64) (decodes : ∀ i : Std.Usize, i.val < count.val → D.call f i = ok (d i.val))
    (hashes : ∀ t, I.call g t = ok (h t)) :
    ∃ es hs, collect_rows D I count f g = ok (es,hs,(List.range count.val).all fun i => good (d i)) ∧
      es.val = (List.range count.val).map (fun i => entry (d i)) ∧ hs.val = (List.range count.val).map fun i => code h (d i) := by
  obtain ⟨es,hs,run,x,y⟩ := collect_from D I f g count d h decodes hashes count.val 0#usize (alloc.vec.Vec.with_capacity _ count)
    (alloc.vec.Vec.with_capacity _ count) true (Nat.zero_add _) rfl rfl
  have z : (0#usize : Std.Usize).val = 0 := rfl
  simp only [z,Nat.zero_add,Bool.true_and] at run x y
  exact ⟨es,hs,run,x.trans (List.nil_append _),y.trans (List.nil_append _)⟩

private theorem stored {α : Type} (l : List α) (x : α) (k : Nat) (h : k < l.length) :
    (l.set k x).take (k + 1) = l.take k ++ [x] ∧ (l.set k x).drop (k + 1) = l.drop (k + 1) := by
  constructor
  · rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact h),List.getElem_set_self,List.take_set_of_le (Nat.le_refl k)]
  · exact List.drop_set_of_lt (Nat.lt_succ_self k)

private theorem fill_from (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (f : F) (g : G)
    (first : Std.Usize) (len : Nat) (d : Nat → Decision T) (h : T → Std.U64) (fits : first.val + len ≤ Usize.max)
    (decodes : ∀ i : Std.Usize, i.val < first.val + len → D.call f i = ok (d i.val))
    (hashes : ∀ t, I.call g t = ok (h t)) : ∀ (n : Nat) (a : Std.Usize) (es : Slice (Option T)) (hs : Slice Std.U64) (v : Bool),
      a.val + n = len → es.val.length = len → hs.val.length = len →
      ∃ es' hs', fill_rows_loop D I first es hs f g v a = ok (v && (List.range n).all (fun i => good (d (first.val + a.val + i))),es',hs') ∧
        es'.val = es.val.take a.val ++ (List.range n).map (fun i => entry (d (first.val + a.val + i))) ∧
        hs'.val = hs.val.take a.val ++ (List.range n).map fun i => code h (d (first.val + a.val + i)) := by
  intro n
  induction n with
  | zero =>
    intro a es hs v e l1 l2
    refine ⟨es,hs,?_,by simp [List.take_of_length_le (show es.val.length ≤ a.val by omega)],by simp [List.take_of_length_le (show hs.val.length ≤ a.val by omega)]⟩
    rw [unroll_fill]
    unfold fill_rows_loop.body
    have : ¬ a < es.len := by rw [UScalar.lt_equiv]; change ¬ a.val < es.val.length; omega
    simp [this]
  | succ n ih =>
    intro a es hs v e l1 l2
    have lt' : a < es.len := by rw [UScalar.lt_equiv]; change a.val < es.val.length; omega
    obtain ⟨c,add,wrap,ec⟩ := Straight.plusSize first a (by omega)
    obtain ⟨b,add',wrap',eb⟩ := Straight.plusSize a 1#usize (by change a.val + 1 ≤ _; omega)
    change b.val = a.val + 1 at eb
    obtain ⟨⟨o,back⟩,cut,eo,eback⟩ := Straight.result (Slice.index_mut_usize_spec es a (by change a.val < es.val.length; omega))
    have same : back o = es := by
      rw [eback,eo]; exact Slice.ext _ _ (by simp)
    obtain ⟨es1,p1,e1⟩ := Straight.result (Slice.update_spec es a (entry (d c.val)) (by change a.val < es.val.length; omega))
    obtain ⟨hs1,p2,e2⟩ := Straight.result (Slice.update_spec hs a (code h (d c.val)) (by change a.val < hs.val.length; omega))
    have e1 : es1.val = es.val.set a.val (entry (d c.val)) := by rw [e1]; simp
    have e2 : hs1.val = hs.val.set a.val (code h (d c.val)) := by rw [e2]; simp
    obtain ⟨es',hs',run,x,y⟩ := ih b es1 hs1 (v && good (d c.val)) (by omega) (by rw [e1,List.length_set,l1]) (by rw [e2,List.length_set,l2])
    refine ⟨es',hs',?_,?_,?_⟩
    · rw [unroll_fill]
      unfold fill_rows_loop.body
      simp only [lt',ite_true,add,wrap,add',wrap',decodes c (by omega),keep_exact I g h hashes,cut,same,p1,p2,lift,uncurry,bind_ok,bind_tc_ok]
      rw [run,all_split (fun i => good (d i)),eb,ec,Bool.and_assoc,Nat.add_assoc]
    · rw [x,e1,eb,(stored _ _ _ (by omega)).1,range_split (fun i => entry (d i)),ec,List.append_assoc,Nat.add_assoc]; rfl
    · rw [y,e2,eb,(stored _ _ _ (by omega)).1,range_split (fun i => code h (d i)),ec,List.append_assoc,Nat.add_assoc]; rfl

/-- One of several workers overwrites each of its slots with the row at that place, whatever the slots held. -/
theorem fill_exact (D : core.ops.function.Fn F Std.Usize (Decision T)) (I : core.ops.function.Fn G T Std.U64) (f : F) (g : G)
    (first : Std.Usize) (es : Slice (Option T)) (hs : Slice Std.U64) (d : Nat → Decision T) (h : T → Std.U64) (same : hs.val.length = es.val.length)
    (fits : first.val + es.val.length ≤ Usize.max) (decodes : ∀ i : Std.Usize, i.val < first.val + es.val.length → D.call f i = ok (d i.val))
    (hashes : ∀ t, I.call g t = ok (h t)) :
    ∃ es' hs', fill_rows D I first es hs f g = ok ((List.range es.val.length).all (fun i => good (d (first.val + i))),es',hs') ∧
      es'.val = (List.range es.val.length).map (fun i => entry (d (first.val + i))) ∧
      hs'.val = (List.range es.val.length).map fun i => code h (d (first.val + i)) := by
  obtain ⟨es',hs',run,x,y⟩ := fill_from D I f g first es.val.length d h fits decodes hashes es.val.length 0#usize es hs true (Nat.zero_add _) rfl same
  have z : (0#usize : Std.Usize).val = 0 := rfl
  simp only [z,Nat.add_zero,Bool.true_and,List.take_zero,List.nil_append] at run x y
  exact ⟨es',hs',run,x,y⟩

/-- Pieces of `per` slots and a last shorter one join to the serial rows. -/
theorem pieces_join {α : Type} (g : Nat → α) (per last m : Nat) :
    (List.range m).flatMap (fun k => (List.range per).map fun i => g (k * per + i)) ++ (List.range last).map (fun i => g (m * per + i)) =
      (List.range (m * per + last)).map g := by
  have full : (List.range m).flatMap (fun k => (List.range per).map fun i => g (k * per + i)) = (List.range (m * per)).map g := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ,List.flatMap_append,ih,Nat.succ_mul,List.range_add,List.map_append,List.map_map]
      simp [Function.comp_def]
  rw [full,List.range_add,List.map_append,List.map_map]; rfl

#print axioms keep_exact
#print axioms collect_exact
#print axioms fill_exact
#print axioms pieces_join
end DecodedRows
