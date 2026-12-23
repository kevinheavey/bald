import LayoutDynStrings
import LoopRounds
import Straight

/-! The strings that the loader reads from `.dynstr`, such as filter names: each is found at its own offset. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
namespace LoaderNames
open core.iter.traits.iterator (Iterator.Yields)

/-- The size of a table after texts of these lengths, each with its NUL. -/
def size (current : Nat) (lengths : List Nat) : Nat := current + (lengths.map (· + 1)).sum

/-- The size is found exactly, or refused if it does not fit in memory. -/
theorem grown_exact {T I : Type} (into : core.iter.traits.collect.IntoIterator T Std.Usize I) (lengths : T) (i : I)
    (turn : into.into_iter lengths = ok i) (ns : List Std.Usize) (yields : into.iteratorInst.Yields i ns) (current : Std.Usize) :
    ∃ r, base.grown into current lengths = ok r ∧
      r.map (·.val) = if size current.val (ns.map (·.val)) ≤ Std.Usize.max then some (size current.val (ns.map (·.val))) else none := by
  unfold base.grown base.grown_loop
  simp only [turn,bind_ok]
  clear turn
  induction yields generalizing current with
  | nil stop =>
    refine ⟨some current,LoopRounds.last ?_,?_⟩
    · simp [base.grown_loop.body,stop]
    · have : current.val ≤ Std.Usize.max := by scalar_tac
      simp [size,this]
  | @cons s t n ns step _ ih =>
    have whole : size current.val ((n :: ns).map (·.val)) = size (current.val + n.val + 1) (ns.map (·.val)) := by
      simp [size]; omega
    have least : current.val + n.val + 1 ≤ size current.val ((n :: ns).map (·.val)) := by rw [whole]; simp [size]
    have first := Usize.checked_add_bv_spec current n
    cases one : Usize.checked_add current n with
    | none =>
      rw [one] at first
      refine ⟨none,LoopRounds.last ?_,?_⟩
      · simp [base.grown_loop.body,step,lift,one,core.option.Try.branch,core.option.FromResidual.from_residual]
      · rw [ite_eq_right (by have : Std.Usize.max < current.val + n.val := first; omega)]; rfl
    | some a =>
      rw [one] at first
      have second := Usize.checked_add_bv_spec a 1#usize
      cases two : Usize.checked_add a 1#usize with
      | none =>
        rw [two] at second
        refine ⟨none,LoopRounds.last ?_,?_⟩
        · simp [base.grown_loop.body,step,lift,one,two,core.option.Try.branch,core.option.FromResidual.from_residual]
        · rw [ite_eq_right (by dsimp only at first second; scalar_tac)]; rfl
      | some b =>
        rw [two] at second
        have is : b.val = current.val + n.val + 1 := by dsimp only at first second; scalar_tac
        obtain ⟨r,run,value⟩ := ih b
        refine ⟨r,(LoopRounds.more ?_).trans run,?_⟩
        · simp [base.grown_loop.body,step,lift,one,two,core.option.Try.branch]
        · rw [value,whole,is]

/-- The bytes of a text with its NUL. -/
def closed (s : Slice Std.U8) : List Std.U8 := s.val ++ [0#u8]

set_option linter.unusedSimpArgs false in
/-- A text goes to the end of the table. -/
theorem append_exact (table : alloc.vec.Vec Std.U8) (text : Slice Std.U8)
    (fits : table.val.length + (closed text).length ≤ Std.U32.max) :
    ∃ at_ table', base.append_string table text = ok (at_,table') ∧ at_.val = table.val.length ∧
      table'.val = table.val ++ closed text := by
  have long : (closed text).length = text.val.length + 1 := by simp [closed]
  have big : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  obtain ⟨t1,copy,is1⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 table text (fun _ _ => rfl)
    (by omega))
  obtain ⟨t2,push,is2⟩ := Straight.result (alloc.vec.Vec.push_spec t1 0#u8 (by rw [is1]; simp; omega))
  have same : Std.U32.rMax = Std.U32.max := by rw [Std.U32.max_eq]; rfl
  have small : table.val.length ≤ Std.U32.rMax := by omega
  refine ⟨UScalar.cast .U32 (alloc.vec.Vec.len table),t2,?_,?_,by rw [is2,is1,closed,List.append_assoc]⟩
  · simp [base.append_string,bald_layout_types.DynStringOffset.from_usize_unchecked,lift,massert,small,copy,push]
  · rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp; scalar_tac)

/-- Every text can be read at its offset, up to its NUL, however many there are. What the table held before stays. -/
theorem each_readable (table : alloc.vec.Vec Std.U8) (texts : Slice String) (bytes : String → Slice Std.U8)
    (known : ∀ t ∈ texts.val, alloc.string.String.as_bytes t = ok (bytes t))
    (fits : table.val.length + (texts.val.flatMap fun t => closed (bytes t)).length ≤ Std.U32.max) :
    ∃ offsets table', base.append_each table texts = ok (offsets,table') ∧
      table'.val = table.val ++ texts.val.flatMap (fun t => closed (bytes t)) ∧
      List.Forall₂ (fun t at_ => closed (bytes t) <+: table'.val.drop at_.val) texts.val offsets.val := by
  unfold base.append_each
  suffices walk : ∀ (rest : List String) (i : Nat) (table : alloc.vec.Vec Std.U8) (before : alloc.vec.Vec bald_layout_types.DynStringOffset),
      texts.val.drop i = rest → before.val.length + rest.length ≤ Std.Usize.max →
      table.val.length + (rest.flatMap fun t => closed (bytes t)).length ≤ Std.U32.max →
      ∃ offsets table', loop (fun (iter,table,offsets) => base.append_each_loop.body iter table offsets) (⟨texts,i⟩,table,before) =
          ok (offsets,table') ∧ table'.val = table.val ++ rest.flatMap (fun t => closed (bytes t)) ∧
        ∃ new, offsets.val = before.val ++ new ∧
          List.Forall₂ (fun t at_ => table.val.length ≤ at_.val ∧ closed (bytes t) <+: table'.val.drop at_.val) rest new by
    obtain ⟨offsets,table',run,whole,new,is,all⟩ := walk texts.val 0 table (alloc.vec.Vec.new _) rfl
      (by simp) fits
    refine ⟨offsets,table',?_,whole,?_⟩
    · simp only [alloc.vec.Vec.with_capacity,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,
        base.append_each_loop]
      exact run
    · rw [is]
      exact all.imp fun _ _ h => h.2
  intro rest
  induction rest with
  | nil =>
    intro i table before at_ _ _
    exact ⟨before,table,LoopRounds.last (by simp [base.append_each_loop.body,LoopRounds.noItem texts i at_]),by simp,[],by simp,.nil⟩
  | cons t rest ih =>
    intro i table before at_ room fits
    obtain ⟨next,at_,mem⟩ := LoopRounds.item texts i _ _ at_
    simp only [List.flatMap_cons,List.length_append,List.length_cons] at fits room
    obtain ⟨o,t1,add,is_o,is1⟩ := append_exact table (bytes t) (by omega)
    obtain ⟨b1,push,isb⟩ := Straight.result (alloc.vec.Vec.push_spec before o (by omega))
    obtain ⟨offsets,table',run,whole,new,is,all⟩ := ih (i+1) t1 b1 at_ (by rw [isb]; simp; omega)
      (by rw [is1,List.length_append]; omega)
    refine ⟨offsets,table',(LoopRounds.more ?_).trans run,by rw [whole,is1]; simp,o :: new,by rw [is,isb]; simp,.cons ⟨?_,?_⟩ ?_⟩
    · simp [base.append_each_loop.body,next,known t mem,add,push]
    · omega
    · rw [whole,is1,is_o,List.append_assoc,List.drop_left]
      exact List.prefix_append _ _
    · exact all.imp fun _ _ h => ⟨by have := h.1; rw [is1] at this; simp at this; omega,h.2⟩

#print axioms grown_exact
#print axioms append_exact
#print axioms each_readable
end LoaderNames
