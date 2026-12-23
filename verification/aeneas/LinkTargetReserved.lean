import LinkTargetSource

/-! The reserved-name exclusions are checked by the kernel against
the list in the generated Rust, for arbitrary byte strings. -/
open Aeneas Aeneas.Std Result bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem more {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α}
    (h : body x = ok (.cont y)) : loop body x = loop body y := by rw [loop.eq_1]; simp [h]

private theorem last {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by rw [loop.eq_1]; simp [h]

private theorem absent {names : Slice Bytes} {s : Bytes}
    (all : ∀ c ∈ names.val, c.val.map UScalar.val ∈ LinkReserved.names)
    (plain : s.val.map UScalar.val ∉ LinkReserved.names) (k i : Nat) (left : names.val.length - i = k) :
    bald_elf_reserved_symbols.one_of_loop ⟨names,i⟩ s = ok false := by
  induction k generalizing i with
  | zero =>
    have past : ¬ i < names.val.length := by omega
    exact last (by simp [bald_elf_reserved_symbols.one_of_loop.body,core.slice.iter.IteratorSliceIter.next,past])
  | succ k ih =>
    have inside : i < names.val.length := by omega
    have differ : ¬ s.val.map UScalar.val = names.val[i].val.map UScalar.val :=
      fun eq => plain (eq ▸ all _ (List.getElem_mem inside))
    have step := ih (i+1) (by omega)
    rw [bald_elf_reserved_symbols.one_of_loop] at step ⊢
    rw [more (y := ⟨names,i+1⟩) (by
      simp [bald_elf_reserved_symbols.one_of_loop.body,core.slice.iter.IteratorSliceIter.next,inside,
        core.slice.cmp.PartialEqSlice.eq_u8]
      exact differ)]
    exact step

private theorem filtered (s : Bytes) : ∃ b, bald_elf_reserved_symbols.may_be_linker_defined s = ok b := by
  unfold bald_elf_reserved_symbols.may_be_linker_defined
  dsimp only
  split
  · exact ⟨_,rfl⟩
  · rename_i long
    have size : 3 ≤ s.val.length := by simpa using long
    split
    · exact ⟨_,rfl⟩
    · match h : s.val with
      | [] | [_] => simp [h] at size
      | a::b::_ =>
        have first : Slice.index_usize s 0#usize = ok a := by simp [Slice.index_usize,h]
        have second : Slice.index_usize s 1#usize = ok b := by simp [Slice.index_usize,h]
        rw [first,bind_ok,second,bind_ok]
        repeat' split
        all_goals exact ⟨_,rfl⟩

theorem not_reserved {s : Bytes} (plain : s.val.map UScalar.val ∉ LinkReserved.names) :
    bald_elf_reserved_symbols.is_linker_defined s = ok false := by
  obtain ⟨b,filter⟩ := filtered s
  rw [bald_elf_reserved_symbols.is_linker_defined,filter,bind_ok]
  cases b with
  | false => rfl
  | true =>
    simp only [ite_true,lift,bind_ok,bald_elf_reserved_symbols.one_of,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    exact absent (by decide +kernel) plain _ 0 rfl

theorem allowed {s : Bytes} (valid : LinkReserved.ordinary (s.val.map UScalar.val)) :
    IsOrdinaryName s := by
  simp [LinkReserved.ordinary] at valid
  exact ⟨not_reserved valid.1,valid.2⟩

end LinkReference.Binding
