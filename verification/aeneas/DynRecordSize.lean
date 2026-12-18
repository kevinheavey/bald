import ElfByteorder

/-! swap_records truncates an incomplete final record using this sum. -/
open Aeneas Aeneas.Std Result bald_elf_byteorder
namespace Relr.Dynamic.Wire.Extracted

private theorem sizeLoop (s : Slice Std.U8) (n i : Std.Usize) (xs : List Std.U8)
    (eq : s.val.drop i.val = xs) (fits : n.val + (xs.map UScalar.val).sum ≤ Std.Usize.max) :
    record_size_loop s n i ⦃ r => r.val = n.val + (xs.map UScalar.val).sum ⦄ := by
  induction xs generalizing i n with
  | nil =>
    have ge : ¬i < s.len := by
      have := List.drop_eq_nil_iff.mp eq
      scalar_tac
    unfold record_size_loop
    rw [loop.eq_1]
    simp [record_size_loop.body,ge]
  | cons x xs ih =>
    have len := congrArg List.length eq
    simp only [List.length_drop,List.length_cons] at len
    have lt : i.val < s.val.length := by omega
    have go : i < s.len := by scalar_tac
    have hd : s.val[i.val] = x := by
      have h := congrArg List.head? eq
      simp only [List.head?_drop, List.getElem?_eq_getElem lt,List.head?_cons,Option.some.injEq] at h
      exact h
    have rest : s.val.drop (i.val + 1) = xs := by rw [← List.drop_drop,eq];rfl
    simp only [List.map_cons,List.sum_cons,← Nat.add_assoc] at fits ⊢
    unfold record_size_loop
    rw [loop.eq_1]
    simp only [record_size_loop.body,go,ite_true,lift,bind_ok]
    step as ⟨v,hv⟩
    step as ⟨n',hn⟩
    step as ⟨i',hi⟩
    have vx : v = x := hv.trans hd
    rw [vx,Std.U8.cast_Usize_val_eq] at hn
    have run := ih n' i' (by rw [hi]; exact rest) (by rw [hn];exact fits)
    rw [hn] at run
    simpa [record_size_loop,record_size_loop.body,lift] using run

theorem recordSize (s : Slice Std.U8) (fits : (s.val.map UScalar.val).sum ≤ Std.Usize.max) :
    record_size s ⦃ r => r.val = (s.val.map UScalar.val).sum ⦄ := by
  simpa [record_size] using sizeLoop s 0#usize 0#usize s.val (by simp) (by simpa using fits)

#print axioms recordSize
end Relr.Dynamic.Wire.Extracted
