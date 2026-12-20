import LinkTargetSource

/-! The reserved-name exclusions are checked by the kernel against
the comparison tree generated from Rust, for arbitrary byte strings. -/
open Aeneas Aeneas.Std Result bald_elf_replace_resolve
namespace LinkReference.Binding
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem mismatch {s : Bytes} {n : Std.Usize}
    (plain : s.val.map UScalar.val ∉ LinkReserved.names) (size : Slice.len s = n)
    {a : Std.Array Std.U8 n} (reserved : a.val.map UScalar.val ∈ LinkReserved.names) :
    core.intrinsics.slice_prefix_mismatch s a.to_slice n = ok 1#i32 := by
  have diff : s.val ≠ a.val := fun h => plain (h.symm ▸ reserved)
  have len : s.val.length = n.val := by rw [← size]; simp
  unfold core.intrinsics.slice_prefix_mismatch
  simp [Slice.length,len,Array.val_to_slice,List.take_of_length_le len.le,List.take_of_length_le (le_of_eq a.property),diff]

private theorem checkLength {n : Std.Usize} {s : Bytes} {x y : Result Bool}
    (hit : Slice.len s = n → x = ok false) (miss : y = ok false) :
    (if Slice.len s = n then x else y) = ok false := by split; exact hit ‹_›; exact miss

private theorem three {s : Bytes} (h : Slice.len s = 3#usize) :
    ∃ a b c, s.val = [a,b,c] := by
  have size : s.val.length = 3 := by rw [← show (Slice.len s).val = s.val.length by simp,h]; rfl
  generalize s.val = xs at *
  match xs with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at size

private theorem not_end {s : Bytes} (plain : s.val.map UScalar.val ∉ LinkReserved.names)
    (h : Slice.len s = 3#usize) :
    (do
      let i ← Slice.index_usize s 0#usize
      match i with
      | 101#uscalar =>
        let i1 ← Slice.index_usize s 1#usize
        match i1 with
        | 110#uscalar =>
          let i2 ← Slice.index_usize s 2#usize
          match i2 with
          | 100#uscalar => ok true
          | _ => ok false
        | _ => ok false
      | _ => ok false) = ok false := by
  obtain ⟨a,b,c,eq⟩ := three h
  simp [Slice.index_usize,eq]
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  exfalso
  apply plain
  rw [eq]
  decide +kernel

theorem not_reserved {s : Bytes} (plain : s.val.map UScalar.val ∉ LinkReserved.names) :
    bald_elf_reserved_symbols.is_linker_defined s = ok false := by
  simp only [bald_elf_reserved_symbols.is_linker_defined,lift,bind_ok]
  repeat
    apply checkLength
    · intro h
      repeat
        rw [mismatch plain h]
        swap
        decide +kernel
        simp only [bind_ok]
      first | rfl | exact not_end plain h
  rfl

theorem allowed {s : Bytes} (valid : LinkReserved.ordinary (s.val.map UScalar.val)) :
    IsOrdinaryName s := by
  simp [LinkReserved.ordinary] at valid
  exact ⟨not_reserved valid.1,valid.2⟩

end LinkReference.Binding
