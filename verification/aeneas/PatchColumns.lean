import PatchEncode

/-! The reader's half-open ranges recover exactly the three following
fields of a saved relocation. These lemmas include the array bounds. -/
open Aeneas Aeneas.Std Result patch
namespace Wasm.Patch

abbrev column (r : Record) (a b : Std.Usize) :=
  core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) r ⟨a,b⟩

theorem segment {α : Type} {xs : List α} (front middle back : List α) (a b : Nat)
    (eq : xs = front ++ middle ++ back) (lo : a = front.length)
    (hi : b = a + middle.length) : xs.slice a b = middle := by
  subst xs b a
  simp [List.slice,List.append_assoc]

private theorem part {n : Std.Usize} (r : Record) (a b : Std.Usize)
    (field : Std.Array Std.U8 n) (front back : List Std.U8)
    (eq : r.val = front ++ field.val ++ back) (lo : a.val = front.length)
    (hi : b.val = a.val + n.val) : column r a b = ok field.to_slice := by
  have bound : b.val ≤ 21 := by
    have h := congrArg List.length eq
    simp at h
    omega
  obtain ⟨s,run,content,_⟩ := returned (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    ⟨a,b⟩ r.to_slice (by simp; omega) (by simpa using bound))
  have agree : s = field.to_slice := by
    apply Slice.ext
    rw [content]
    simpa [Array.to_slice] using segment front field.val back a.val b.val eq lo (by simpa using hi)
  subst s
  exact run

theorem kind (r : Reloc) : (record r).index_usize 0#usize = ok r.kind := by
  simp [Std.Array.index_usize,record]

theorem offset (r : Reloc) : column (record r) 1#usize 9#usize = ok (word r.offset).to_slice := by
  apply part _ _ _ _ [r.kind]
    ((core.num.U32.to_le_bytes r.index).val ++ (core.num.I64.to_le_bytes r.addend).val) <;>
    simp [record,List.append_assoc]

theorem index (r : Reloc) :
    column (record r) 9#usize 13#usize = ok (core.num.U32.to_le_bytes r.index).to_slice := by
  apply part _ _ _ _ (r.kind :: (word r.offset).val) (core.num.I64.to_le_bytes r.addend).val <;>
    simp [record,List.append_assoc]

theorem addend (r : Reloc) :
    column (record r) 13#usize 21#usize = ok (core.num.I64.to_le_bytes r.addend).to_slice := by
  apply part _ _ _ _ (r.kind :: ((word r.offset).val ++ (core.num.U32.to_le_bytes r.index).val)) [] <;>
    simp [record,List.append_assoc]

end Wasm.Patch
