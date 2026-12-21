import LinkGlobalUndefined
import LinkBatchPublished

/-! On the original-name path the resolver borrows exactly the
stored length from the linked string table. The NUL check on the
input row proves both the host addition and the slice bound. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

def borrow (strings : Binding.Bytes) (off : Std.U32) (len : Std.Usize) : Result Binding.Bytes := do
  let start := UScalar.cast .Usize off
  let last ← start + len
  if last.val ≤ strings.val.length then
    let xs := (strings.val.drop start.val).take len.val
    ok (.from xs (by
      have cap := strings.property
      simp only [xs,List.length_take,List.length_drop]
      omega))
  else fail .arrayOutOfBounds

variable {b : ByteArray} {t : Section} {h : t.size ≤ Std.Usize.max} {xs : List Nat}
    {off : Std.U32} {len : Std.Usize}

theorem borrowed (spell : StringBytes b (t.start+off.val) (t.start+t.size) xs)
    (length : len.val = xs.length) :
    ∃ word, borrow (Binding.table b t h) off len = ok word ∧
      word.val.map UScalar.val = xs ∧ off.val + len.val < t.size := by
  obtain ⟨_,limit,_,prior⟩ := spell
  have endAt : off.val + len.val < t.size := by omega
  obtain ⟨last,call,value⟩ := Keys.returned (UScalar.add_spec (x := UScalar.cast .Usize off)
    (y := len) (by rw [Keys.wide,UScalar.max_USize_eq]; omega))
  rw [Keys.wide] at value
  have room : last.val ≤ (Binding.table b t h).val.length := by rw [Binding.table_length]; omega
  simp only [borrow,call,bind_ok,ite_eq_left room]
  refine ⟨_,rfl,?_,endAt⟩
  rw [Slice.from_val,Keys.wide,length]
  apply List.ext_getElem
  · rw [List.length_map,List.length_take,List.length_drop,Binding.table_length]
    omega
  intro i _ lt
  rw [List.getElem_map,List.getElem_take,List.getElem_drop,Binding.table_byte,
    ← Nat.add_assoc,(prior i lt).1]

end LinkReference.Batch
