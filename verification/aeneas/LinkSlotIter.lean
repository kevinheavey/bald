import Aeneas

/-! Enumerate the suffix starting at sh_info. The iterator index and
counter agree, but neither is an absolute ELF symbol number. -/
open Aeneas Aeneas.Std Result
open core.iter.adapters.enumerate core.slice.iter
namespace LinkReference.Slots

def cursor {α : Type} (s : Slice α) (first off : Std.Usize) : Enumerate (Iter α) :=
  ⟨⟨s.drop first,off.val⟩,off⟩

variable {α : Type} {s : Slice α} {first off i j : Std.Usize} {a : α}

private theorem nextAt (t : Slice α) (k : Nat) (read : t.val[k]? = some a) :
    IteratorSliceIter.next ⟨t,k⟩ = ok (some a,⟨t,k+1⟩) := by
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp read
  simp [IteratorSliceIter.next,lt]
  exact eq

theorem next (pos : i.val = first.val + off.val) (read : s.val[i.val]? = some a)
    (inc : off + 1#usize = ok j) (val : j.val = off.val + 1) :
    IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) (cursor s first off) =
      ok (some (off,a),cursor s first j) := by
  have slot : (s.drop first).val[off.val]? = some a := by
    simp only [Slice.drop,Slice.from_val,List.getElem?_drop,← pos,read]
  simp [IteratorEnumerate.next,cursor,nextAt _ _ slot,inc,val]

theorem stop (last : first.val + off.val = s.val.length) :
    IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) (cursor s first off) =
      ok (none,cursor s first off) := by
  have endPos : ¬off.val < s.val.length - first.val := by omega
  simp [IteratorEnumerate.next,IteratorSliceIter.next,cursor,endPos]

end LinkReference.Slots
