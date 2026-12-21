import LinkKeyRank

/-! The unchecked occurrence path and the optional name index agree
at every present key. A lookup of an absent key needs no base. -/
open Aeneas Aeneas.Std Result Wasm.Marks
open KeyNumbers.bald_resolve_names
namespace LinkReference.Keys

structure Table where
  bases : Slice Std.U32
  words : Slice Std.U64

def Present (t : Table) (k : Std.Usize) (id : Std.U32) : Prop :=
  0 < k.val ∧ ∃ base bits, t.bases.val[word k]? = some base ∧
    t.words.val[word k]? = some bits ∧ offset k ∈ hot bits.bv ∧
    id.val = base.val + prior bits (offset k)

def Absent (t : Table) (k : Std.Usize) : Prop :=
  k.val = 0 ∨ ∀ bits, t.words.val[word k]? = some bits → offset k ∉ hot bits.bv

theorem set (bits : Std.U64) (k : Std.Usize) :
    bits &&& flag (offset k) ≠ 0#u64 ↔ offset k ∈ hot bits.bv := by
  rw [mem,and_iff_right (offset_lt k),← fires _ _ (offset_lt k)]
  exact not_congr (UScalar.eq_equiv_bv_eq _ _)

variable {t : Table} {k : Std.Usize} {id : Std.U32}

theorem found (hit : Present t k id) :
    global_of_known_key t.bases t.words k = ok id ∧
    lookup_key t.bases t.words k = ok (some id) := by
  obtain ⟨nz,base,bits,first,read,on,value⟩ := hit
  obtain ⟨w,pos,index⟩ := position k nz
  have valid : k ≠ 0#usize := by intro eq; subst k; exact Nat.lt_irrefl 0 nz
  have inside : word k < t.words.val.length := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨g,run,hg⟩ := ranked base bits (offset_lt k) (by rw [← value]; scalar_tac)
  have eq : g = id := UScalar.eq_of_val_eq (hg.trans value.symm)
  subst g
  simp [global_of_known_key,lookup_key,valid,pos,Nat.not_le.mpr inside,Slice.index_usize,index,first,read,lift,
    (set bits k).mpr on,run]

theorem missing (miss : Absent t k) : lookup_key t.bases t.words k = ok none := by
  by_cases zero : k = 0#usize
  · simp [lookup_key,zero]
  have nz : 0 < k.val := Nat.pos_of_ne_zero (fun eq => zero (UScalar.eq_of_val_eq eq))
  obtain ⟨w,pos,index⟩ := position k nz
  by_cases outside : w ≥ Slice.len t.words
  · have out : t.words.val.length ≤ w.val := by simpa using outside
    simp [lookup_key,zero,pos,out]
  have len : word k < t.words.val.length := by simpa [index] using outside
  have read := List.getElem?_eq_getElem len
  have off := (miss.resolve_left nz.ne') _ read
  have clear := not_ne_iff.mp (mt (set _ k).mp off)
  simp [lookup_key,zero,pos,Nat.not_le.mpr len,Slice.index_usize,index,read,lift,clear]

end LinkReference.Keys
