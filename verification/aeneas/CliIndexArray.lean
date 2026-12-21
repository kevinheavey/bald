import CliIndexCheck

/-! Check the length as well as every row. Otherwise a truncated Rust
array might agree with only the beginning of the declared table. -/
open Aeneas Aeneas.Std CliTrie
namespace CliIndex

structure Checked (slot : Names) (count : Nat) (ns : Slice Node) : Prop where
  length : ns.val.length = count
  populated : ns.val ≠ []
  valid : Valid slot ns.val

theorem stored (slot : Names) (count : Nat) (n : Std.Usize) (raw : List Nat)
    (len : (raw.map decode).length = n.val) (size : n.val = count)
    (nonempty : 0 < count) (small : count < 65535)
    (ok : verify slot count 0 raw = true) :
    Checked slot count (Array.to_slice (Array.make n (raw.map decode) len)) := by
  have h : raw.length = count := by simpa using len.trans size
  have shape : (Array.to_slice (Array.make n (raw.map decode) len)).val = raw.map decode :=
    by simp [Array.to_slice]
  refine ⟨by rw [shape,List.length_map,h],?_,certified _ _ raw count shape h small ok⟩
  rw [shape]
  exact List.ne_nil_of_length_pos (by simpa [h] using nonempty)

/-- Check successive portions separately to bound the kernel's working set. -/
theorem portions (k : Nat) {slot : Names} {len pos : Nat} {raw : List Nat}
    (first : verify slot len pos (raw.take k) = true)
    (rest : verify slot len (pos + k) (raw.drop k) = true) :
    verify slot len pos raw = true := by
  induction k generalizing pos raw with
  | zero => simpa using rest
  | succ k ih =>
    cases raw with
    | nil => rfl
    | cons n ns =>
      simp only [List.take_succ_cons, verify, Bool.and_eq_true] at first
      simp only [List.drop_succ_cons] at rest
      rw [verify, first.1, Bool.true_and]
      apply ih first.2
      rwa [show pos + 1 + k = pos + (k+1) by omega]

end CliIndex
