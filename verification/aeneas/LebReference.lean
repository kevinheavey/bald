import LebUnsigned
import LinkBytes

/-! The unsigned LEB128 reader finds the numbers that the reference linkers read. -/
open Aeneas Aeneas.Std Result
open CoreLink (getUnsigned)
namespace bald_binary_read
set_option linter.unusedSimpArgs false

/-- The number of at most `bits` bits at the start of `l`, and its length. -/
def leading (bits : Nat) : Bytes → Option (Nat × Nat)
  | [] => none
  | b :: l =>
    if b.val < 128 then if b.val < 2 ^ bits then some (b.val,1) else none
    else if bits ≤ 7 then none
    else (leading (bits - 7) l).map fun (v,n) => (b.val % 128 + 128 * v,n + 1)

theorem reference_leading (bits : Nat) (l : Bytes) (p : Nat) :
    (getUnsigned bits (LinkBytes.bytes l) p).toOption = (leading bits (l.drop p)).map fun (v,n) => (v,p + n) := by
  induction bits using Nat.strongRecOn generalizing p with
  | ind bits ih =>
    rw [CoreLink.getUnsigned_step]
    by_cases h : p < l.length
    · have h' : p < (LinkBytes.bytes l).size := by simpa using h
      have byte : ((LinkBytes.bytes l)[p]'h').toNat = l[p].val := by
        change ((LinkBytes.bytes l).data[p]).toNat = _
        simp [LinkBytes.bytes,LinkBytes.raw]
      rw [List.drop_eq_getElem_cons h]
      simp only [h',↓reduceDIte,byte,leading]
      split_ifs with small fits few
      · simp [Except.toOption]
      · simp [Except.toOption]
      · simp [Except.toOption]
      · have next := ih (bits - 7) (by omega) (p + 1)
        cases e : getUnsigned (bits - 7) (LinkBytes.bytes l) (p + 1) with
        | error _ =>
          rw [e] at next
          cases f : leading (bits - 7) (l.drop (p + 1)) with
          | none => simp [Except.toOption]
          | some _ => rw [f] at next; simp [Except.toOption] at next
        | ok r =>
          rw [e] at next
          cases f : leading (bits - 7) (l.drop (p + 1)) with
          | none => rw [f] at next; simp [Except.toOption] at next
          | some s =>
            rw [f] at next
            simp only [Except.toOption,Option.map_some,Option.some.injEq] at next ⊢
            subst next
            have : l[p].val < 256 := l[p].hBounds
            simp only [Prod.mk.injEq]
            omega
    · have h' : ¬ p < (LinkBytes.bytes l).size := by simpa using h
      rw [List.drop_eq_nil_of_le (by omega)]
      rw [dite_eq_right h']
      simp [leading,Except.toOption]

theorem leading_value (bits : Nat) (pos : 0 < bits) (l : Bytes) :
    let j := l.findIdx (fun b => b.val < 128)
    leading bits l = if j < l.length ∧ 7 * j < bits ∧ value (l.take (j + 1)) < 2 ^ bits then some (value (l.take (j + 1)),j + 1) else none := by
  induction l generalizing bits with
  | nil => simp [leading]
  | cons b l ih =>
    simp only [leading,List.findIdx_cons]
    by_cases small : b.val < 128
    · have : b.val % 128 = b.val := Nat.mod_eq_of_lt small
      by_cases fits : b.val < 2 ^ bits <;> simp [small,fits,value,this,pos]
    · by_cases few : bits ≤ 7
      · have : ¬ 7 * (l.findIdx (fun b => b.val < 128) + 1) < bits := by omega
        simp [small,few,this]
      · have next := ih (bits - 7) (by omega)
        simp only at next
        rw [next]
        generalize l.findIdx (fun b => b.val < 128) = j
        have power : 2 ^ bits = 128 * 2 ^ (bits - 7) := by
          rw [show (128 : Nat) = 2 ^ 7 from rfl,← Nat.pow_add]; congr 1; omega
        have less := Nat.mod_lt b.val (show 0 < 128 by decide)
        have same : value ((b :: l).take (j + 1 + 1)) = b.val % 128 + 128 * value (l.take (j + 1)) := by simp [value]
        simp only [small,few,decide_false,Bool.false_eq_true,ite_false,List.length_cons,same,power]
        by_cases c : j < l.length ∧ 7 * j < bits - 7 ∧ value (l.take (j + 1)) < 2 ^ (bits - 7)
        · rw [ite_eq_left c,ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right c,ite_eq_right (by omega)]; rfl

/-- The reader and the reference find the same number and the same end, or both refuse. -/
theorem uleb_reference (bytes : Slice Std.U8) (p : Std.Usize) : ∃ r q, leb128.read_uleb128 bytes p = ok (r,q) ∧
    (getUnsigned 64 (LinkBytes.bytes bytes.val) p.val).toOption =
      match r with | .Ok v => some (v.val,q.val) | .Err _ => none := by
  obtain ⟨r,q,run,le,right⟩ := read_uleb128_decodes bytes p
  refine ⟨r,q,run,?_⟩
  rw [reference_leading,leading_value 64 (by decide)]
  generalize bytes.val.drop p.val = l at right ⊢
  simp only [decoded] at right
  generalize j_ : l.findIdx (fun b => decide (b.val < 128)) = j at right ⊢
  have within : j ≤ l.length := j_ ▸ List.findIdx_le_length
  have last (k : Nat) (h : k < l.length) : (l.take (k + 1)).getLast?.elim 0 (·.val) = l[k].val := by
    rw [List.getLast?_take]
    simp [h]
  have early (k : Nat) (h : k < l.length) (lt : k < j) : 128 ≤ l[k].val := by
    have := List.not_of_lt_findIdx (j_.symm ▸ lt)
    simpa using this
  have found (h : j < l.length) : l[j].val < 128 := by
    subst j_
    simpa using List.findIdx_getElem (w := h)
  split_ifs at right with short wide long
  · have : ¬ j < l.length := by omega
    rw [ite_eq_right (by omega)]
    cases r with
    | Ok _ => simp [unsigned] at right
    | Err _ => rfl
  · have : ¬ (j < l.length ∧ 7 * j < 64 ∧ value (l.take (j + 1)) < 2 ^ 64) := by
      rintro ⟨h,few,-⟩
      rw [show min 10 (j + 1) = j + 1 by omega,last j h] at long
      have := found h
      omega
    rw [ite_eq_right this]
    cases r with
    | Ok _ => simp [unsigned] at right
    | Err _ => rfl
  · have small : j < 10 := by
      by_contra big
      rw [show min 10 (j + 1) = 9 + 1 by omega,last 9 (by omega)] at long
      have := early 9 (by omega) (by omega)
      omega
    rw [show min 10 (j + 1) = j + 1 by omega] at wide right short
    simp only [fits,number,Bool.false_eq_true,false_and,ite_false] at wide right
    rw [ite_eq_left ⟨by omega,by omega,by omega⟩]
    cases r with
    | Err _ => simp [unsigned] at right
    | Ok v =>
      simp only [unsigned,Prod.mk.injEq,Outcome.number.injEq] at right
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
      omega
  · have : ¬ (j < l.length ∧ 7 * j < 64 ∧ value (l.take (j + 1)) < 2 ^ 64) := by
      rintro ⟨_,few,small⟩
      rw [show min 10 (j + 1) = j + 1 by omega] at wide
      exact wide (by simp only [fits,number,Bool.false_eq_true,false_and,ite_false]; omega)
    rw [ite_eq_right this]
    cases r with
    | Ok _ => simp [unsigned] at right
    | Err _ => rfl

#print axioms uleb_reference
end bald_binary_read
