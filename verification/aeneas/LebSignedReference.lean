import LebSigned
import LebReference

/-! The signed LEB128 reader finds the numbers that the reference linkers read. Both readers do so also for numbers of 32 bits, if they
get no more than five bytes and the number fits. -/
open Aeneas Aeneas.Std Result
open CoreLink (getUnsigned getSigned Get)
namespace bald_binary_read
set_option linter.unusedSimpArgs false

private theorem ite_at {α : Type} {t : Prop} [Decidable t] (f g : Get α) (b : ByteArray) (p : Nat) :
    (if t then f else g : Get α) b p = if t then f b p else g b p := by
  split <;> rfl

private theorem dite_at {α : Type} {t : Prop} [Decidable t] (f : t → Get α) (g : ¬t → Get α) (b : ByteArray) (p : Nat) :
    (if h : t then f h else g h : Get α) b p = if h : t then f h b p else g h b p := by
  split <;> rfl

theorem getSigned_step (bits : Nat) (b : ByteArray) (p : Nat) :
    (getSigned bits b p).toOption =
      if h : p < b.size then
        let c := b[p].toNat
        if c < 128 then
          let n : Int := if c < 64 then c else c-128
          if -2^(bits-1) ≤ n ∧ n < 2^(bits-1) then some (n,p + 1) else none
        else if bits ≤ 7 then none
        else (getSigned (bits-7) b (p + 1)).toOption.map fun (v,q) => (((c-128 : Nat) : Int) + 128*v,q)
      else none := by
  rw [getSigned]
  simp only [Bind.bind,Get.byte]
  by_cases h : p < b.size
  · simp only [h,↓reduceDIte]
    refine (congrArg _ (ite_at _ _ _ _)).trans ?_
    by_cases small : b[p].toNat < 128
    · rw [ite_eq_left small,ite_eq_left small]
      by_cases fits : -2^(bits-1) ≤ (if b[p].toNat < 64 then (b[p].toNat : Int) else b[p].toNat-128) ∧
          (if b[p].toNat < 64 then (b[p].toNat : Int) else b[p].toNat-128) < 2^(bits-1)
      · rw [ite_eq_left fits]
        simp only [fits,and_self,decide_true,Get.check,ite_true]; rfl
      · rw [ite_eq_right fits]
        simp only [fits,decide_false,Get.check,Bool.false_eq_true,ite_false]; rfl
    · rw [ite_eq_right small,ite_eq_right small]
      refine (congrArg _ (dite_at _ _ _ _)).trans ?_
      by_cases few : bits ≤ 7
      · rw [dite_eq_left few,ite_eq_left few]; rfl
      · rw [dite_eq_right few,ite_eq_right few]
        cases getSigned (bits-7) b (p + 1) <;> rfl
  · simp only [h,↓reduceDIte]; rfl

/-- The signed number of at most `bits` bits at the start of `l`, and its length. -/
def leadingSigned (bits : Nat) : Bytes → Option (Int × Nat)
  | [] => none
  | b :: l =>
    if b.val < 128 then
      let n : Int := if b.val < 64 then b.val else b.val-128
      if -2^(bits-1) ≤ n ∧ n < 2^(bits-1) then some (n,1) else none
    else if bits ≤ 7 then none
    else (leadingSigned (bits - 7) l).map fun (v,n) => ((b.val % 128 : Nat) + 128 * v,n + 1)

theorem reference_leadingSigned (bits : Nat) (l : Bytes) (p : Nat) :
    (getSigned bits (LinkBytes.bytes l) p).toOption = (leadingSigned bits (l.drop p)).map fun (v,n) => (v,p + n) := by
  induction bits using Nat.strongRecOn generalizing p with
  | ind bits ih =>
    rw [getSigned_step]
    by_cases h : p < l.length
    · have h' : p < (LinkBytes.bytes l).size := by simpa using h
      have byte : ((LinkBytes.bytes l)[p]'h').toNat = l[p].val := by
        change ((LinkBytes.bytes l).data[p]).toNat = _
        simp [LinkBytes.bytes,LinkBytes.raw]
      rw [List.drop_eq_getElem_cons h]
      simp only [h',↓reduceDIte,byte,leadingSigned]
      have : l[p].val < 256 := l[p].hBounds
      by_cases small : l[p].val < 128
      · simp only [small,ite_true]
        split_ifs <;> rfl
      · simp only [small,ite_false]
        by_cases few : bits ≤ 7
        · simp [few]
        · simp only [few,ite_false,ih (bits - 7) (by omega) (p + 1)]
          cases leadingSigned (bits - 7) (l.drop (p + 1)) with
          | none => rfl
          | some s =>
            simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
            omega
    · have h' : ¬ p < (LinkBytes.bytes l).size := by simpa using h
      rw [List.drop_eq_nil_of_le (by omega),dite_eq_right h']
      rfl

theorem number_cons (b : Std.U8) (l : Bytes) (h : l ≠ []) : number true (b :: l) = (b.val % 128 : Nat) + 128 * number true l := by
  have last : (b :: l).getLast? = l.getLast? := by cases l with | nil => exact absurd rfl h | cons => rfl
  simp only [number,value,last,true_and,List.length_cons,Int.pow_succ]
  split_ifs <;> push_cast <;> ring

def fitsSigned (bits : Nat) (n : Int) : Prop := -2^(bits-1) ≤ n ∧ n < 2^(bits-1)
instance (bits : Nat) (n : Int) : Decidable (fitsSigned bits n) := by unfold fitsSigned; infer_instance

theorem leadingSigned_value (bits : Nat) (pos : 0 < bits) (l : Bytes) :
    let j := l.findIdx (fun b => b.val < 128)
    leadingSigned bits l = if j < l.length ∧ 7 * j < bits ∧ fitsSigned bits (number true (l.take (j + 1))) then
      some (number true (l.take (j + 1)),j + 1) else none := by
  induction l generalizing bits with
  | nil => simp [leadingSigned]
  | cons b l ih =>
    simp only [leadingSigned,List.findIdx_cons]
    by_cases small : b.val < 128
    · have mod : b.val % 128 = b.val := Nat.mod_eq_of_lt small
      have one : number true [b] = if b.val < 64 then (b.val : Int) else b.val-128 := by
        simp only [number,value,List.getLast?_singleton,Option.elim_some,mod,true_and,List.length_singleton]
        split_ifs <;> omega
      simp only [small,decide_true,ite_true,List.take_succ_cons,List.take_zero,one,fitsSigned,List.length_cons,Bool.cond_true]
      simp [pos]
    · by_cases few : bits ≤ 7
      · have : ¬ 7 * (l.findIdx (fun b => b.val < 128) + 1) < bits := by omega
        simp [small,few,this]
      · have next := ih (bits - 7) (by omega)
        simp only at next
        rw [next]
        generalize l.findIdx (fun b => b.val < 128) = j
        have power : (2 : Int) ^ (bits - 1) = 128 * 2 ^ (bits - 7 - 1) := by
          rw [show (128 : Int) = 2 ^ 7 from rfl,← Int.pow_add]; congr 1; omega
        simp only [small,few,decide_false,Bool.false_eq_true,ite_false,List.length_cons,Bool.cond_false]
        by_cases inside : j < l.length
        · have same : number true ((b :: l).take (j + 1 + 1)) = (b.val % 128 : Nat) + 128 * number true (l.take (j + 1)) := by
            rw [List.take_succ_cons]
            exact number_cons b _ (by intro e; have := congrArg List.length e; rw [List.length_take,List.length_nil] at this; omega)
          rw [same]
          have less := Nat.mod_lt b.val (show 0 < 128 by decide)
          have iff : fitsSigned bits ((b.val % 128 : Nat) + 128 * number true (l.take (j + 1))) ↔
              fitsSigned (bits - 7) (number true (l.take (j + 1))) := by
            unfold fitsSigned; rw [power]; omega
          by_cases c : 7 * j < bits - 7 ∧ fitsSigned (bits - 7) (number true (l.take (j + 1)))
          · rw [ite_eq_left ⟨inside,c⟩,ite_eq_left ⟨by omega,by omega,iff.mpr c.2⟩]; rfl
          · rw [ite_eq_right (fun h => c h.2),ite_eq_right (fun h => c ⟨by omega,iff.mp h.2.2⟩)]; rfl
        · rw [ite_eq_right (fun h => inside h.1),ite_eq_right (fun h => inside (by omega))]; rfl

/-- The number that was found and its length. -/
def Outcome.found (n : Nat) : Outcome → Option (Int × Nat)
  | .number v => some (v,n)
  | .failure _ => none

/-- What `decoded` finds in ten bytes is what the reference reads. -/
theorem decoded_signed (l : Bytes) (r : Outcome) (n : Nat) (right : decoded true l = (r,n)) :
    leadingSigned 64 l = r.found n := by
  rw [leadingSigned_value 64 (by decide)]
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
  have same (n : Int) : fits true n ↔ fitsSigned 64 n := by simp [fits,fitsSigned]
  split_ifs at right with short wide long
  · cases right
    rw [ite_eq_right (by omega)]; rfl
  · cases right
    refine ite_eq_right ?_
    rintro ⟨h,few,-⟩
    rw [show min 10 (j + 1) = j + 1 by omega,last j h] at long
    have := found h
    omega
  · have small : j < 10 := by
      by_contra big
      rw [show min 10 (j + 1) = 9 + 1 by omega,last 9 (by omega)] at long
      have := early 9 (by omega) (by omega)
      omega
    rw [show min 10 (j + 1) = j + 1 by omega] at wide right short
    cases right
    exact ite_eq_left ⟨by omega,by omega,(same _).mp wide⟩
  · cases right
    refine ite_eq_right ?_
    rintro ⟨_,few,small⟩
    rw [show min 10 (j + 1) = j + 1 by omega] at wide
    exact wide ((same _).mpr small)

/-- The same for unsigned numbers. -/
theorem decoded_unsigned (l : Bytes) (r : Outcome) (n : Nat) (right : decoded false l = (r,n)) :
    (leading 64 l).map (fun x => ((x.1 : Int),x.2)) = r.found n := by
  rw [leading_value 64 (by decide)]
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
  have same (l : Bytes) : fits false (number false l) ↔ value l < 2 ^ 64 := by simp [fits,number]
  split_ifs at right with short wide long
  · cases right
    rw [ite_eq_right (by omega)]; rfl
  · cases right
    rw [ite_eq_right ?_]; rfl
    rintro ⟨h,few,-⟩
    rw [show min 10 (j + 1) = j + 1 by omega,last j h] at long
    have := found h
    omega
  · have small : j < 10 := by
      by_contra big
      rw [show min 10 (j + 1) = 9 + 1 by omega,last 9 (by omega)] at long
      have := early 9 (by omega) (by omega)
      omega
    rw [show min 10 (j + 1) = j + 1 by omega] at wide right short
    cases right
    rw [ite_eq_left ⟨by omega,by omega,(same _).mp wide⟩]
    simp [Outcome.found,number]
  · cases right
    rw [ite_eq_right ?_]; rfl
    rintro ⟨_,few,small⟩
    rw [show min 10 (j + 1) = j + 1 by omega] at wide
    exact wide ((same _).mpr small)

/-- The signed reader and the reference find the same number and the same end, or both refuse. -/
theorem sleb_reference (bytes : Slice Std.U8) (p : Std.Usize) : ∃ r q, leb128.read_sleb128 bytes p = ok (r,q) ∧
    (getSigned 64 (LinkBytes.bytes bytes.val) p.val).toOption =
      match r with | .Ok v => some (v.val,q.val) | .Err _ => none := by
  obtain ⟨r,q,run,le,right⟩ := read_sleb128_decodes bytes p
  refine ⟨r,q,run,?_⟩
  rw [reference_leadingSigned,decoded_signed _ _ _ right]
  cases r with
  | Ok v =>
    simp only [signed,Outcome.found,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    omega
  | Err _ => rfl

/-! ## Numbers of 32 bits -/

private theorem prefix_index (l : Bytes) (k : Nat) :
    (l.take k).findIdx (fun b => b.val < 128) = min k (l.findIdx (fun b => b.val < 128)) := List.findIdx_take

private theorem prefix_take (l : Bytes) {j k : Nat} (h : j < k) : (l.take k).take (j + 1) = l.take (j + 1) := by
  rw [List.take_take,Nat.min_eq_left (by omega)]

theorem leading_narrow (l : Bytes) : leading 32 l = (leading 64 (l.take 5)).filter (·.1 < 2^32) := by
  rw [leading_value 32 (by decide),leading_value 64 (by decide),prefix_index,List.length_take]
  generalize l.findIdx (fun b => b.val < 128) = j
  by_cases c : j < l.length ∧ j < 5
  · rw [Nat.min_eq_right (by omega : j ≤ 5),prefix_take l c.2]
    by_cases f : value (l.take (j + 1)) < 2^32
    · have f' : value (l.take (j + 1)) < 4294967296 := f
      rw [ite_eq_left ⟨c.1,by omega,f⟩,ite_eq_left ⟨by omega,by omega,by omega⟩]; simp [Option.filter,f']
    · have f' : ¬ value (l.take (j + 1)) < 4294967296 := f
      rw [ite_eq_right (fun h => f h.2.2)]
      split_ifs <;> simp [Option.filter,f']
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; rfl

theorem leadingSigned_narrow (l : Bytes) : leadingSigned 32 l = (leadingSigned 64 (l.take 5)).filter (fun x => decide (fitsSigned 32 x.1)) := by
  rw [leadingSigned_value 32 (by decide),leadingSigned_value 64 (by decide),prefix_index,List.length_take]
  generalize l.findIdx (fun b => b.val < 128) = j
  by_cases c : j < l.length ∧ j < 5
  · rw [Nat.min_eq_right (by omega : j ≤ 5),prefix_take l c.2]
    by_cases f : fitsSigned 32 (number true (l.take (j + 1)))
    · have wide : fitsSigned 64 (number true (l.take (j + 1))) := by unfold fitsSigned at f ⊢; omega
      rw [ite_eq_left ⟨c.1,by omega,f⟩,ite_eq_left ⟨by omega,by omega,wide⟩]; simp [Option.filter,f]
    · rw [ite_eq_right (fun h => f h.2.2)]
      split_ifs <;> simp [Option.filter,f]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; rfl

#print axioms sleb_reference
end bald_binary_read
