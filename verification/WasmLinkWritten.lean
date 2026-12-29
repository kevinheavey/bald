import WasmLinkMeaningModule

/-! Reading back the code of functions that a linker writes: `ops?` gives the instructions whose bytes were written. -/
namespace WasmLink.Meaning
open CoreLink

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  have loop : ∀ n i (r : List UInt8), b.size-i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n with
    | zero =>
      intro i r h
      unfold ByteArray.toList.loop
      rw [ite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    | succ n ih =>
      intro i r h
      have hi : i < b.data.toList.length := by simp; omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left (by omega), ih _ _ (by omega), List.drop_eq_getElem_cons hi, List.reverse_cons, List.append_assoc]
      congr 2
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      change b.data[i]! = _
      exact getElem!_pos ..
  exact (loop _ 0 [] rfl).trans (by simp)

/-- An unsigned number in as few bytes as possible. -/
def numberBytes (n : Nat) : Bytes := (putUnsigned n).data.toList

theorem numberBytes_eq (n : Nat) : numberBytes n = if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n%128+128)::numberBytes (n/128) := by
  unfold numberBytes
  rw [putUnsigned]
  split <;> simp [single]

theorem uleb_number : ∀ {k n : Nat} {rest : Bytes}, n < 128^(k+1) → uleb (k+1) (numberBytes n++rest) = some (n, rest)
  | k, n, rest, h => by
    rw [numberBytes_eq]
    split
    · rename_i small
      have : (UInt8.ofNat n).toNat = n := by simp; omega
      simp only [List.cons_append, List.nil_append, uleb, this, small, ite_true]
    · rename_i large
      have byte : (UInt8.ofNat (n%128+128)).toNat = n%128+128 := by simp; omega
      cases k with
      | zero => simp at h; omega
      | succ k =>
        have := uleb_number (k := k) (n := n/128) (rest := rest) (by rw [Nat.pow_succ] at h; omega)
        rw [List.cons_append, uleb, byte, ite_eq_right (by omega), this]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

/-- The bytes of a call to function `n` that drops `results` results. -/
def callBytes (n results : Nat) : Bytes := 0x10::(numberBytes n++List.replicate results 0x1a)

def callOps (n results : Nat) : List Op := .call n::List.replicate results .drop

/-- An instruction that is neither the end nor padding is read by `op?`. -/
theorem go_step {n : Nat} {x : UInt8} {b : Bytes} {done : List Op} (last : x ≠ 0x0b) (nop : x ≠ 0x01) (padding : x ≠ 0x41) :
    instructions?.go (n+1) (x::b) done = (op? (x::b)).bind fun (op, rest) => instructions?.go n rest (op::done) := by
  rw [instructions?.go.eq_def]
  split <;> simp_all

theorem go_drops : ∀ {results fuel rest done}, rest ≠ [] → 
    instructions?.go (results+fuel) (List.replicate results 0x1a++rest) done = instructions?.go fuel rest (List.replicate results .drop++done)
  | 0, fuel, rest, done, _ => by simp
  | results+1, fuel, rest, done, h => by
    rw [show results+1+fuel = results+fuel+1 by omega, List.replicate_succ, List.cons_append]
    rw [go_step (by simp) (by simp) (by simp)]
    simp only [op?, Option.bind_some]
    rw [go_drops h]
    congr 1
    rw [List.replicate_succ', List.append_assoc]
    rfl

theorem go_call {n results fuel rest done} (small : n < 2^32) (h : rest ≠ []) :
    instructions?.go (1+results+fuel) (callBytes n results++rest) done = instructions?.go fuel rest ((callOps n results).reverse++done) := by
  rw [show 1+results+fuel = results+fuel+1 by omega, callBytes, List.cons_append]
  rw [go_step (by simp) (by simp) (by simp)]
  simp only [op?, List.append_assoc]
  rw [uleb_number (by omega)]
  simp only [Option.map_some, Option.bind_some]
  rw [go_drops h]
  congr 1
  simp [callOps]

theorem go_calls : ∀ {calls : List (Nat × Nat)} {fuel done}, (∀ c ∈ calls, c.1 < 2^32) →
    (calls.flatMap fun c => callBytes c.1 c.2).length ≤ fuel →
    instructions?.go fuel ((calls.flatMap fun c => callBytes c.1 c.2)++[0x0b]) done = some (done.reverse++calls.flatMap fun c => callOps c.1 c.2)
  | [], fuel, done, _, _ => by cases fuel <;> simp [instructions?.go]
  | c::calls, fuel, done, small, room => by
    simp only [List.flatMap_cons, List.length_append] at room ⊢
    have size : 1+c.2 ≤ (callBytes c.1 c.2).length := by simp [callBytes]; omega
    obtain ⟨more, rfl⟩ : ∃ m, fuel = 1+c.2+m := ⟨fuel-(1+c.2), by omega⟩
    rw [List.append_assoc, go_call (small c List.mem_cons_self) (by simp),
      go_calls (fun d m => small d (List.mem_cons_of_mem _ m)) (by omega)]
    simp

/-- A function that makes some calls, dropping their results, is read as just that. -/
theorem ops_calls {calls : List (Nat × Nat)} (small : ∀ c ∈ calls, c.1 < 2^32) :
    ops? (0::((calls.flatMap fun c => callBytes c.1 c.2)++[0x0b])) = some (calls.flatMap fun c => callOps c.1 c.2) := by
  simp only [ops?, instructions?]
  rw [go_calls small (by simp)]
  simp

end WasmLink.Meaning
