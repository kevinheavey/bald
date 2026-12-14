import RelrScan
import RelrRustEncodeMir

/-!
Correspondence of rustc's extracted encoder with the mathematical codec.
All loop cuts carry actual indices. The simulation bounds the number of
back edges, including the last visit at EOF, and rules out index wrapping.
No input size or number of windows is fixed.
-/
namespace Relr.RustEncode
open Mir History

private abbrev limit := 2^64

theorem bitmap_exact (w : Nat) (hw : w = 4 ∨ w = 8) (c x m : Nat) :
    bitmap w c x m = match rotateMark w c x with
      | none => (false, m)
      | some bit => (true, m ||| bit) := by
  have count : ctz w = (if w = 4 then 2 else 3) := by rcases hw with rfl | rfl <;> decide
  have slots_eq : bound w = slots w := by rcases hw with rfl | rfl <;> decide
  simp only [bitmap, Mir.get, count, slots_eq, rotateMark]
  generalize (BitVec.rotateRight _ _).toNat = k
  by_cases hk : k < slots w
  · have lt : k < 64 := by rcases hw with rfl | rfl <;> simp [slots] at hk <;> omega
    have small : 2^k < 2^64 := Nat.pow_lt_pow_of_lt (by decide) lt
    rw [if_neg (Nat.not_le.mpr hk), if_pos hk, Nat.mod_eq_of_lt lt,
      Nat.one_shiftLeft, Nat.mod_eq_of_lt small]
  · rw [if_pos (Nat.le_of_not_lt hk), if_neg hk]

private theorem marked {w c x bit : Nat} (hw : w = 4 ∨ w = 8)
    (h : rotateMark w c x = some bit) (m : Nat) (hm : m < 2^63) :
    m ||| bit < 2^63 ∧ m ||| bit ≠ 0 := by
  unfold rotateMark at h
  dsimp only at h
  generalize (BitVec.rotateRight _ _).toNat = k at h
  split at h
  · rename_i ok
    have cap : slots w ≤ 63 := by rcases hw with rfl | rfl <;> decide
    have lt := Nat.lt_of_lt_of_le ok cap
    cases h
    refine ⟨Nat.or_lt_two_pow hm (Nat.pow_lt_pow_of_lt (by decide) lt), ?_⟩
    intro eq
    have := congrArg (fun n : Nat => n.testBit k) eq
    simp only [Nat.testBit_or, Nat.testBit_two_pow] at this
    simp at this
  · contradiction

theorem insert_exact (w : Nat) (hw : w = 4 ∨ w = 8) (c x m i : Nat) (hi : i+1 < limit) :
    Mir.insert w c x m i = match rotateMark w c x with
      | none => (false, m, i)
      | some bit => (true, m ||| bit, i+1) := by
  unfold Mir.insert
  rw [bitmap_exact w hw]
  cases rotateMark w c x <;> simp [Nat.mod_eq_of_lt hi]

theorem flush_exact (w : Nat) (hw : w = 4 ∨ w = 8) (c m : Nat) (hm : m < 2^63) :
    flush w c m = if m = 0 then (none, (c,m))
      else (some (2*m+1), ((c + slots w * w) % limit, 0)) := by
  have slots_eq : bound w = slots w := by rcases hw with rfl | rfl <;> decide
  have value : word m = 2*m+1 := by
    change (m <<< 1) % 2^64 ||| 1 = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (show 2^1*m < 2^64 by omega)]
    exact (Nat.mul_add_lt_is_or (i := 1) (by decide) m).symm
  by_cases zero : m = 0 <;>
    simp [flush, pending, zero, fresh, advance, value, slots_eq, Nat.add_mod_mod, limit]

private theorem here {xs ys : List Nat} {i x : Nat} (h : xs.drop i = x :: ys) :
    Mir.read xs i = some x ∧ xs.drop (i+1) = ys ∧ i < xs.length := by
  have size := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at size
  refine ⟨?_, ?_, by omega⟩
  · simp [Mir.read, addresses, ← List.head?_drop, h]
  · rw [Nat.add_comm, ← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]

private theorem end_read {xs : List Nat} {i : Nat} (h : xs.drop i = []) :
    Mir.read xs i = none := by simp [Mir.read, addresses, ← List.head?_drop, h]

theorem skip_exact (xs : List Nat) (len : xs.length < limit) (x fuel i : Nat)
    (enough : (xs.drop i).length < fuel) :
    ∃ j, skipLoop xs x fuel i = some j ∧ xs.drop j = skip x (xs.drop i) ∧ i ≤ j := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [skipLoop, dupStep]
    cases h : xs.drop i with
    | nil => exact ⟨i, by simp [end_read h, duplicate], by rw [h, skip], Nat.le_refl _⟩
    | cons y ys =>
      obtain ⟨r, d, lt⟩ := here h
      have hi : i+1 < limit := by omega
      rw [r]
      by_cases same : x = y
      · rw [h] at enough
        obtain ⟨j, ok, drop, le⟩ := ih (i+1) (by rw [d]; simp at enough; omega)
        refine ⟨j, ?_, ?_, by omega⟩
        · simpa [same, duplicate, Mir.get, increment, Nat.mod_eq_of_lt hi] using ok
        · rw [skip, if_pos same, ← d, ← drop]
      · exact ⟨i, by simp [duplicate, Mir.get, Ne.symm same], by rw [skip, if_neg same, h], Nat.le_refl _⟩

/-- Both exits at the first site and both exits at its partner are
observable. A failed attempt leaves the index at the offending site. -/
theorem paired (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat) (len : xs.length < limit)
    (c fuel m i : Nat) (enough : (xs.drop i).length < fuel) (small : m < 2^63) :
    ∃ n j, fillLoop w xs c fuel m i = some (n, j) ∧
      pairScan (rotateMark w c) m (xs.drop i) = (n, xs.drop j) ∧
      n < 2^63 ∧ i ≤ j ∧ (n = 0 → m = 0 ∧ j = i) ∧ (j = i → n = m) := by
  induction fuel generalizing m i with
  | zero => omega
  | succ fuel ih =>
    rw [fillLoop, pair]
    cases h : xs.drop i with
    | nil =>
      refine ⟨m,i, by simp [end_read h], ?_, small, by omega, by omega, by omega⟩
      rw [h, pairScan]
    | cons x rest =>
      obtain ⟨r, d, lt⟩ := here h
      simp only [r, insert_exact w hw c x m i (by omega)]
      cases fst : rotateMark w c x with
      | none =>
        refine ⟨m,i, by simp, ?_, small, by omega, by omega, by omega⟩
        cases rest <;> simp [pairScan, fst, h]
      | some a =>
        obtain ⟨ma, nz⟩ := marked hw fst m small
        cases rest with
        | nil =>
          refine ⟨m ||| a, i+1, by simp [end_read d], ?_, ma, by omega, by omega, by omega⟩
          simp [pairScan, fst, d]
        | cons y ys =>
          obtain ⟨r', d', lt'⟩ := here d
          simp only [if_true, r', insert_exact w hw c y (m ||| a) (i+1) (by omega)]
          cases snd : rotateMark w c y with
          | none =>
            refine ⟨m ||| a, i+1, by simp, ?_, ma, by omega, by omega, by omega⟩
            simp [pairScan, fst, snd, d]
          | some b =>
            obtain ⟨mb, nz'⟩ := marked hw snd _ ma
            rw [h] at enough
            have k : (xs.drop (i+1+1)).length < fuel := by
              rw [d']
              simp at enough
              omega
            obtain ⟨n, j, ok, model, cap, le, nonzero, _⟩ := ih _ _ k mb
            refine ⟨n,j, by simpa using ok, ?_, cap, by omega, by omega, by omega⟩
            rw [d'] at model
            simp only [pairScan, fst, snd]
            exact model

private theorem outer_step (w : Nat) (xs : List Nat) (len : xs.length < limit)
    (i x : Nat) (ys acc : List Nat) (h : xs.drop i = x :: ys) (even : x % 2 = 0) :
    ∃ j, outer w xs i acc = some (.emit j ((x+w) % limit, 0) (x :: acc)) ∧
      xs.drop j = skip x ys ∧ i < j := by
  obtain ⟨r, d, lt⟩ := here h
  obtain ⟨j, ok, drop, le⟩ := skip_exact xs len x (xs.length + 1) (i+1)
    (by rw [List.length_drop]; omega)
  refine ⟨j, ?_, by rw [drop, d], by omega⟩
  simp only [Mir.read, addresses] at r
  have hi : i+1 < limit := by omega
  simp [outer, takeLiteral, size, addresses, Nat.not_le.mpr lt, literal, Mir.index, lt, r,
    Mir.even, Nat.and_one_is_mod, even, assertValue, afterLiteral, Nat.mod_eq_of_lt hi, ok, fresh,
    advance, Nat.add_mod_mod, Mir.get, limit]

private theorem outer_eof (w : Nat) (xs : List Nat) (i : Nat) (acc : List Nat)
    (h : xs.drop i = []) : outer w xs i acc = some (.done acc.reverse) := by
  simp [outer, takeLiteral, size, addresses, List.drop_eq_nil_iff_le.mp h]

private theorem inner_eof (w : Nat) (xs : List Nat) (c i : Nat) (acc : List Nat)
    (h : xs.drop i = []) : inner w xs c 0 i acc = some (.done acc.reverse) := by
  simp [inner, fill, fillLoop, pair, end_read h, flush, pending, outer_eof w xs i acc h]

private theorem inner_step (w : Nat) (hw : w = 4 ∨ w = 8)
    (xs : List Nat) (len : xs.length < limit) (c i : Nat) (acc : List Nat) :
    let r := pairScan (rotateMark w c) 0 (xs.drop i)
    if r.1 = 0 then inner w xs c 0 i acc = outer w xs i acc
    else ∃ j, inner w xs c 0 i acc =
      some (.emit j ((c + slots w * w) % limit, 0) ((2*r.1+1) :: acc)) ∧
      xs.drop j = r.2 ∧ i < j := by
  obtain ⟨n,j,ok,model,cap,le,nz,stay⟩ := paired w hw xs len c (xs.length+1) 0 i
    (by simp; omega) (by decide)
  rw [model]
  dsimp only
  by_cases zero : n = 0
  · have same := (nz zero).2
    simp [inner, fill, ok, flush, pending, zero, same]
  · rw [if_neg zero]
    exact ⟨j, by simp [inner, fill, ok, flush_exact w hw c n cap, zero], rfl, by omega⟩

/-- At every output boundary the two loops agree on the entire remaining
stream, including a possible pending cursor. No sortedness is needed yet. -/
theorem simulate (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat) (len : xs.length < limit)
    (even : ∀ x ∈ xs, x % 2 = 0) (fuel i : Nat) (cur : Option Nat) (acc : List Nat)
    (enough : (xs.drop i).length ≤ fuel) :
    execute w xs (fuel+1) (cur.map fun c => (c, 0)) i acc =
      some (scanPack w (· % limit) (rotateMark w) fuel cur (xs.drop i) acc) := by
  induction fuel generalizing i cur acc with
  | zero =>
    have h := List.eq_nil_of_length_eq_zero (show (xs.drop i).length = 0 by omega)
    cases cur <;> simp [execute, outer_eof w xs i acc h, inner_eof w xs _ i acc h, scanPack]
  | succ fuel ih =>
    rw [execute.eq_def]
    cases h : xs.drop i with
    | nil =>
      cases cur <;> simp [outer_eof w xs i acc h, inner_eof w xs _ i acc h, scanPack]
    | cons x ys =>
      have ex := even x (List.mem_of_mem_drop (n := i) (by rw [h]; simp))
      have hi : i < xs.length := (here h).2.2
      have next (j : Nat) (hj : i < j) : (xs.drop j).length ≤ fuel := by
        simp only [List.length_drop] at enough ⊢
        omega
      obtain ⟨j, out, ds, prog⟩ := outer_step w xs len i x ys acc h ex
      have lit := ih j (some ((x+w) % limit)) (x::acc) (next j prog)
      rw [ds] at lit
      cases cur with
      | none =>
        simpa only [scanPack, Option.map_none, Option.map, out] using lit
      | some c =>
        have innerRule := inner_step w hw xs len c i acc
        rw [h] at innerRule
        dsimp only at innerRule
        split at innerRule
        · rename_i zero
          simpa only [scanPack, Option.map, innerRule, out, if_pos zero] using lit
        · rename_i nz
          obtain ⟨k, step, rest, p⟩ := innerRule
          have stepIH := ih k (some ((c + slots w * w) % limit))
            ((2 * (pairScan (rotateMark w c) 0 (x :: ys)).1 + 1) :: acc) (next k p)
          rw [rest] at stepIH
          simpa only [scanPack, Option.map, step, if_neg nz] using stepIH

theorem run_exact (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hlen : xs.length < 2 ^ 64) (hx : ∀ x ∈ xs, x % 2 = 0) :
    Mir.run w xs = some (machineEncode w xs) :=
  simulate w hw xs hlen hx xs.length 0 none [] (Nat.le_refl _)

/-- The extracted MIR starting at encode_words takes the sorted slice.
Sorting itself is a separate premise. Duplicates need not be removed. -/
theorem correct (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hs : xs.Pairwise (· ≤ ·)) (hlen : xs.length < 2 ^ 64)
    (hx : ∀ x ∈ xs, x % 2 = 0 ∧ x < 2 ^ 64) :
    Mir.run w xs = some (Relr.encode w (canonical xs)) := by
  rw [run_exact w hw xs hlen (fun x h => (hx x h).1),
    machineEncode_eq w hw xs hs (fun x h => (hx x h).2)]

private def EvenSites (xs : List Nat) : Prop := ∀ x ∈ xs, x % 2 = 0

private theorem evenCons (x : Nat) (xs : List Nat) :
    EvenSites (x :: xs) ↔ x % 2 = 0 ∧ EvenSites xs := by
  simp only [EvenSites, List.forall_mem_cons]

private theorem evenSkip {x : Nat} (hx : x % 2 = 0) (xs : List Nat)
    (ok : EvenSites (skip x xs)) : EvenSites xs := by
  induction xs with
  | nil => exact ok
  | cons y ys ih =>
    rw [skip] at ok
    split at ok
    · rename_i eq
      exact (evenCons _ _).mpr ⟨eq ▸ hx, ih ok⟩
    · exact ok

private theorem evenMark (w : Nat) (hw : w = 4 ∨ w = 8) (c x b : Nat)
    (hc : c % 2 = 0) (hx : x < limit) (ok : rotateMark w c x = some b) :
    x % 2 = 0 := by
  unfold rotateMark at ok
  dsimp only at ok
  rw [rotateIndex_eq w hw c x hx] at ok
  split at ok
  · rename_i accepted
    change (x + 2^64 - c % 2^64) % 2^64 / w + (x + 2^64 - c % 2^64) % 2^64 % w * (2^64 / w) < slots w at accepted
    rcases hw with rfl | rfl <;> simp [slots] at accepted <;> omega
  · contradiction

/-- The parity check lives only on literals. Show separately that
a bitmap cannot absorb the first offending site, even after wrap. -/
private theorem evenPair (w : Nat) (hw : w = 4 ∨ w = 8) (c m : Nat) (xs : List Nat)
    (hc : c % 2 = 0) (hx : ∀ x ∈ xs, x < limit)
    (ok : EvenSites (pairScan (rotateMark w c) m xs).2) :
    EvenSites xs := by
  match xs with
  | [] => exact ok
  | [x] =>
    rw [pairScan] at ok
    cases a : rotateMark w c x with
    | none => simpa [a] using ok
    | some b =>
      exact (evenCons _ _).mpr ⟨evenMark w hw c x b hc (hx x (by simp)) a, by simp [EvenSites]⟩
  | x :: y :: ys =>
    rw [pairScan] at ok
    cases a : rotateMark w c x with
    | none => simpa [a] using ok
    | some b =>
      refine (evenCons _ _).mpr ⟨evenMark w hw c x b hc (hx x (by simp)) a, ?_⟩
      cases d : rotateMark w c y with
      | none => simpa [a, d] using ok
      | some e =>
        refine (evenCons _ _).mpr ⟨evenMark w hw c y e hc (hx y (by simp)) d, ?_⟩
        exact evenPair w hw c (m ||| b ||| e) ys hc
          (fun z h => hx z (by simp [h])) (by simpa [a, d] using ok)

private theorem accepts_even (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (len : xs.length < limit) (fits : ∀ x ∈ xs, x < limit)
    (fuel i : Nat) (cur : Option Nat) (acc result : List Nat)
    (hc : cur.getD 0 % 2 = 0)
    (ok : execute w xs fuel (cur.map fun c => (c, 0)) i acc = some result) :
    EvenSites (xs.drop i) := by
  induction fuel generalizing i cur acc with
  | zero => simp [execute] at ok
  | succ fuel ih =>
    rw [execute.eq_def] at ok
    cases h : xs.drop i with
    | nil => simp [EvenSites]
    | cons x ys =>
      have fromOuter (success :
          (match outer w xs i acc with
          | none => none
          | some (.done out) => some out
          | some (.emit j win out) => execute w xs fuel (some win) j out) = some result) :
          EvenSites (x :: ys) := by
        by_cases even : x % 2 = 0
        · obtain ⟨j, step, rest, _⟩ := outer_step w xs len i x ys acc h even
          rw [step] at success
          have parity : (some ((x+w) % limit)).getD 0 % 2 = 0 := by
            rcases hw with rfl | rfl <;> simp [limit] <;> omega
          have tail := ih j _ _ parity success
          rw [rest] at tail
          exact (evenCons _ _).mpr ⟨even, evenSkip even ys tail⟩
        · obtain ⟨r, _, lt⟩ := here h
          simp only [Mir.read, addresses] at r
          simp [outer, takeLiteral, size, addresses, Nat.not_le.mpr lt, literal, Mir.index,
            lt, r, Mir.even, Nat.and_one_is_mod, even, assertValue] at success
      cases cur with
      | none => exact fromOuter ok
      | some c =>
        simp only [Option.map] at ok
        have rule := inner_step w hw xs len c i acc
        dsimp only at rule
        split at rule
        · rw [rule] at ok
          exact fromOuter ok
        · obtain ⟨j, step, rest, _⟩ := rule
          rw [step] at ok
          have parity : (some ((c+slots w*w) % limit)).getD 0 % 2 = 0 := by
            rcases hw with rfl | rfl <;> simp [limit, slots] at * <;> omega
          have tail := ih j _ _ parity ok
          rw [rest] at tail
          rw [← h]
          exact evenPair w hw c 0 _ hc (fun z hz => fits z (List.mem_of_mem_drop hz)) tail

/-- Contract of slice::sort_unstable on unsigned addresses. No constraints
on which occurrence of an equal key is retained or observed first. -/
def Sorts (sort : List Nat → List Nat) :=
  ∀ xs, (sort xs).Perm xs ∧ (sort xs).Pairwise (· ≤ ·)

/-- The public match, in-place sort and encode_words call. For any Rust
input the mutated slice and word stream are determined independently
of the sorting implementation. Odd input fails the literal assertion.
ELF32 representability is a separate obligation at serialization. -/
theorem public (w : Nat) (hw : w = 4 ∨ w = 8) (sort : List Nat → List Nat)
    (hs : Sorts sort) (xs : List Nat) (len : xs.length < 2^64) (fits : ∀ x ∈ xs, x < 2^64) :
    Mir.encode sort w xs =
      (sort xs, if xs.all (fun x => x % 2 == 0) then some (Relr.encode w (canonical xs)) else none) := by
  obtain ⟨perm, ordered⟩ := hs xs
  have hlen : (sort xs).length < limit := by rw [perm.length_eq]; exact len
  have range : ∀ x ∈ sort xs, x < limit := fun x h => fits x (perm.mem_iff.mp h)
  have dispatch : Mir.encode sort w xs = (sort xs, Mir.run w (sort xs)) := by
    rcases hw with rfl | rfl <;> rfl
  rw [dispatch]
  split
  · rename_i even
    have evenAll : EvenSites xs := by simpa [EvenSites, List.all_eq_true] using even
    rw [correct w hw _ ordered hlen (fun x h => ⟨evenAll x (perm.mem_iff.mp h), range x h⟩),
        canonical_ext (xs := sort xs) (ys := xs) (fun _ => perm.mem_iff)]
  · rename_i bad
    cases h : Mir.run w (sort xs) with
    | none => rfl
    | some result =>
      have e := accepts_even w hw (sort xs) hlen range ((sort xs).length+1) 0 none [] result rfl h
      have all : EvenSites xs := fun x hx => e x (by simpa using perm.mem_iff.mpr hx)
      exact (bad (by simpa [EvenSites, List.all_eq_true] using all)).elim

end Relr.RustEncode
