import RelrHistory

/-!
The Rust encoder visits sorted sites and absorbs duplicates during the
scan. The codec specification visits slots after deduplication. We prove
exact word equality for both a mathematical scan and an executable model
with paired attempts, a wrapping cursor and 64-bit subtraction and rotation.
-/
namespace Relr
open History

private theorem strict_ext {xs ys : List Nat} (hxs : xs.Pairwise (· < ·))
    (hys : ys.Pairwise (· < ·)) (h : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simpa using (h y).mpr (by simp)
  | cons x xs ih =>
    cases ys with
    | nil => simpa using (h x).mp (by simp)
    | cons y ys =>
      obtain ⟨hx, hxs'⟩ := List.pairwise_cons.mp hxs
      obtain ⟨hy, hys'⟩ := List.pairwise_cons.mp hys
      have e : x = y := by
        rcases List.mem_cons.mp ((h x).mp (by simp)) with e | a
        · exact e
        rcases List.mem_cons.mp ((h y).mpr (by simp)) with e | b
        · exact e.symm
        exact False.elim (Nat.lt_asymm (hy _ a) (hx _ b))
      subst y
      congr 1
      apply ih hxs' hys'
      intro z
      by_cases e : z = x
      · subst z
        exact iff_of_false (fun ha => Nat.lt_irrefl x (hx _ ha))
          (fun hb => Nat.lt_irrefl x (hy _ hb))
      simpa [e] using h z

theorem canonical_ext {xs ys : List Nat} (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    canonical xs = canonical ys :=
  strict_ext (canonical_sorted _) (canonical_sorted _) (by simpa only [canonical_mem])

def skip (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then skip x ys else y :: ys

private theorem skip_spec (x : Nat) (xs : List Nat) (hs : (x :: xs).Pairwise (· ≤ ·)) :
    (skip x xs).Pairwise (· ≤ ·) ∧ (skip x xs).length ≤ xs.length ∧
    (∀ y ∈ skip x xs, x < y) ∧ (∀ y, y ∈ x :: skip x xs ↔ y ∈ x :: xs) := by
  induction xs with
  | nil => simp [skip]
  | cons y ys ih =>
    obtain ⟨hx, hys⟩ := List.pairwise_cons.mp hs
    by_cases e : x = y
    · subst y
      obtain ⟨a,b,c,d⟩ := ih hys
      rw [skip, ite_eq_left rfl]
      exact ⟨a, Nat.le_succ_of_le b, c, fun z => by rw [d]; simp⟩
    rw [skip, ite_eq_right e]
    have xy : x < y := Nat.lt_of_le_of_ne (hx y List.mem_cons_self) e
    refine ⟨hys, Nat.le_refl _, ?_, fun _ => Iff.rfl⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact xy
    · exact Nat.lt_of_lt_of_le xy (List.rel_of_pairwise_cons hys h)

private theorem canonical_head (x : Nat) (xs : List Nat) (hs : (x :: xs).Pairwise (· ≤ ·)) :
    canonical (x :: xs) = x :: canonical (skip x xs) := by
  obtain ⟨_,_,a,b⟩ := skip_spec x xs hs
  apply strict_ext (canonical_sorted _)
  · exact List.pairwise_cons.mpr ⟨fun y hy => a y ((canonical_mem _ _).mp hy), canonical_sorted _⟩
  · intro y
    rw [canonical_mem, ← b, List.mem_cons, List.mem_cons, canonical_mem]

def mark (w n c x : Nat) : Option Nat :=
  if c ≤ x ∧ (x - c) % w = 0 ∧ (x - c) / w < n
  then some (2 ^ ((x - c) / w)) else none

/-- Visit one site per step, setting its bit with an idempotent OR. Both
a changed residue and a gap return the entire unconsumed suffix. -/
def scanWindow (w n c : Nat) : List Nat → Nat × List Nat
  | [] => (0, [])
  | x :: xs =>
    match mark w n c x with
    | none => (0, x :: xs)
    | some bit =>
      let r := scanWindow w n c xs
      (bit ||| r.1, r.2)

private theorem mark_next (w : Nat) (hw : w = 4 ∨ w = 8) (n c x : Nat) (hx : x ≠ c) :
    mark w (n+1) c x = (mark w n (c+w) x).map (2 * ·) := by
  unfold mark
  have pos : 0 < w := by rcases hw with rfl | rfl <;> decide
  rcases Classical.em (c + w ≤ x) with h | h
  · have le := Nat.le_trans (Nat.le_add_right c w) h
    have d : x - c = x - (c + w) + w := by
      rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.add_comm c w ▸ h))]
    simp only [le, h, true_and, d, Nat.add_mod_right, Nat.add_div_right _ pos,
      Nat.succ_lt_succ_iff]
    split <;> simp [Nat.pow_succ, Nat.mul_comm]
  · have miss : ¬ (c ≤ x ∧ (x - c) % w = 0 ∧ (x - c) / w < n + 1) := by
      rintro ⟨le, aligned, _⟩
      have small := Nat.sub_lt_left_of_lt_add le (Nat.lt_of_not_ge h)
      rw [Nat.mod_eq_of_lt small] at aligned
      exact hx (Nat.le_antisymm (Nat.le_of_sub_eq_zero aligned) le)
    rw [ite_eq_right miss, ite_eq_right (fun ok => h ok.1)]
    rfl

private theorem or_shift (a b : Nat) : 2 * (a ||| b) = (2 * a ||| 2 * b) := by
  simpa only [Nat.shiftLeft_eq, Nat.mul_comm _ (2 ^ 1)] using
    (Nat.shiftLeft_or_distrib (a := a) (b := b) (i := 1))

private theorem empty_window (w n c : Nat) : window w n c [] = (0, []) := by
  cases n <;> rfl

private theorem advance (w n c : Nat) (xs : List Nat) (h : ∀ x ∈ xs, c < x) :
    window w (n+1) c xs = (2 * (window w n (c+w) xs).1, (window w n (c+w) xs).2) := by
  cases xs with
  | nil => simp [empty_window]
  | cons y ys =>
    have ne : y ≠ c := by have := h y (by simp); omega
    simp [window, ne]

-- One site-oriented step of the slot-oriented specification. Once
-- the first site has been placed, later sites cannot change its slot.
private theorem window_step (w : Nat) (hw : w = 4 ∨ w = 8) (n c x : Nat)
    (xs : List Nat) (h : ∀ y ∈ xs, x < y) :
    window w n c (x :: xs) =
      match mark w n c x with
      | none => (0, x :: xs)
      | some bit => (bit ||| (window w n c xs).1, (window w n c xs).2) := by
  induction n generalizing c with
  | zero => simp [window, mark]
  | succ n ih =>
    by_cases e : x = c
    · subst x
      rw [advance w n c xs h]
      have lo : ∀ a : Nat, 2 * a + 1 = (1 ||| 2 * a) := by
        intro a
        rw [Nat.or_comm]
        exact Nat.two_pow_add_eq_or_of_lt (i := 1) (b := 1) (by decide) a
      simp [window, mark, lo]
    rw [mark_next w hw n c x e, window, ite_eq_right (by simp [e]), ih]
    cases hm : mark w n (c+w) x with
    | none => simp [e]
    | some bit =>
      have lb : c + w ≤ x := by
        unfold mark at hm
        split at hm
        · rename_i hm'
          exact hm'.1
        · contradiction
      have hc : ∀ y ∈ xs, c < y :=
        fun y hy => Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right c w) lb) (h y hy)
      rw [advance w n c xs hc]
      simp [or_shift, e]

private theorem mark_twice (a b : Nat) : (a ||| (a ||| b)) = (a ||| b) := by
  rw [← Nat.or_assoc, Nat.or_self]

/-- Equality includes the first refused address and the entire canonical
remainder. Repeated sites within the accepted prefix set the same bit. -/
theorem scanWindow_eq (w : Nat) (hw : w = 4 ∨ w = 8) (n c : Nat) (xs : List Nat)
    (hs : xs.Pairwise (· ≤ ·)) :
    ((scanWindow w n c xs).1, canonical (scanWindow w n c xs).2) =
      window w n c (canonical xs) := by
  induction xs with
  | nil => simp [canonical, scanWindow, empty_window]
  | cons x xs ih =>
    have step := ih hs.of_cons
    have hsk := skip_spec x xs hs
    have strict : ∀ y ∈ canonical (skip x xs), x < y :=
      fun y hy => hsk.2.2.1 y ((canonical_mem _ _).mp hy)
    have hc := canonical_head x xs hs
    have spec := window_step w hw n c x _ strict
    rw [hc, spec, scanWindow]
    cases m : mark w n c x with
    | none => simp [hc]
    | some bit =>
      by_cases d : x ∈ xs
      · have dup : canonical xs = canonical (x :: xs) := by
          apply canonical_ext
          intro y
          rw [List.mem_cons]
          constructor
          · exact Or.inr
          · rintro (rfl | a)
            · exact d
            · exact a
        rw [dup, hc, spec] at step
        simp [m] at step
        simp [step.1, step.2, mark_twice]
      · have distinct : canonical xs = canonical (skip x xs) := by
          apply canonical_ext
          intro y
          by_cases ey : y = x
          · subst y
            exact iff_of_false d (fun hy => Nat.lt_irrefl x (hsk.2.2.1 x hy))
          simpa [ey] using (hsk.2.2.2 y).symm
        rw [distinct] at step
        have first := congrArg Prod.fst step
        have rest := congrArg Prod.snd step
        simp only at first rest
        simp [first, rest]

private theorem scan_progress (w n c : Nat) (xs : List Nat) :
    let r := scanWindow w n c xs
    List.Sublist r.2 xs ∧ (r.1 ≠ 0 → r.2.length < xs.length) := by
  induction xs with
  | nil => simp [scanWindow]
  | cons x xs ih =>
    rw [scanWindow]
    cases mark w n c x with
    | none => simp
    | some bit =>
      exact ⟨List.Sublist.cons _ ih.1, fun _ => Nat.lt_succ_of_le ih.1.length_le⟩

private theorem window_progress (w n c : Nat) (xs : List Nat) :
    let r := window w n c xs
    r.2.length ≤ xs.length ∧ (r.1 ≠ 0 → r.2.length < xs.length) := by
  induction n generalizing c xs with
  | zero => simp [window]
  | succ n ih =>
    cases xs with
    | nil => simp [empty_window]
    | cons x xs =>
      rcases Classical.em (x = c) with e | e
      · have a := (ih (c+w) xs).1
        simp only [window, e, beq_self_eq_true, ite_true, List.length_cons]
        exact ⟨Nat.le_succ_of_le a, fun _ => Nat.lt_succ_of_le a⟩
      · obtain ⟨a,b⟩ := ih (c+w) (x :: xs)
        simp only [window, beq_eq_false_iff_ne.mpr e, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact ⟨a, fun nz => b (fun h => nz (by rw [h, Nat.mul_zero]))⟩

/-- The two attempts share a pending mask. A refusal returns the first
unconsumed address even when the first attempt succeeded. -/
def pairScan (pick : Nat → Option Nat) : Nat → List Nat → Nat × List Nat
  | mask, [] => (mask, [])
  | mask, [x] =>
    match pick x with
    | none => (mask, [x])
    | some a => (mask ||| a, [])
  | mask, x :: y :: xs =>
    match pick x with
    | none => (mask, x :: y :: xs)
    | some a =>
      match pick y with
      | none => (mask ||| a, y :: xs)
      | some b => pairScan pick (mask ||| a ||| b) xs

private theorem or_assoc (a b c : Nat) : (a ||| b ||| c) = (a ||| (b ||| c)) := by
  exact Nat.or_assoc a b c

/-- The paired accumulator and single-site specification agree even in
a partially filled window and at a final unpaired site. -/
theorem pairScan_eq (w n c : Nat) (pick : Nat → Option Nat) (mask : Nat) (xs : List Nat)
    (hp : ∀ x ∈ xs, pick x = mark w n c x) :
    pairScan pick mask xs = (mask ||| (scanWindow w n c xs).1, (scanWindow w n c xs).2) := by
  match xs with
  | [] => simp [pairScan, scanWindow]
  | [x] =>
    rw [pairScan, hp x (by simp), scanWindow]
    cases mark w n c x <;> simp [scanWindow]
  | x :: y :: xs =>
    rw [pairScan, hp x (by simp), scanWindow]
    cases mark w n c x with
    | none => simp
    | some a =>
      simp only [hp y (by simp), scanWindow]
      cases mark w n c y with
      | none => simp
      | some b =>
        have rest := pairScan_eq w n c pick (mask ||| a ||| b) xs (fun z h => hp z (by simp [h]))
        simp only [rest]
        simp [or_assoc]

private abbrev modulus64 : Nat := 2 ^ 64

private theorem or_split (k lo hi : Nat) (small : lo < 2 ^ k) :
    (lo ||| (hi * 2^k)) = lo + hi * 2^k := by
  rw [Nat.mul_comm hi, Nat.add_comm lo]
  rw [Nat.two_pow_add_eq_or_of_lt small, Nat.or_comm]

private theorem rotateRight_index (d : BitVec 64) (n : Nat) (hn : n < 64) :
    (d.rotateRight n).toNat = d.toNat / (2^n) + d.toNat % (2^n) * 2^(64-n) := by
  have split : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hn)]
  rw [BitVec.rotateRight_eq_rotateRightAux_of_lt hn, BitVec.rotateRightAux,
    BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow, split, Nat.mul_mod_mul_right]
  apply or_split
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← split]
  exact d.isLt

/-- Expand the 64-bit rotation into the quotient and the low residue
moved to the highest bits. The cursor can already exceed 2^64. -/
theorem rotateIndex_eq (w : Nat) (hw : w = 4 ∨ w = 8) (c x : Nat) (hx : x < modulus64) :
    let d := (x + modulus64 - c % modulus64) % modulus64
    ((BitVec.ofNat 64 x - BitVec.ofNat 64 c).rotateRight (if w = 4 then 2 else 3)).toNat =
      d / w + d % w * (modulus64 / w) := by
  let k := if w = 4 then 2 else 3
  have hk : k < 64 := by dsimp only [k]; split <;> decide
  have width : 2^k = w := by rcases hw with rfl | rfl <;> rfl
  have rest : 2^(64-k) = modulus64 / w := by rcases hw with rfl | rfl <;> rfl
  rw [rotateRight_index _ k hk, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hx, width, rest]
  rw [Nat.add_comm _ x, ← Nat.add_sub_assoc (Nat.le_of_lt (Nat.mod_lt c (Nat.two_pow_pos 64)))]

-- A nonzero residue alone puts the rotated index beyond the last slot.
private theorem rotated_lt (w : Nat) (hw : w = 4 ∨ w = 8) (d : Nat) :
    d / w + d % w * (modulus64 / w) < slots w ↔ d % w = 0 ∧ d / w < slots w := by
  by_cases h : d % w = 0
  · simp [h]
  · have bound : slots w ≤ modulus64 / w := by rcases hw with rfl | rfl <;> decide
    have large := Nat.le_trans bound (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))
    exact iff_of_false (Nat.not_lt.mpr (Nat.le_add_left_of_le large)) (fun a => h a.1)

/-- Rust subtracts in 64 bits and rotates by two or three positions.
A wrong residue moves to the top and fails the slot comparison. -/
def rotateMark (w c x : Nat) : Option Nat :=
  let distance := BitVec.ofNat 64 x - BitVec.ofNat 64 c
  let index := (distance.rotateRight (if w = 4 then 2 else 3)).toNat
  if index < slots w then some (2 ^ index) else none

/-- The next sorted input cannot trail the mathematical cursor by
more than one window. In particular an overflow after the last site
cannot make a wrapped low slot look like another valid high address. -/
theorem rotateMark_eq (w : Nat) (hw : w = 4 ∨ w = 8) (c x : Nat)
    (hf : x < modulus64) (hc : c ≤ x + slots w * w) :
    rotateMark w (c % modulus64) x = mark w (slots w) c x := by
  unfold rotateMark mark
  dsimp only
  rw [rotateIndex_eq w hw _ x hf, Nat.mod_mod]
  simp only [rotated_lt w hw]
  rcases Classical.em (c ≤ x) with le | le
  · have small := Nat.lt_of_le_of_lt le hf
    rw [Nat.mod_eq_of_lt small, Nat.add_comm x, Nat.add_sub_assoc le,
      Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le x c) hf)]
    simp only [le, true_and]
    split
    · rename_i ok
      rw [ok.1, Nat.zero_mul, Nat.add_zero]
    · rfl
  · -- A backwards distance wraps to at least a full window.
    have span : slots w * w ≤ 504 := by rcases hw with rfl | rfl <;> decide
    have pos : 0 < w := by rcases hw with rfl | rfl <;> decide
    have far : ¬ (x + modulus64 - c % modulus64) % modulus64 / w < slots w := by
      rw [Nat.div_lt_iff_lt_mul pos]
      unfold modulus64 at *
      omega
    simp [far, le]

/-- Carry the mask between attempts, the cursor between words and the
reversed output prefix between encoder steps. The two implementations
below differ only in cursor arithmetic and single-site classification. -/
def scanPack (w : Nat) (wrap : Nat → Nat) (pick : Nat → Nat → Option Nat) :
    Nat → Option Nat → List Nat → List Nat → List Nat
  | 0, _, _, acc => acc.reverse
  | _ + 1, _, [], acc => acc.reverse
  | k + 1, none, x :: xs, acc =>
    scanPack w wrap pick k (some (wrap (x+w))) (skip x xs) (x :: acc)
  | k + 1, some c, x :: xs, acc =>
    let r := pairScan (pick c) 0 (x :: xs)
    if r.1 = 0 then scanPack w wrap pick k (some (wrap (x+w))) (skip x xs) (x :: acc)
    else scanPack w wrap pick k (some (wrap (c + slots w * w))) r.2 ((2*r.1 + 1) :: acc)

def scanEncode (w : Nat) (xs : List Nat) :=
  scanPack w id (mark w (slots w)) xs.length none xs []

def machineEncode (w : Nat) (xs : List Nat) :=
  scanPack w (· % modulus64) (rotateMark w) xs.length none xs []

private theorem head_reached (w n c x : Nat) (xs : List Nat)
    (h : (scanWindow w n c (x :: xs)).1 ≠ 0) : c ≤ x := by
  rw [scanWindow] at h
  cases m : mark w n c x with
  | none => simp [m] at h
  | some bit =>
    unfold mark at m
    split at m
    · rename_i a
      exact a.1
    · contradiction

-- Each side has its own recursion budget. Removing duplicates changes
-- the input length without changing any word or output position.
theorem scanPack_eq (w : Nat) (hw : w = 4 ∨ w = 8) (wrap : Nat → Nat)
    (pick : Nat → Nat → Option Nat)
    (step : ∀ c d, wrap (wrap c + d) = wrap (c+d))
    (k j : Nat) (cur : Option Nat) (xs acc : List Nat) (hs : xs.Pairwise (· ≤ ·))
    (hk : xs.length ≤ k) (hj : (canonical xs).length ≤ j)
    (hc : ∀ x ∈ xs, cur.getD 0 ≤ x + slots w * w)
    (hp : ∀ x ∈ xs, ∀ c, c ≤ x + slots w * w → pick (wrap c) x = mark w (slots w) c x) :
    scanPack w wrap pick k (cur.map wrap) xs acc =
      acc.reverse ++ pack w j cur (canonical xs) := by
  induction k generalizing j cur xs acc with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk)
    subst xs
    cases j <;> simp [canonical, scanPack, pack]
  | succ k ih =>
    cases xs with
    | nil => cases j <;> simp [canonical, scanPack, pack]
    | cons x xs =>
      have head := canonical_head x xs hs
      rw [head, List.length_cons] at hj
      cases j with
      | zero => exact False.elim (Nat.not_succ_le_zero _ hj)
      | succ j =>
        obtain ⟨sorted, len, gt, mem⟩ := skip_spec x xs hs
        have direct := ih j (some (x+w)) _ (x :: acc) sorted
          (Nat.le_trans len (Nat.le_of_succ_le_succ hk)) (Nat.le_of_succ_le_succ hj) (by
            intro y hy
            have span : w ≤ slots w * w := by rcases hw with rfl | rfl <;> decide
            exact Nat.add_le_add (Nat.le_of_lt (gt y hy)) span)
          (fun y hy => hp y ((mem y).mp (by simp [hy])))
        simp only [Option.map_some, List.reverse_cons, List.append_assoc, List.singleton_append] at direct
        rw [head]
        cases cur with
        | none => exact direct
        | some c =>
          let r := scanWindow w (slots w) c (x :: xs)
          have paired := pairScan_eq w (slots w) c (pick (wrap c)) 0 (x :: xs)
            (fun y hy => hp y hy c (hc y hy))
          rw [Nat.zero_or] at paired
          have eq := scanWindow_eq w hw (slots w) c (x :: xs) hs
          rw [head] at eq
          obtain ⟨sub, less⟩ := scan_progress w (slots w) c (x :: xs)
          have rest := (window_progress w (slots w) c (x :: canonical (skip x xs))).2
          rw [← eq] at rest
          simp only [Option.map_some, scanPack, pack, paired, ← eq, direct, step]
          split
          · first | rfl | exact direct
          · rename_i nz
            have raw := Nat.lt_of_lt_of_le (less nz) hk
            have norm := rest nz
            simp only [List.length_cons] at norm
            have reached := head_reached w (slots w) c x xs nz
            have moved := ih j (some (c + slots w * w)) r.2 ((2*r.1 + 1) :: acc)
              (hs.sublist sub) (Nat.le_of_lt_succ raw)
              (Nat.le_trans (Nat.le_of_lt_succ norm) (Nat.le_of_succ_le_succ hj)) (by
                intro y hy
                have xy : x ≤ y := by
                  rcases List.mem_cons.mp (sub.subset hy) with e | tail
                  · exact Nat.le_of_eq e.symm
                  · exact List.rel_of_pairwise_cons hs tail
                exact Nat.add_le_add_right (Nat.le_trans reached xy) _)
              (fun y hy => hp y (sub.subset hy))
            simpa only [r, Option.map_some, List.reverse_cons, List.append_assoc,
              List.singleton_append] using moved

/-- Scanning a sorted input containing duplicates yields the exact
words for its strictly ordered support. -/
theorem scanEncode_eq (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hs : xs.Pairwise (· ≤ ·)) : scanEncode w xs = encode w (canonical xs) :=
  scanPack_eq w hw id (mark w (slots w)) (by intros; rfl) _ _ none xs [] hs
    (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => Nat.zero_le _) (by intros; rfl)

/-- The 64-bit cursor and rotation preserve the complete word stream,
including when the loader's mathematical cursor crosses 2^64. -/
theorem machineEncode_eq (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hs : xs.Pairwise (· ≤ ·)) (hf : ∀ x ∈ xs, x < 2 ^ 64) :
    machineEncode w xs = encode w (canonical xs) :=
  scanPack_eq w hw (· % modulus64) (rotateMark w) (fun _ _ => Nat.mod_add_mod _ _ _)
    _ _ none xs [] hs (Nat.le_refl _) (Nat.le_refl _) (fun _ _ => Nat.zero_le _)
    (fun x hx c => rotateMark_eq w hw c x (hf x hx))

def EvenSites (xs : List Nat) : Prop := ∀ x ∈ xs, x % 2 = 0

theorem evenCons (x : Nat) (xs : List Nat) :
    EvenSites (x :: xs) ↔ x % 2 = 0 ∧ EvenSites xs := by
  simp only [EvenSites, List.forall_mem_cons]

theorem evenSkip {x : Nat} (hx : x % 2 = 0) (xs : List Nat)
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
    (hc : c % 2 = 0) (hx : x < 2^64) (ok : rotateMark w c x = some b) :
    x % 2 = 0 := by
  unfold rotateMark at ok
  dsimp only at ok
  rw [rotateIndex_eq w hw c x hx] at ok
  split at ok
  · rename_i accepted
    have aligned := ((rotated_lt w hw _).mp accepted).1
    have even : 2 ∣ w := by rcases hw with rfl | rfl <;> decide
    have parity := congrArg (· % 2) aligned
    rw [Nat.mod_mod_of_dvd _ even, Nat.mod_mod_of_dvd _ (show 2 ∣ modulus64 by decide)] at parity
    unfold modulus64 at parity
    omega
  · contradiction

/-- The parity check lives only on literals. Show separately that
a bitmap cannot absorb the first offending site, even after wrap. -/
theorem evenPair (w : Nat) (hw : w = 4 ∨ w = 8) (c m : Nat) (xs : List Nat)
    (hc : c % 2 = 0) (hx : ∀ x ∈ xs, x < 2^64)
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

end Relr
