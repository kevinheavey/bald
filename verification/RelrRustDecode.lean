import RelrRustDecodeMir

/-!
Correctness of the generated decoder. In particular, no fuel bound on
the number of entries is needed. For each entry the inner loop executes
exactly one push per set bit and also performs its final empty test.
-/
namespace Relr.RustDecode

private theorem clear_low (x : Nat) (pos : 0 < x) :
    (x &&& (x - 1)) % 2 ≠ 1 := by
  rw [Ne, Nat.and_mod_two_eq_one]
  omega

private theorem first_set (n base x width : Nat) (room : n ≤ width)
    (pos : 0 < x) (fit : x < 2^n) :
    ctz width x < n ∧
    expand 8 n base x =
      (base + 8 * ctz width x) :: expand 8 n base (x &&& (x - 1)) := by
  induction n generalizing base x width with
  | zero => simp at fit; omega
  | succ n ih =>
    cases width with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ] at fit
      rw [ctz, expand, expand,
          if_neg (clear_low x pos), Nat.and_div_two]
      by_cases odd : x % 2 = 1
      · have div : (x-1)/2 = x/2 := by omega
        simp [odd, div]
        have idem : x / 2 &&& x / 2 = x / 2 := by
          apply Nat.eq_of_testBit_eq
          intro i
          simp
        rw [idem]
      · have div : (x-1)/2 = x/2 - 1 := by omega
        obtain ⟨lt, eq⟩ := ih (base+8) (x/2) k (by omega) (by omega) (by omega)
        rw [if_neg odd, if_neg odd, div, eq]
        exact ⟨by omega, by congr 1; omega⟩

private theorem expanded_length (n base bits : Nat) :
    (expand 8 n base bits).length ≤ n := by
  induction n generalizing base bits with
  | zero => simp [expand]
  | succ n ih =>
    have h := ih (base+8) (bits/2)
    rw [expand]
    split
    · rw [List.length_cons]; omega
    · omega

/-- From a successful literal or bitmap read, all pushes fit and the
actual trailing-zero iterator yields the independent bit-at-a-time list. -/
theorem push_exact (n base bits : Nat) (acc : List Nat) (width : n ≤ 63)
    (room : base + 8*n < 2^64) (fit : bits < 2^n) :
    pushLoop 64 (base, bits) acc = some (acc ++ expand 8 n base bits) := by
  suffices general : ∀ fuel x (ys : List Nat), x < 2^n → (expand 8 n base x).length < fuel →
      pushLoop fuel (base, x) ys = some (ys ++ expand 8 n base x) by
    exact general 64 bits acc fit (by have := expanded_length n base bits; omega)
  intro fuel
  induction fuel with
  | zero => intros; omega
  | succ fuel ih =>
    intro x ys fits enough
    rw [pushLoop]
    by_cases empty : x = 0
    · simp [nextMir, empty]
    obtain ⟨lt, head⟩ := first_set n base x 64 (by omega) (by omega) fits
    have safe : nextMir base x = some (some (base + 8 * ctz 64 x, base, x &&& (x - 1))) := by
      rw [nextMir, if_neg empty, if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    rw [head] at enough
    rw [head, safe]
    have smaller : x &&& (x - 1) < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left fits
    simpa using ih (x &&& (x - 1)) (ys ++ [base + 8 * ctz 64 x]) smaller
      (Nat.lt_of_succ_lt_succ enough)

private theorem direct (cursor : Option Nat) (x : Nat) (literal : x % 2 = 0) :
    readMir cursor x =
      if x + 8 < 2^64 then some (some (x+8, x, 1)) else some none := by
  simp [readMir, literal]

private theorem tagged (c x : Nat) (tag : x % 2 ≠ 0) :
    readMir (some c) x =
      if c + 504 < 2^64 then some (some (c+504, c, x/2)) else some none := by
  simp [readMir, tag, takeMir, Nat.shiftRight_eq_div_pow]

/-- No bound on the number of words, no sorting assumption and no
assumption of table validity. A late error discards the entire vector. -/
theorem words_exact (ws : List Nat) (cursor : Option Nat) (acc : List Nat)
    (valid : ∀ x ∈ ws, x < 2^64) :
    wordsLoop ws cursor acc = some ((checked cursor ws).map (acc ++ ·)) := by
  induction ws generalizing cursor acc with
  | nil => simp [wordsLoop, checked]
  | cons x ws ih =>
    rw [List.forall_mem_cons] at valid
    simp only [wordsLoop, checked]
    by_cases lit : x % 2 = 0
    · rw [direct cursor x lit, if_pos lit]
      by_cases yes : x + 8 < 2^64
      · have pushes := push_exact 1 x 1 acc (by decide) yes (by decide)
        simp only [if_pos yes, pushes, ih _ _ valid.2]
        simp [expand, List.append_assoc, Function.comp_def]
      · simp [yes]
    · rw [if_neg lit]
      cases cursor with
      | none => simp [readMir, lit]
      | some c =>
        rw [tagged c x lit]
        by_cases yes : c + 504 < 2^64
        · have pushes := push_exact 63 c (x / 2) acc (by decide) yes
            (by have := valid.1; omega)
          simp only [if_pos yes, pushes, ih _ _ valid.2]
          simp [List.append_assoc, Function.comp_def]
        · simp [yes]

private theorem word_fit (bs : List Nat) (n : Nat)
    (length : bs.length ≤ n) (valid : ∀ b ∈ bs, b < 256) :
    value bs < 256^n := by
  induction n generalizing bs with
  | zero => simp at length; simp [length, value]
  | succ n ih =>
    rw [Nat.pow_succ]
    cases bs with
    | nil => simp [value, Nat.pow_pos]
    | cons b bs =>
      rw [List.length_cons] at length
      rw [List.forall_mem_cons] at valid
      have := ih bs (by omega) valid.2
      rw [value]
      omega

private theorem words_fit (bs : List Nat) (n : Nat) (valid : ∀ b ∈ bs, b < 256) :
    ∀ x ∈ readWords 8 false n bs, x < 2^64 := by
  induction n generalizing bs with
  | zero => simp [readWords]
  | succ n ih =>
    rw [readWords, List.forall_mem_cons]
    exact ⟨word_fit (bs.take 8) 8 (by simp; omega) (fun b h => valid b (List.mem_of_mem_take h)),
      ih _ (fun b h => valid b (List.mem_of_mem_drop h))⟩

/-- Any byte slice on a 64-bit host. Even a rejected table never reaches
an arithmetic panic. Allocation and the library contracts are assumed. -/
theorem decode_exact (bs : List Nat) (valid : ∀ b ∈ bs, b < 256) (size : bs.length < 2^64) :
    decodeMir bs = some (readIncremental bs) := by
  simp only [decodeMir, readIncremental]
  by_cases aligned : bs.length % 8 = 0
  · rw [if_pos aligned, if_pos aligned]
    have fit := words_fit bs (bs.length / 8) valid
    cases h : readWords 8 false (bs.length / 8) bs with
    | nil => rfl
    | cons x xs =>
      rw [h, List.forall_mem_cons] at fit
      by_cases lit : x % 2 = 0
      · simp only [direct none x lit]
        by_cases ok : x + 8 < 2^64
        · have cap : bs.length / 8 * 8 < 2^64 := by omega
          simp [checked, ok, cap, lit, words_exact _ _ _ fit.2]
        · simp [ok, checked, lit]
      · simp [checked, readMir, lit]
  · simp [aligned]

theorem decode_spec (bs : List Nat) (valid : ∀ b ∈ bs, b < 256) (size : bs.length < 2^64) :
    decodeMir bs = some
      (if bs.length % 8 = 0 ∧ readable none (readWords 8 false (bs.length / 8) bs)
       then some (readWire 8 false bs) else none) := by
  rw [decode_exact bs valid size, incrementalSpec]


/-- At most one push from the first word. All later words can produce
63 pushes each. This bound also applies at intermediate word boundaries. -/
def peak (n : Nat) := if n = 0 then 0 else 1 + 63 * (n - 1)

private theorem load_bound (cur : Nat) (ws : List Nat) :
    (load 8 cur ws).length ≤ 63 * ws.length := by
  induction ws generalizing cur with
  | nil => simp [load]
  | cons w ws ih =>
    rw [load]
    split
    · have := ih (w + 8)
      simp only [List.length_cons]
      omega
    · have len := expanded_length (slots 8) cur (w/2)
      change _ ≤ 63 at len
      have := ih (cur + slots 8 * 8)
      rw [List.length_append, List.length_cons]
      omega

theorem peak_bound (ws : List Nat) (out : List Nat)
    (valid : ∀ x ∈ ws, x < 2^64) (ok : wordsLoop ws none [] = some (some out)) :
    out.length ≤ peak ws.length := by
  rw [words_exact _ _ _ valid, checkedSpec] at ok
  split at ok
  · rename_i good
    have eq : out = load 8 0 ws := by simpa using (Option.some.inj ok).symm
    rw [eq]
    cases ws with
    | nil => simp [load, peak]
    | cons w ws =>
      have lit : w % 2 = 0 := by
        by_cases h : w % 2 = 0
        · exact h
        simp [readable, h] at good
      simp only [load, if_pos lit, List.length_cons]
      have := load_bound (w+8) ws
      simp [peak]
      omega
  · simp at ok

/-- This maximum can actually be reached. Every remaining bitmap has
all payload bits set. The guard ensures the final exclusive end fits. -/
private theorem dense (n cur : Nat) (fit : cur + n * 504 < 2^64) :
    let ws := List.replicate n (2^64 - 1)
    readable (some cur) ws ∧ (load 8 cur ws).length = n * 63 := by
  induction n generalizing cur with
  | zero => simp [readable, load]
  | succ n ih =>
    obtain ⟨ok, len⟩ := ih (cur+504) (by omega)
    have full : ∀ (k x : Nat), (expand 8 k x (2^k - 1)).length = k := by
      intro k
      induction k with
      | zero => simp [expand]
      | succ k ih =>
        intro x
        have positive := Nat.two_pow_pos k
        rw [Nat.pow_succ, expand, if_pos (by omega), List.length_cons,
            show (2^k*2 - 1)/2 = 2^k-1 by omega, ih]
    have cardinal := full 63 cur
    change (expand 8 (slots 8) cur ((2^64-1)/2)).length = 63 at cardinal
    have next : cur + 504 < 2^64 := by omega
    refine ⟨?_, ?_⟩
    · simp [readable, List.replicate_succ, next, ok]
    · rw [List.replicate_succ, load, if_neg (by decide), List.length_append, cardinal]
      change 63 + (load 8 (cur+504) _).length = _
      rw [len]
      omega

theorem peak_attained (n : Nat) (room : 8 + n * 504 < 2^64) :
    let ws := 0 :: List.replicate n (2^64 - 1)
    ∃ out, wordsLoop ws none [] = some (some out) ∧ out.length = peak (n+1) := by
  have fit : ∀ x ∈ 0 :: List.replicate n (2^64 - 1), x < 2^64 := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; decide
    · rw [(List.mem_replicate.mp h).2]; decide
  obtain ⟨ok, len⟩ := dense n 8 room
  refine ⟨0 :: load 8 8 (List.replicate n (2^64 - 1)), ?_, ?_⟩
  · rw [words_exact _ _ _ fit, checkedSpec]
    simp [readable, ok, load]
  · simp [peak, len, Nat.mul_comm, Nat.add_comm]

/-- A sufficient capacity envelope for an allocator which starts at
8 words per input word and doubles at each full-buffer push. Even the
last growth request is below isize::MAX bytes on a 64-bit host.
This cannot guarantee that the operating system has that much memory. -/
theorem vector_budget (n : Nat) (budget : n * 512 < 2^63) :
    8*n*8 < 2^63 ∧ peak n * 8 < 2^63 ∧
    ∀ k, let cap := 8*n * 2^k
      cap < peak n → 2*cap*8 < 2^63 := by
  have limit : peak n ≤ 63*n := by unfold peak; split <;> omega
  refine ⟨by omega, by omega, ?_⟩
  intro k
  by_cases small : k < 3
  · have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases h with rfl | rfl | rfl <;> dsimp <;> omega
  · have pow : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ k)
    have bound := Nat.mul_le_mul_left (8*n) pow
    dsimp
    omega


/-- Transfer the bound to the complete generated program, including its
special treatment of the first word. -/
theorem decoder_peak (bs out : List Nat) (valid : ∀ b ∈ bs, b < 256) (size : bs.length < 2^64)
    (ok : decodeMir bs = some (some out)) : out.length ≤ peak (bs.length / 8) := by
  rw [decode_exact _ valid size, readIncremental] at ok
  split at ok
  · have len (n : Nat) (xs : List Nat) : (readWords 8 false n xs).length = n := by
      induction n generalizing xs with
      | zero => rfl
      | succ n ih => simp [readWords, ih]
    have fit := words_fit bs (bs.length / 8) valid
    have accepted : checked none (readWords 8 false (bs.length / 8) bs) = some out :=
      Option.some.inj ok
    have bound := peak_bound _ out fit (by rw [words_exact _ _ _ fit, accepted]; rfl)
    rw [len] at bound
    exact bound
  · cases ok

theorem decoder_peak_attained (n : Nat) (room : 8 + n * 504 < 2^64) :
    ∃ bs out, bs.length = 8 * (n+1) ∧ (∀ b ∈ bs, b < 256) ∧
      decodeMir bs = some (some out) ∧ out.length = peak (n+1) := by
  let ws := 0 :: List.replicate n (2^64 - 1)
  let bs := serialize 8 false ws
  obtain ⟨out, accepted, hits⟩ := peak_attained n room
  have valid := validBytes 8 false ws
  have fit : ∀ x ∈ ws, x < 2^64 := by
    intro x hx
    rcases List.mem_cons.mp hx with h | h
    · rw [h]; decide
    · rw [(List.mem_replicate.mp h).2]; decide
  have len : bs.length = 8 * ws.length := byteSize 8 false ws
  have count : ws.length = n+1 := by simp [ws]
  refine ⟨bs, out, len.trans (by rw [count]), valid, ?_, hits⟩
  rw [words_exact _ _ _ fit] at accepted
  have small : bs.length < 2^64 := by omega
  rw [decode_exact bs valid small, readIncremental, len,
    if_pos (by omega), Nat.mul_div_cancel_left _ (by decide : 0 < 8), readSerialized 8 false ws fit]
  simpa using accepted

end Relr.RustDecode
