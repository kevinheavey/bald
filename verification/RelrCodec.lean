import Std

/-!
ELF RELR over mathematical addresses. A table word is either the even
address itself or twice a bitmap plus one. Only the decoder interprets
the low tag bit. Its cursor can exceed the address space after the last
set bit. The incremental reader may conservatively refuse such a table.
-/
namespace Relr

def slots (w : Nat) := 8 * w - 1

/-- At each of the next n word positions, consume a matching head.
A different residue stays at the head and forces a new direct word. -/
def window (w : Nat) : Nat → Nat → List Nat → Nat × List Nat
  | 0, _, xs => (0, xs)
  | _ + 1, _, [] => (0, [])
  | n + 1, c, x :: xs =>
    let hit := x == c
    let tail := window w n (c + w) (if hit then xs else x :: xs)
    (2 * tail.1 + (if hit then 1 else 0), tail.2)

/-- An independent loader, reading one low-order payload bit at a time. -/
def expand (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, c, bits =>
    let tail := expand w n (c + w) (bits / 2)
    if bits % 2 = 1 then c :: tail else tail

@[simp] theorem noBits (w n c : Nat) : expand w n c 0 = [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [expand, ih]

private theorem oddTag (n : Nat) : (2 * n + 1) % 2 = 1 := by omega
private theorem payload (n : Nat) : (2 * n + 1) / 2 = n := by omega

private theorem windowSpec (w n c : Nat) (xs : List Nat) :
    let r := window w n c xs
    expand w n c r.1 ++ r.2 = xs ∧ r.1 < 2 ^ n ∧
      (r.1 ≠ 0 → r.2.length < xs.length) := by
  induction n generalizing c xs with
  | zero => simp [window]
  | succ n ih =>
    cases xs with
    | nil => simp [window, Nat.pow_succ, Nat.two_pow_pos]
    | cons x xs =>
      by_cases hit : x = c
      · subst x
        obtain ⟨a,b,_⟩ := ih (c + w) xs
        have l := congrArg List.length a
        simp only [List.length_append] at l
        simp [window, expand, Nat.pow_succ, a, oddTag, payload]
        omega
      · obtain ⟨a,b,d⟩ := ih (c + w) (x :: xs)
        simp only [List.length_cons] at d
        simp [window, hit, expand, Nat.pow_succ, a]
        omega

/-- The fuel is a structural recursion measure. Each nonempty step
consumes a direct site or a nonempty window, so input length suffices. -/
def pack (w : Nat) : Nat → Option Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | k + 1, none, x :: xs => x :: pack w k (some (x + w)) xs
  | k + 1, some c, x :: xs =>
    let r := window w (slots w) c (x :: xs)
    if r.1 = 0 then x :: pack w k (some (x + w)) xs
    else (2 * r.1 + 1) :: pack w k (some (c + slots w * w)) r.2

def encode (w : Nat) (xs : List Nat) := pack w xs.length none xs

def load (w : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | c, word :: words =>
    if word % 2 = 0 then word :: load w (word + w) words
    else expand w (slots w) c (word / 2) ++ load w (c + slots w * w) words

def decode (w : Nat) (words : List Nat) := load w 0 words

private theorem paddingEmpty (w c n : Nat) : load w c (List.replicate n 1) = [] := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, load, ih]

private theorem invert (w k : Nat) (cur : Option Nat) (xs : List Nat)
    (h : xs.length ≤ k) (he : ∀ x ∈ xs, x % 2 = 0) (pad : Nat) :
    load w (cur.getD 0) (pack w k cur xs ++ List.replicate pad 1) = xs := by
  induction k generalizing xs cur with
  | zero =>
    have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    exact paddingEmpty w _ _
  | succ k ih =>
    cases xs with
    | nil => cases cur <;> simp [pack, paddingEmpty]
    | cons x xs =>
      have hx := he x (by simp)
      have next := ih (some (x + w)) xs (by simpa using h)
        (fun y hy => he y (by simp [hy]))
      simp only [Option.getD_some] at next
      cases cur with
      | none => simp [pack, load, hx, next]
      | some c =>
        let r := window w (slots w) c (x :: xs)
        obtain ⟨shape, _, progress⟩ := windowSpec w (slots w) c (x :: xs)
        by_cases hz : (window w (slots w) c (x :: xs)).1 = 0
        · simp only [pack, ite_eq_left hz, List.cons_append, load, ite_eq_left hx, next]
        · have rest := ih (some (c + slots w * w)) r.2
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (progress hz) h)) (by
              intro y hy
              apply he
              rw [← shape]
              exact List.mem_append_right _ hy)
          simp only [Option.getD_some, r] at rest
          simp only [pack, ite_eq_right hz, List.cons_append, load, oddTag, payload, Option.getD_some]
          simp [rest, shape] at *

/-- Literal addresses have a zero tag. The decoder recovers the exact
order, including every gap, regardless of the number of bitmap words.
The argument even works for noncanonical input order. -/
theorem roundTrip (w : Nat) (_hw : w = 4 ∨ w = 8) (xs : List Nat)
    (_hs : xs.Pairwise (· < ·)) (he : ∀ x ∈ xs, x % 2 = 0) (padding : Nat) :
    decode w (encode w xs ++ List.replicate padding 1) = xs :=
  invert w xs.length none xs (Nat.le_refl _) he padding


/-- The packed stream cannot require more words than there are input
sites, and each word fits the target. The bit budget leaves room for
the tag even when all slots in a window are set. -/
theorem packBounds (w : Nat) (hw : w = 4 ∨ w = 8) (k : Nat)
    (cur : Option Nat) (xs : List Nat) (hf : ∀ x ∈ xs, x < 256 ^ w) :
    (pack w k cur xs).length ≤ xs.length ∧
      ∀ t ∈ pack w k cur xs, t < 256 ^ w := by
  induction k generalizing xs cur with
  | zero => simp [pack]
  | succ k ih =>
    cases xs with
    | nil => cases cur <;> simp [pack]
    | cons x xs =>
      have hx := hf x (by simp)
      obtain ⟨l, fit⟩ := ih (some (x + w)) xs (fun y hy => hf y (by simp [hy]))
      cases cur with
      | none => simp only [pack, List.length_cons, List.forall_mem_cons]; exact ⟨by omega, hx, fit⟩
      | some c =>
        obtain ⟨shape, width, progress⟩ := windowSpec w (slots w) c (x :: xs)
        by_cases h : (window w (slots w) c (x :: xs)).1 = 0
        · simp only [pack, ite_eq_left h, List.length_cons, List.forall_mem_cons]
          exact ⟨by omega, hx, fit⟩
        · obtain ⟨lr, fr⟩ := ih (some (c + slots w * w)) (window w (slots w) c (x :: xs)).2 (by
            intro y hy
            apply hf
            rw [← shape]
            exact List.mem_append_right _ hy)
          have step := progress h
          have power : 256 ^ w = 2 ^ slots w * 2 := by rcases hw with rfl | rfl <;> decide
          simp only [pack, ite_eq_right h, List.length_cons, List.forall_mem_cons]
          simp only [List.length_cons] at step
          exact ⟨by omega, by omega, fr⟩

theorem reservation (w : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hf : ∀ x ∈ xs, x < 256 ^ w) : (encode w xs).length ≤ xs.length :=
  (packBounds w hw xs.length none xs hf).1

/-- The encoder emits no empty bitmap. A lone tag bit may only come from
a later padding step in the writer. -/
theorem noEmptyBitmap (w : Nat) (xs : List Nat) (even : ∀ x ∈ xs, x % 2 = 0) :
    1 ∉ encode w xs := by
  suffices ∀ k cur ys, (∀ x ∈ ys, x % 2 = 0) → 1 ∉ pack w k cur ys from
    this xs.length none xs even
  intro k
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    intro cur ys he
    cases ys with
    | nil => cases cur <;> simp [pack]
    | cons y ys =>
      have ne : 1 ≠ y := by have := he y (by simp); omega
      have tail := ih (some (y + w)) ys (fun x hx => he x (by simp [hx]))
      cases cur with
      | none => simp [pack, ne, tail]
      | some c =>
        rw [pack]
        split
        · simp [ne, tail]
        · rename_i nz
          have rest := ih (some (c + slots w * w)) (window w (slots w) c (y :: ys)).2 (by
            intro x hx
            apply he
            rw [← (windowSpec w (slots w) c (y :: ys)).1]
            exact List.mem_append_right _ hx)
          simp only [List.mem_cons, rest, or_false]
          omega

def octets : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => x % 256 :: octets k (x / 256)

def value : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * value bs

theorem octetsValue (w x : Nat) (fit : x < 256 ^ w) : value (octets w x) = x := by
  induction w generalizing x with
  | zero => simp at fit; simp [octets, value]; omega
  | succ w ih =>
    rw [Nat.pow_succ] at fit
    rw [octets, value, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit), Nat.mod_add_div]

private theorem octetsLength (w x : Nat) : (octets w x).length = w := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [octets, ih]

def order (be : Bool) (bs : List Nat) := if be then bs.reverse else bs

def serialize (w : Nat) (be : Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => order be (octets w x) ++ serialize w be xs

def readWords (w : Nat) (be : Bool) : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, bs => value (order be (bs.take w)) :: readWords w be n (bs.drop w)

private theorem wordSize (w word : Nat) (be : Bool) : (order be (octets w word)).length = w := by
  cases be <;> simp [order, octetsLength]

theorem byteSize (w : Nat) (be : Bool) (words : List Nat) :
    (serialize w be words).length = w * words.length := by
  induction words with
  | nil => simp [serialize]
  | cons x xs ih =>
    simp only [serialize, List.length_append, wordSize, List.length_cons, Nat.mul_succ] at *
    omega

theorem readSerialized (w : Nat) (be : Bool) (words : List Nat) (fit : ∀ x ∈ words, x < 256 ^ w) :
    readWords w be words.length (serialize w be words) = words := by
  induction words with
  | nil => rfl
  | cons x xs ih =>
    have h := wordSize w x be
    have inv : order be (order be (octets w x)) = octets w x := by cases be <;> simp [order]
    rw [List.forall_mem_cons] at fit
    change readWords w be (xs.length + 1) (order be (octets w x) ++ serialize w be xs) = _
    rw [readWords, List.take_left' h, List.drop_left' h, inv, octetsValue w x fit.1, ih fit.2]

def emit (w : Nat) (be : Bool) (xs : List Nat) (padding : Nat) :=
  serialize w be (encode w xs ++ List.replicate padding 1)

def readWire (w : Nat) (be : Bool) (data : List Nat) :=
  decode w (readWords w be (data.length / w) data)

theorem wireRoundTrip (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (he : ∀ x ∈ xs, x % 2 = 0)
    (hf : ∀ x ∈ xs, x < 256 ^ w) (padding : Nat) :
    readWire w be (emit w be xs padding) = xs := by
  have hp : 0 < w := by omega
  unfold readWire emit
  rw [byteSize, Nat.mul_div_cancel_left _ hp, readSerialized, roundTrip w hw xs hs he]
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (packBounds w hw xs.length none xs hf).2 x h
  · rw [(List.mem_replicate.mp h).2]
    rcases hw with rfl | rfl <;> decide


theorem validOctets (w x : Nat) : ∀ b ∈ octets w x, b < 256 := by
  induction w generalizing x with
  | zero => simp [octets]
  | succ n ih =>
    rw [octets, List.forall_mem_cons]
    exact ⟨Nat.mod_lt _ (by decide), ih _⟩

theorem validBytes (w : Nat) (be : Bool) (words : List Nat) :
    ∀ b ∈ serialize w be words, b < 256 := by
  induction words with
  | nil => simp [serialize]
  | cons x xs ih =>
    intro b hb
    rw [serialize] at hb
    rcases List.mem_append.mp hb with h | h
    · apply validOctets w x
      cases be <;> simpa [order] using h
    · exact ih _ h

/-- Once a reservation fits, even a larger reservation left by a retry
is filled exactly. All bytes are representable and every site survives. -/
theorem settled (w : Nat) (hw : w = 4 ∨ w = 8) (be : Bool) (xs : List Nat)
    (hs : xs.Pairwise (· < ·)) (he : ∀ x ∈ xs, x % 2 = 0)
    (hf : ∀ x ∈ xs, x < 256 ^ w) (capacity : Nat) (fits : (encode w xs).length ≤ capacity) :
    let data := emit w be xs (capacity - (encode w xs).length)
    data.length = w * capacity ∧ (∀ b ∈ data, b < 256) ∧ readWire w be data = xs := by
  refine ⟨?_, validBytes _ _ _, wireRoundTrip w hw be xs hs he hf _⟩
  simp only [emit, byteSize, List.length_append, List.length_replicate, Nat.add_sub_of_le fits]

/-- The incremental reader requires an initial literal and a representable
exclusive end even for a padding window. Model that policy separately
from the loader, which uses mathematical cursors. -/
def checked : Option Nat → List Nat → Option (List Nat)
  | _, [] => some []
  | cur, word :: words =>
    if word % 2 = 0 then
      if word + 8 < 2 ^ 64 then
        (checked (some (word + 8)) words).map (word :: ·)
      else none
    else match cur with
      | none => none
      | some c =>
        if c + 504 < 2 ^ 64 then
          (checked (some (c + 504)) words).map (expand 8 63 c (word / 2) ++ ·)
        else none

def readable : Option Nat → List Nat → Bool
  | _, [] => true
  | cur, word :: words =>
    let direct := word % 2 == 0
    let base := if direct then some word else cur
    match base with
    | none => false
    | some b =>
      let endPos := b + (if direct then 8 else 504)
      decide (endPos < 2 ^ 64) && readable (some endPos) words

theorem checkedSpec (cur : Option Nat) (words : List Nat) :
    checked cur words =
      if readable cur words then some (load 8 (cur.getD 0) words) else none := by
  induction words generalizing cur with
  | nil => simp [checked, readable, load]
  | cons x xs ih =>
    by_cases direct : x % 2 = 0
    · by_cases fits : x + 8 < 2 ^ 64
      · cases h : readable (some (x + 8)) xs <;>
          simp [checked, readable, load, direct, fits, ih, h]
      · simp [checked, readable, direct, fits]
    · cases cur with
      | none => simp [checked, readable, direct]
      | some c =>
        by_cases fits : c + 504 < 2 ^ 64
        · cases h : readable (some (c + 504)) xs <;>
            simp [checked, readable, load, direct, fits, ih, h, slots]
        · simp [checked, readable, direct, fits]

def readIncremental (data : List Nat) : Option (List Nat) :=
  if data.length % 8 = 0 then checked none (readWords 8 false (data.length / 8) data)
  else none

theorem incrementalSpec (data : List Nat) :
    readIncremental data =
      if data.length % 8 = 0 ∧ readable none (readWords 8 false (data.length / 8) data)
      then some (readWire 8 false data) else none := by
  by_cases h : data.length % 8 = 0 <;>
    simp [readIncremental, checkedSpec, readWire, decode, h]

end Relr
