import CoreLink

/-! Binary formats which are written and read by one description.

A `Codec` describes a value that ends where its own bytes say. A `Block`
describes one that fills the bytes given to it, such as the contents of a
section. Each carries a proof that reading gives back what was written, so
a format built from the ones here is proved by building it. Readers accept
more than the writers produce, such as padded LEB128 numbers. -/
namespace CoreLink

/-- `s` stands at position `p` of `b`. -/
def At (b : ByteArray) (p : Nat) (s : ByteArray) : Prop :=
  ∃ pre post, b = pre ++ s ++ post ∧ pre.size = p

theorem At.whole (s : ByteArray) : At s 0 s := ⟨.empty, .empty, by simp, by simp⟩

theorem At.left (h : At b p (s ++ t)) : At b p s := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre, t ++ post, by simp [ByteArray.append_assoc], rfl⟩

theorem At.right (h : At b p (s ++ t)) : At b (p+s.size) t := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ s, post, by simp [ByteArray.append_assoc], by simp⟩

theorem At.bound (h : At b p s) : p+s.size ≤ b.size := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp

theorem At.extract (h : At b p s) : b.extract p (p+s.size) = s := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [ByteArray.append_assoc]
  have := ByteArray.extract_append_size_add (a := pre) (b := s ++ post) (i := 0) (j := s.size)
  rw [Nat.add_zero] at this
  rw [this, ByteArray.extract_append_eq_left rfl]

/-! ### Readers -/

/-- Read a value at a position and return the position after it. -/
def Get (α : Type) := ByteArray → Nat → Result (α × Nat)

namespace Get

instance : Monad Get where
  pure v := fun _ p => .ok (v, p)
  bind g f := fun b p => match g b p with
    | .ok (v, q) => f v b q
    | .error e => .error e

def fail (reason : String) : Get α := fun _ p => .error s!"{reason} at {p}"

def check (test : Bool) (reason : String) : Get Unit := if test then pure () else fail reason

def byte : Get UInt8 := fun b p =>
  if h : p < b.size then .ok (b[p], p+1) else .error s!"truncated at {p}"

def bytes (n : Nat) : Get ByteArray := fun b p =>
  if p+n ≤ b.size then .ok (b.extract p (p+n), p+n) else .error s!"truncated at {p}"

/-- `n` values, after those already in `found`. -/
def many (g : Get α) : Nat → Array α → Get (Array α)
  | 0, found => pure found
  | n+1, found => do many g n (found.push (← g))

/-- Values up to the end of the bytes. `fuel` bounds their number. -/
def fill (g : Get α) : Nat → Array α → Get (Array α)
  | 0, found => fun b p =>
    if p = b.size then .ok (found, p) else .error s!"unexpected data at {p}"
  | n+1, found => fun b p =>
    if p = b.size then .ok (found, p) else (do fill g n (found.push (← g))) b p

/-- A value of a table that ends at `stop`. -/
def within (stop : Nat) (g : Get α) : Get α := fun b p => do
  let (v, q) ← g b p
  require (q ≤ stop) s!"truncated at {p}"
  return (v, q)

end Get

/-- `g` reads `v` from the bytes `s`, wherever they stand. -/
def Reads (g : Get α) (s : ByteArray) (v : α) : Prop :=
  ∀ b p, At b p s → g b p = .ok (v, p+s.size)

theorem Reads.pure (v : α) : Reads (Pure.pure v) .empty v := by
  intro b p _; simp [Pure.pure]

theorem Reads.bind {g : Get α} {f : α → Get β} (h : Reads g s v) (k : Reads (f v) t w) :
    Reads (g >>= f) (s ++ t) w := by
  intro b p a
  have e := k b _ a.right
  simp only [Bind.bind, h b p a.left, e, ByteArray.size_append, Nat.add_assoc]

/-- The last step of a reader. -/
theorem Reads.bind' {g : Get α} {f : α → Get β} (h : Reads g s v) (k : Reads (f v) .empty w) :
    Reads (g >>= f) s w := by
  simpa using h.bind k

theorem Reads.skip {f : Unit → Get β} (h : test = true) (k : Reads (f ()) t w) :
    Reads (Get.check test reason >>= f) t w := by
  subst h; simpa [Get.check] using (Reads.pure ()).bind k

def single (c : UInt8) : ByteArray := [c].toByteArray

@[simp] theorem size_single : (single c).size = 1 := by simp [single]

theorem Reads.byte (c : UInt8) : Reads Get.byte (single c) c := by
  rintro b p ⟨pre, post, rfl, rfl⟩
  have h : pre.size < (pre ++ single c ++ post).size := by simp; omega
  simp only [Get.byte, h, dite_true, size_single]
  congr 2
  rw [ByteArray.getElem_append_left (by simp), ByteArray.getElem_append_right (by simp)]
  simp [single, List.getElem_toByteArray]

theorem Reads.bytes (s : ByteArray) : Reads (Get.bytes s.size) s s := by
  intro b p a
  simp [Get.bytes, a.bound, a.extract]

theorem At.first (h : At b p (single c ++ t)) : b[p]? = some c := by
  obtain ⟨pre, post, rfl, rfl⟩ := h.left
  rw [getElem?_pos _ _ (by simp; omega), ByteArray.getElem_append_left (by simp),
    ByteArray.getElem_append_right (by simp)]
  simp [single, List.getElem_toByteArray]

theorem At.get (h : At b p e) (i : Nat) (k : i < e.size) : b[p+i]? = some e[i] := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [getElem?_pos _ _ (by simp; omega), ByteArray.getElem_append_left (by simp; omega),
    ByteArray.getElem_append_right (by omega)]
  simp

/-! ### Codecs -/

structure Codec (α : Type) where
  put : α → ByteArray
  get : Get α
  /-- Whether a value can be written. -/
  ok : α → Bool
  exact : ∀ v, ok v → Reads get (put v) v

structure Block (α : Type) where
  put : α → ByteArray
  get : ByteArray → Result α
  ok : α → Bool
  exact : ∀ v, ok v → get (put v) = .ok v

instance [Inhabited α] : Inhabited (Codec α) :=
  ⟨⟨fun _ => .empty, pure default, fun _ => false, by simp⟩⟩

/-- Write a value, or name what cannot be written. -/
def Block.write (c : Block α) (what : String) (v : α) : Result ByteArray :=
  if c.ok v then .ok (c.put v) else .error s!"{what} cannot be encoded"

theorem Block.write_exact {c : Block α} (h : c.write what v = .ok b) : c.get b = .ok v := by
  unfold Block.write at h
  split at h
  · cases h; exact c.exact v ‹_›
  · cases h

/-- Every value that `ok` allows can be written. -/
theorem Block.write_total {c : Block α} (h : c.ok v) : c.write what v = .ok (c.put v) := by
  simp [Block.write, h]

namespace Codec

def byte : Codec UInt8 where
  put := single
  get := Get.byte
  ok _ := true
  exact c _ := .byte c

/-- One value after another. -/
def pair (c : Codec α) (d : Codec β) : Codec (α × β) where
  put v := c.put v.1 ++ d.put v.2
  get := do
    let a ← c.get
    let b ← d.get
    return (a, b)
  ok v := c.ok v.1 && d.ok v.2
  exact v h := by
    simp only [Bool.and_eq_true] at h
    exact (c.exact _ h.1).bind ((d.exact _ h.2).bind' (.pure _))

/-- The same bytes read as another type. -/
def map (c : Codec α) (f : α → β) (g : β → α) (h : ∀ v, f (g v) = v) : Codec β where
  put v := c.put (g v)
  get := do return f (← c.get)
  ok v := c.ok (g v)
  exact v k := (c.exact _ k).bind' (by simpa [h] using Reads.pure v)

/-- Values for which `test` holds. -/
def filter (c : Codec α) (test : α → Bool) (reason : String) : Codec α where
  put := c.put
  get := do
    let v ← c.get
    Get.check (test v) reason
    return v
  ok v := c.ok v && test v
  exact v h := by
    simp only [Bool.and_eq_true] at h
    exact (c.exact _ h.1).bind' (.skip h.2 (.pure _))

/-- A value whose first part decides how to read the second. -/
def choice (c : Codec κ) (tag : α → κ) (arm : κ → Codec α) : Codec α where
  put v := c.put (tag v) ++ (arm (tag v)).put v
  get := do (arm (← c.get)).get
  ok v := c.ok (tag v) && (arm (tag v)).ok v
  exact v h := by
    simp only [Bool.and_eq_true] at h
    exact (c.exact _ h.1).bind ((arm _).exact v h.2)

/-- One form of a type that has several. `g` finds the parts of a value of
this form, and `f` puts them together. -/
def form (c : Codec α) (f : α → β) (g : β → Option α) (h : ∀ v a, g v = some a → f a = v) : Codec β where
  put v := ((g v).map c.put).getD .empty
  get := do return f (← c.get)
  ok v := (g v).any c.ok
  exact v k := by
    match e : g v with
    | .none => simp [e] at k
    | some a =>
      simp only [e, Option.any_some] at k
      exact (c.exact a k).bind' (by simpa [h v a e] using Reads.pure v)

/-- No value has this form. -/
def none (reason : String) : Codec α where
  put _ := .empty
  get := .fail reason
  ok _ := false
  exact := by simp

/-- No bytes at all. -/
def const [DecidableEq α] (v : α) : Codec α where
  put _ := .empty
  get := pure v
  ok w := w == v
  exact w h := by simp at h; subst h; exact .pure w

/-- One byte for each of a few values. -/
def enum [DecidableEq α] (table : List (UInt8 × α)) (reason : String) : Codec α where
  put v := single (((table.find? (·.2 == v)).map (·.1)).getD 0)
  get := do
    match table.lookup (← Get.byte) with
    | some v => return v
    | .none => .fail reason
  ok v := table.lookup (((table.find? (·.2 == v)).map (·.1)).getD 0) == some v
  exact v h := by
    refine (Reads.byte _).bind' ?_
    rw [eq_of_beq h]
    exact .pure v

/-- A value that is there only if `present`. -/
def optional [DecidableEq α] (present : Bool) (c : Codec α) : Codec (Option α) :=
  if present then c.form some id (fun _ _ h => h.symm) else const .none

end Codec

/-! ### Repetition -/

/-- The bytes of each value in turn. -/
def putAll (put : α → ByteArray) (vs : List α) : ByteArray := vs.foldl (fun b v => b ++ put v) .empty

theorem foldl_append (put : α → ByteArray) (vs : List α) (b : ByteArray) :
    vs.foldl (fun b v => b ++ put v) b = b ++ putAll put vs := by
  induction vs generalizing b with
  | nil => simp [putAll]
  | cons v vs ih =>
    have := ih (.empty ++ put v)
    simp only [putAll, List.foldl_cons, ih (b ++ put v), this]
    simp [ByteArray.append_assoc]

@[simp] theorem putAll_nil : putAll put [] = .empty := rfl

@[simp] theorem putAll_cons : putAll put (v :: vs) = put v ++ putAll put vs := by
  rw [putAll, List.foldl_cons, foldl_append]; simp

theorem reads_many (c : Codec α) (vs : List α) (h : ∀ v ∈ vs, c.ok v) (found : Array α) :
    Reads (c.get.many vs.length found) (putAll c.put vs) (found ++ vs.toArray) := by
  induction vs generalizing found with
  | nil => simpa [Get.many] using Reads.pure found
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have rest := ih h.2 (found.push v)
    rw [show found.push v ++ vs.toArray = found ++ (v :: vs).toArray by simp] at rest
    simpa [Get.many] using (c.exact v h.1).bind rest

theorem reads_fill (c : Codec α) (vs : List α) (h : ∀ v ∈ vs, c.ok v)
    (size : ∀ v ∈ vs, 0 < (c.put v).size) (found : Array α) (n p : Nat)
    (a : At b p (putAll c.put vs)) (stop : p+(putAll c.put vs).size = b.size) (fuel : b.size ≤ p+n) :
    c.get.fill n found b p = .ok (found ++ vs.toArray, b.size) := by
  induction vs generalizing found n p with
  | nil =>
    have : p = b.size := by simpa using stop
    cases n <;> simp [Get.fill, this]
  | cons v vs ih =>
    simp only [List.mem_cons, forall_eq_or_imp, putAll_cons, ByteArray.size_append] at h size a stop
    have : p ≠ b.size := by omega
    cases n with
    | zero => omega
    | succ n =>
      simp only [Get.fill, this, ite_false, Bind.bind, c.exact v h.1 b p a.left]
      rw [ih h.2 size.2 _ _ _ a.right (by omega) (by omega)]
      simp

namespace Codec

/-- A block of its own, which must be used up. -/
def block (c : Codec α) : Block α where
  put := c.put
  get b := do
    let (v, stop) ← c.get b 0
    require (stop == b.size) s!"unexpected data at {stop}"
    return v
  ok := c.ok
  exact v h := by
    simp [c.exact v h _ 0 (.whole _), require, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- As many values as fill the block. -/
def all (c : Codec α) : Block (Array α) where
  put vs := putAll c.put vs.toList
  get b := do return (← c.get.fill b.size #[] b 0).1
  ok vs := vs.all fun v => c.ok v && 0 < (c.put v).size
  exact vs h := by
    simp only [Array.all_eq_true_iff_forall_mem, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [reads_fill c vs.toList (fun v m => (h v (by simpa using m)).1)
      (fun v m => (h v (by simpa using m)).2) #[] _ 0 (.whole _) (by simp) (by simp)]
    simp [Bind.bind, Except.bind, Pure.pure, Except.pure]

end Codec

/-! ### Numbers -/

/-- Unsigned LEB128, in as few bytes as possible. -/
def putUnsigned (n : Nat) : ByteArray :=
  if n < 128 then single (.ofNat n) else single (.ofNat (n%128+128)) ++ putUnsigned (n/128)

/-- An unsigned number of at most `bits` bits, in no more bytes than they need. -/
def getUnsigned (bits : Nat) : Get Nat := do
  let c := (← Get.byte).toNat
  if c < 128 then
    Get.check (c < 2^bits) "number too large"
    return c
  else if h : bits ≤ 7 then .fail "number too long"
  else return c-128 + 128*(← getUnsigned (bits-7))

private theorem continuation_byte (n : Nat) (h : n < 128) :
    (UInt8.ofNat (n+128)).toNat = n+128 :=
  Nat.mod_eq_of_lt (Nat.add_lt_add_right h 128)

private theorem tail_bound {bits n : Nat} (long : ¬bits ≤ 7) (fits : n < 2^bits) :
    n/128 < 2^(bits-7) := by
  apply (Nat.div_lt_iff_lt_mul (by decide)).2
  rw [show (128 : Nat) = 2^7 from rfl, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_not_ge long)]
  exact fits

theorem reads_unsigned (bits n : Nat) (h : n < 2^bits) :
    Reads (getUnsigned bits) (putUnsigned n) n := by
  induction n using Nat.strongRecOn generalizing bits with
  | ind n ih =>
    unfold putUnsigned getUnsigned
    by_cases small : n < 128
    · rw [ite_eq_left small]
      refine (Reads.byte _).bind' ?_
      have e : (UInt8.ofNat n).toNat = n := Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
      simp only [e, small, ite_true]
      exact .skip (by simpa using h) (.pure _)
    · rw [ite_eq_right small]
      have e := continuation_byte _ (Nat.mod_lt n (by decide : 0 < 128))
      have long : ¬bits ≤ 7 := fun le =>
        small (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) le))
      refine (Reads.byte _).bind ?_
      simp only [e, Nat.not_lt.mpr (Nat.le_add_left 128 (n%128)), ite_false, long, dite_false]
      refine (ih (n/128) (Nat.div_lt_self (by omega) (by decide)) (bits-7) (tail_bound long h)).bind' ?_
      simpa [Nat.mod_add_div n 128] using Reads.pure n

/-- Signed LEB128, in as few bytes as possible. -/
def putSigned (n : Int) : ByteArray :=
  if -64 ≤ n ∧ n < 64 then single (.ofNat (n%128).toNat)
  else single (.ofNat ((n%128).toNat+128)) ++ putSigned (n/128)
termination_by n.natAbs
decreasing_by omega

/-- A number from -2^(bits-1) to 2^(bits-1)-1, in no more bytes than it needs. -/
def getSigned (bits : Nat) : Get Int := do
  let c := (← Get.byte).toNat
  if c < 128 then
    let n : Int := if c < 64 then c else c-128
    Get.check (-2^(bits-1) ≤ n ∧ n < 2^(bits-1)) "number too large"
    return n
  else if h : bits ≤ 7 then .fail "number too long"
  else return ((c-128 : Nat) : Int) + 128*(← getSigned (bits-7))

theorem reads_signed (bits : Nat) (n : Int) (h : -2^(bits-1) ≤ n ∧ n < 2^(bits-1)) :
    Reads (getSigned bits) (putSigned n) n := by
  generalize size : n.natAbs = m
  induction m using Nat.strongRecOn generalizing bits n with
  | ind m ih =>
    unfold putSigned getSigned
    have low : (n%128).toNat < 128 := by omega
    by_cases small : -64 ≤ n ∧ n < 64
    · rw [ite_eq_left small]
      refine (Reads.byte _).bind' ?_
      have e : (UInt8.ofNat (n%128).toNat).toNat = (n%128).toNat := Nat.mod_eq_of_lt (Nat.lt_trans low (by decide))
      have v : (if (n%128).toNat < 64 then ((n%128).toNat : Int) else (n%128).toNat-128) = n := by
        split <;> omega
      simp only [e, low, ite_true, v]
      exact .skip (by simpa using h) (.pure _)
    · rw [ite_eq_right small]
      have e := continuation_byte _ low
      have long : ¬bits ≤ 7 := fun le => by
        have := Nat.pow_le_pow_right (n := 2) (by omega) (show bits-1 ≤ 6 by omega)
        have : (2:Int)^(bits-1) ≤ 64 := by exact_mod_cast this
        omega
      have split : (2:Int)^(bits-1) = 128*2^(bits-7-1) := by
        rw [show (128 : Int) = 2^7 from rfl, ← Int.pow_add]; congr 1; omega
      refine (Reads.byte _).bind ?_
      simp only [e, Nat.not_lt.mpr (Nat.le_add_left 128 (n%128).toNat), ite_false, long, dite_false]
      refine (ih (n/128).natAbs (by omega) (bits-7) (n/128) (by omega) rfl).bind' ?_
      simpa [Int.max_eq_left (Int.emod_nonneg n (by decide : (128 : Int) ≠ 0)), Int.emod_add_mul_ediv] using Reads.pure n

/-- A little-endian number of `n` bytes. -/
def putFixed : Nat → Nat → ByteArray
  | 0, _ => .empty
  | n+1, v => single (.ofNat (v%256)) ++ putFixed n (v/256)

def getFixed : Nat → Get Nat
  | 0 => pure 0
  | n+1 => do
    let c ← Get.byte
    return c.toNat + 256*(← getFixed n)

theorem reads_fixed (n v : Nat) (h : v < 2^(8*n)) : Reads (getFixed n) (putFixed n v) v := by
  induction n generalizing v with
  | zero => have : v = 0 := by simpa using h
            subst this; exact .pure 0
  | succ n ih =>
    have split : 2^(8*(n+1)) = 256*2^(8*n) := by
      rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    refine (Reads.byte _).bind ((ih (v/256) (by omega)).bind' ?_)
    simpa [Nat.mod_add_div v 256] using Reads.pure v

namespace Codec

def unsigned (bits : Nat) : Codec Nat where
  put := putUnsigned
  get := getUnsigned bits
  ok n := n < 2^bits
  exact n h := reads_unsigned bits n (by simpa using h)

def signed (bits : Nat) : Codec Int where
  put := putSigned
  get := getSigned bits
  ok n := -2^(bits-1) ≤ n ∧ n < 2^(bits-1)
  exact n h := reads_signed bits n (by simpa using h)

/-- An `n`-byte number, least significant byte first. -/
def fixed (n : Nat) : Codec Nat where
  put := putFixed n
  get := getFixed n
  ok v := v < 2^(8*n)
  exact v h := reads_fixed n v (by simpa using h)

end Codec

/-! ### Padded numbers

Compilers leave room for a relocation by spelling a number with more bytes
than it needs. `getUnsigned_iff` says exactly which spellings are read, and
as what. -/

/-- The `k`-byte spelling of a number. The shortest one is the usual
encoding and longer ones are padded. -/
def padded : Nat → Nat → List UInt8
  | 0, _ => []
  | 1, v => [UInt8.ofNat v]
  | k+2, v => UInt8.ofNat (v%128+128) :: padded (k+1) (v/128)

/-- These bytes stand at position `p`. -/
def Spelled (b : ByteArray) (p : Nat) : List UInt8 → Prop
  | [] => True
  | c :: cs => (∃ h : p < b.size, b[p] = c) ∧ Spelled b (p+1) cs

@[simp] theorem padded_length (k v : Nat) : (padded k v).length = k := by
  fun_induction padded <;> simp_all

private theorem ite_at {t : Prop} [Decidable t] (f g : Get α) (b : ByteArray) (p : Nat) :
    (if t then f else g : Get α) b p = if t then f b p else g b p := by
  split <;> rfl

private theorem dite_at {t : Prop} [Decidable t] (f : t → Get α) (g : ¬t → Get α) (b : ByteArray) (p : Nat) :
    (if h : t then f h else g h : Get α) b p = if h : t then f h b p else g h b p := by
  split <;> rfl

theorem getUnsigned_step (bits : Nat) (b : ByteArray) (p : Nat) :
    getUnsigned bits b p =
      if h : p < b.size then
        let c := b[p].toNat
        if c < 128 then
          if c < 2^bits then .ok (c, p+1) else .error s!"number too large at {p+1}"
        else if bits ≤ 7 then .error s!"number too long at {p+1}"
        else match getUnsigned (bits-7) b (p+1) with
          | .ok (v, q) => .ok (c-128+128*v, q)
          | .error e => .error e
      else .error s!"truncated at {p}" := by
  rw [getUnsigned]
  simp only [Bind.bind, Get.byte]
  by_cases h : p < b.size
  · simp only [h, dite_true]
    refine (ite_at _ _ _ _).trans ?_
    split
    · by_cases fits : b[p].toNat < 2^bits <;> simp [fits, Pure.pure, Get.check, Get.fail] <;> rfl
    · refine (dite_at _ _ _ _).trans ?_
      split
      · rfl
      · simp only [Pure.pure]
        cases getUnsigned (bits-7) b (p+1) <;> rfl
  · simp [h]

/-- An unsigned number is read from exactly the spellings of at most
`bits/7` bytes, rounded up. -/
theorem getUnsigned_iff (bits : Nat) (pos : 0 < bits) (b : ByteArray) (p v q : Nat) :
    getUnsigned bits b p = .ok (v, q) ↔
      v < 2^bits ∧ ∃ k, 0 < k ∧ k ≤ (bits+6)/7 ∧ q = p+k ∧ v < 128^k ∧ Spelled b p (padded k v) := by
  induction bits using Nat.strongRecOn generalizing p v q with
  | ind bits ih =>
    rw [getUnsigned_step]
    constructor
    · intro h
      split at h
      · rename_i inside
        dsimp only at h
        split at h
        · rename_i small
          split at h
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨‹_›, 1, Nat.zero_lt_succ _, by omega, rfl, by simpa using small, by simp [padded, Spelled, inside]⟩
          · simp at h
        · rename_i large
          split at h
          · simp at h
          · rename_i long
            split at h
            · rename_i w r rest
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨fits, k, pos', le, rfl, bound, spelled⟩ := (ih _ (by omega) (by omega) _ _ _).1 rest
              have byteBound : b[p].toNat < 256 := b[p].toNat_lt
              have power : 2^bits = 128*2^(bits-7) := by
                rw [show (128 : Nat) = 2^7 from rfl, ← Nat.pow_add]; congr 1; omega
              obtain ⟨k, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, (Nat.sub_add_cancel pos').symm⟩
              refine ⟨by omega, k+2, Nat.zero_lt_succ _, by omega, by rw [Nat.add_assoc, Nat.one_add], by rw [Nat.pow_succ]; omega, ?_⟩
              rw [padded, show (b[p].toNat-128+128*w)%128+128 = b[p].toNat by omega,
                show (b[p].toNat-128+128*w)/128 = w by omega]
              exact ⟨⟨inside, by simp⟩, spelled⟩
            · simp at h
      · simp at h
    · rintro ⟨fits, k, pos', le, rfl, bound, spelled⟩
      match k, pos' with
      | 1, _ =>
        obtain ⟨⟨inside, same⟩, _⟩ := spelled
        have small : v < 128 := by simpa using bound
        have value : b[p].toNat = v := by rw [same]; exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
        simp [inside, value, small, fits]
      | k+2, _ =>
        rw [padded] at spelled
        obtain ⟨⟨inside, same⟩, rest⟩ := spelled
        have value : b[p].toNat = v%128+128 := by rw [same]; exact continuation_byte _ (Nat.mod_lt _ (by decide))
        have long : ¬bits ≤ 7 := by omega
        have tail := (ih (bits-7) (by omega) (by omega) (p+1) (v/128) (p+1+(k+1))).2
          ⟨tail_bound long fits, k+1, Nat.zero_lt_succ _, by omega, rfl,
            (Nat.div_lt_iff_lt_mul (by decide)).2 (by rwa [Nat.pow_succ] at bound), rest⟩
        simp only [inside, dite_true, value, tail, Nat.not_lt.mpr (Nat.le_add_left 128 (v%128)),
          long, ite_false, Nat.add_sub_cancel, Nat.mod_add_div, Nat.add_assoc, Nat.one_add]

/-! ### Names -/

/-- Reading a name gives the characters whose bytes were written. -/
theorem spell_plain (s : String) (h : (letters s).all (· < 256)) : spell (plain s) = s := by
  have same : ∀ c ∈ s.toList, Char.ofNat c.toNat.toUInt8.toNat = c := by
    intro c m
    have : c.toNat < 256 := by simpa using List.all_eq_true.mp h c.toNat (List.mem_map_of_mem m)
    simp [Nat.mod_eq_of_lt this]
  simp only [spell, plain, ofLetters, letters, List.map_toArray, List.map_map]
  rw [List.map_congr_left (g := id) (by simpa using same)]
  simp

end CoreLink
