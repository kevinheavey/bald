import PeLinkInput

/-! Bytes at image addresses, as the loader sees them. Decoders read a
`Memory` and never a writer's data. -/
namespace PeLink.Tables
open CoreLink

/-- An image by address relative to its base. -/
structure Memory where
  /-- Every mapped address is below this. -/
  size : Nat
  byte : Nat → Option UInt8

namespace Memory

/-- An image whose first byte is at address zero. -/
def flat (b : ByteArray) : Memory := ⟨b.size, fun a => b.data[a]?⟩

def get (m : Memory) (a : Nat) : Result UInt8 :=
  if a < m.size then
    match m.byte a with
    | some b => .ok b
    | none => .error s!"unmapped address {a}"
  else .error s!"address {a} is past the image"

/-- A little-endian number of `n` bytes. -/
def number (m : Memory) (a : Nat) : Nat → Result Nat
  | 0 => .ok 0
  | n+1 => do
    let low ← m.get a
    let high ← m.number (a+1) n
    return low.toNat+256*high

private def letters (m : Memory) : Nat → Nat → Result (List Char)
  | 0, _ => .error "unterminated name"
  | fuel+1, a => do
    let b ← m.get a
    if b = 0 then return []
    return Char.ofNat b.toNat :: (← letters m fuel (a+1))

/-- A name that ends with a zero byte, spelled as in `CoreLink.spell`. -/
def text (m : Memory) (a : Nat) : Result String := String.ofList <$> m.letters m.size a

/-- `count` rows that are `stride` bytes apart. -/
def rows (read : Nat → Result α) (stride a count : Nat) : Result (List α) :=
  (List.range' a count stride).mapM read

private def listing (read : Nat → Result (Option α)) (stride : Nat) : Nat → Nat → Result (List α)
  | 0, _ => .error "unterminated table"
  | fuel+1, a => do
    let some x ← read a | return []
    return x :: (← listing read stride fuel (a+stride))

/-- Rows up to the first empty one, for which `read` gives `none`. -/
def list (m : Memory) (read : Nat → Result (Option α)) (stride a : Nat) : Result (List α) :=
  listing read stride m.size a

/-- The bytes at an address and after it. -/
def Holds (m : Memory) : Nat → List UInt8 → Prop
  | _, [] => True
  | a, b :: bs => m.get a = .ok b ∧ m.Holds (a+1) bs

theorem holds_append {m : Memory} {a : Nat} {x y : List UInt8} :
    m.Holds a (x ++ y) ↔ m.Holds a x ∧ m.Holds (a+x.length) y := by
  induction x generalizing a with
  | nil => simp [Holds]
  | cons b bs ih =>
    simp only [List.cons_append,Holds,ih,List.length_cons,and_assoc]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

theorem get_lt {m : Memory} {a : Nat} {b : UInt8} (h : m.get a = .ok b) : a < m.size := by
  unfold get at h; split at h
  · assumption
  · cases h

/-- A flat image holds each part of itself. -/
theorem holds_flat (pre post : List UInt8) (x : List UInt8) :
    (flat ⟨(pre ++ x ++ post).toArray⟩).Holds pre.length x := by
  induction x generalizing pre with
  | nil => trivial
  | cons b bs ih =>
    refine ⟨?_,?_⟩
    · simp [get,flat,ByteArray.size]
    · have := ih (pre ++ [b])
      simpa using this

end Memory

/-- A little-endian number of `n` bytes. -/
def leBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n+1, v => v.toUInt8 :: leBytes n (v/256)

@[simp] theorem leBytes_length (n v : Nat) : (leBytes n v).length = n := by
  induction n generalizing v <;> simp_all [leBytes]

/-- Whether a name can be written as nonzero bytes and a zero. -/
def writable (s : String) : Bool := s.toList.all fun c => 0 < c.toNat && c.toNat < 256

/-- The bytes of a name and the zero that ends it. -/
def ended (s : String) : List UInt8 := s.toList.map (·.toNat.toUInt8) ++ [0]

theorem flatMap_length {f : α → List β} {n : Nat} {xs : List α} (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = n*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,h x (by simp),ih (fun y hy => h y (by simp [hy]))]
    simp [Nat.mul_add,Nat.add_comm]

namespace Memory

theorem number_leBytes {m : Memory} {a n v : Nat} (h : m.Holds a (leBytes n v)) (hv : v < 256^n) :
    m.number a n = .ok v := by
  induction n generalizing a v with
  | zero => simp only [Nat.pow_zero] at hv; simp [number,show v = 0 by omega]
  | succ n ih =>
    obtain ⟨h0,h1⟩ := h
    have : v/256 < 256^n := by
      rw [Nat.pow_succ] at hv; exact Nat.div_lt_of_lt_mul (by omega)
    simp only [number,h0,ih h1 this]
    show Except.ok _ = _
    congr 1
    have : v.toUInt8.toNat = v%256 := by simp
    omega

private theorem letters_ended {m : Memory} {a fuel : Nat} {cs : List Char}
    (hc : ∀ c ∈ cs, 0 < c.toNat ∧ c.toNat < 256)
    (h : m.Holds a (cs.map (·.toNat.toUInt8) ++ [0])) (hf : cs.length < fuel) :
    m.letters fuel a = .ok cs := by
  induction cs generalizing a fuel with
  | nil =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by simp at hf; omega⟩
    simp only [List.map_nil,List.nil_append,Holds] at h
    simp [letters,h.1,bind,Except.bind,pure,Except.pure]
  | cons c cs ih =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by simp at hf; omega⟩
    simp only [List.map_cons,List.cons_append,Holds] at h
    have ⟨c0,c1⟩ := hc c (by simp)
    have e : c.toNat.toUInt8.toNat = c.toNat := by simp; omega
    have nz : c.toNat.toUInt8 ≠ 0 := by
      intro z; rw [z] at e; simp at e; omega
    have back : Char.ofNat c.toNat = c := Char.ofNat_toNat c
    simp [letters,h.1,nz,e,back,ih (fun c h => hc c (by simp [h])) h.2 (by simp at hf; omega),
      bind,Except.bind,pure,Except.pure]

theorem holds_fits {m : Memory} {a : Nat} {bs : List UInt8} (h : m.Holds a bs) (hb : bs ≠ []) :
    a+bs.length ≤ m.size := by
  induction bs generalizing a with
  | nil => contradiction
  | cons b bs ih =>
    have := get_lt h.1
    by_cases e : bs = []
    · simp [e]; omega
    · have := ih h.2 e; simp; omega

theorem text_ended {m : Memory} {a : Nat} {s : String} (hs : writable s)
    (h : m.Holds a (ended s)) : m.text a = .ok s := by
  have fits := holds_fits h (by simp [ended])
  simp only [ended,List.length_append,List.length_map,List.length_singleton] at fits
  have := letters_ended (cs := s.toList) (fuel := m.size)
    (by simpa [writable] using hs) h (by omega)
  simp [text,this,Functor.map,Except.map]

theorem rows_ok {m : Memory} {read : Nat → Result α} {enc : α → List UInt8} {stride a : Nat}
    {xs : List α} (size : ∀ x ∈ xs, (enc x).length = stride)
    (row : ∀ x ∈ xs, ∀ a, m.Holds a (enc x) → read a = .ok x)
    (h : m.Holds a (xs.flatMap enc)) : rows read stride a xs.length = .ok xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,holds_append,size x (by simp)] at h
    have := ih (fun x h => size x (by simp [h])) (fun x h => row x (by simp [h])) h.2
    simp only [rows] at this
    simp [rows,List.range'_succ,row x (by simp) a h.1,this,bind,Except.bind,pure,Except.pure]

private theorem listing_ok {read : Nat → Result (Option α)} {stride fuel a : Nat} {xs : List α}
    (hf : xs.length < fuel)
    (row : ∀ k (h : k < xs.length), read (a+stride*k) = .ok (some xs[k]))
    (stop : read (a+stride*xs.length) = .ok none) : listing read stride fuel a = .ok xs := by
  induction xs generalizing a fuel with
  | nil =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by simp at hf; omega⟩
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    simp [listing,stop,bind,Except.bind,pure,Except.pure]
  | cons x xs ih =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by simp at hf; omega⟩
    have first := row 0 (by simp)
    simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero] at first
    have shift (k : Nat) : a+stride+stride*k = a+stride*(k+1) := by rw [Nat.mul_succ]; omega
    have rest := ih (a := a+stride) (fuel := f) (by simp at hf; omega)
      (fun k h => by rw [shift,row (k+1) (by simp; omega)]; simp)
      (by rw [shift]; simpa using stop)
    simp [listing,first,rest,bind,Except.bind,pure,Except.pure]

theorem list_ok {m : Memory} {read : Nat → Result (Option α)} {stride a : Nat} {xs : List α}
    (hf : xs.length < m.size)
    (row : ∀ k (h : k < xs.length), read (a+stride*k) = .ok (some xs[k]))
    (stop : read (a+stride*xs.length) = .ok none) : m.list read stride a = .ok xs :=
  listing_ok hf row stop

private theorem listing_rows {read : Nat → Result (Option α)} {stride : Nat} : ∀ {fuel a : Nat} {xs : List α}, listing read stride fuel a = .ok xs →
    (∀ k (h : k < xs.length), read (a+stride*k) = .ok (some xs[k])) ∧ read (a+stride*xs.length) = .ok none
  | 0, a, xs, h => by simp [listing] at h
  | fuel+1, a, xs, h => by
    unfold listing at h
    obtain ⟨o,here,h⟩ := bind_ok.mp h
    cases o with
    | none => cases h; exact ⟨fun k lt => absurd lt (by simp),by simpa using here⟩
    | some x =>
      obtain ⟨ys,rest,h⟩ := bind_ok.mp h
      cases h
      obtain ⟨each,stop⟩ := listing_rows rest
      have next (k : Nat) : a+stride*(k+1) = a+stride+stride*k := by rw [Nat.mul_succ]; omega
      refine ⟨fun k lt => ?_,by rw [List.length_cons,next]; exact stop⟩
      cases k with
      | zero => simpa using here
      | succ k => rw [next]; simpa using each k (by simpa using lt)

/-- What a list says of each row, and of the end. -/
theorem list_rows {m : Memory} {read : Nat → Result (Option α)} {stride a : Nat} {xs : List α} (h : m.list read stride a = .ok xs) :
    (∀ k (h : k < xs.length), read (a+stride*k) = .ok (some xs[k])) ∧ read (a+stride*xs.length) = .ok none := listing_rows h

/-- `list_ok` for rows that were written one after another. -/
theorem list_held {m : Memory} {read : Nat → Result (Option α)} {enc : β → List UInt8}
    {out : β → α} {last : List UInt8} {stride a : Nat} {xs : List β} (wide : 0 < stride)
    (size : ∀ x ∈ xs, (enc x).length = stride) (nonempty : last ≠ [])
    (row : ∀ x ∈ xs, ∀ a, m.Holds a (enc x) → read a = .ok (some (out x)))
    (stop : ∀ a, m.Holds a last → read a = .ok none)
    (h : m.Holds a (xs.flatMap enc ++ last)) : m.list read stride a = .ok (xs.map out) := by
  have ⟨body,tail⟩ := holds_append.mp h
  rw [flatMap_length size] at tail
  have fits := holds_fits tail nonempty
  have : 0 < last.length := List.length_pos_iff.mpr nonempty
  have : xs.length ≤ stride*xs.length := Nat.le_mul_of_pos_left _ wide
  refine list_ok (by simp; omega) (fun k hk => ?_) (by simpa using stop _ tail)
  have hk' : k < xs.length := by simpa using hk
  have split : xs = xs.take k ++ xs[k] :: xs.drop (k+1) := by simp
  rw [split,List.flatMap_append,List.flatMap_cons,holds_append,holds_append,
    flatMap_length (fun y hy => size y (List.mem_of_mem_take hy))] at body
  have := row _ (List.getElem_mem hk') _ body.2.1
  simpa [Nat.min_eq_left (Nat.le_of_lt hk')] using this

end Memory

/-- Bytes that a writer puts at an address. -/
structure Piece where
  address : Nat
  data : ByteArray
  deriving Inhabited

namespace Piece

def ofList (address : Nat) (bytes : List UInt8) : Piece := ⟨address, ⟨bytes.toArray⟩⟩

/-- Whether an image has the piece at its address. -/
def In (p : Piece) (m : Memory) : Prop := m.Holds p.address p.data.data.toList

@[simp] theorem ofList_in {a : Nat} {bytes : List UInt8} {m : Memory} :
    (ofList a bytes).In m ↔ m.Holds a bytes := by simp [ofList,In]

end Piece

/-- A finished table. -/
structure Table where
  /-- Address and size for the data directory. -/
  directory : Nat × Nat
  pieces : List Piece
  deriving Inhabited

/-- Whether an image has every part of the table. -/
def Table.In (t : Table) (m : Memory) : Prop := ∀ p ∈ t.pieces, p.In m

/-- Refuse a list with a bad element, which `reason` describes. -/
def each (xs : List α) (test : α → Bool) (reason : α → String) : Result Unit :=
  match xs.find? (!test ·) with
  | some x => .error (reason x)
  | none => .ok ()

theorem each_ok {xs : List α} {test : α → Bool} {reason : α → String} {u : Unit}
    (h : each xs test reason = .ok u) : ∀ x ∈ xs, test x = true := by
  unfold each at h
  split at h
  · cases h
  · rename_i e; simpa using e

end PeLink.Tables
