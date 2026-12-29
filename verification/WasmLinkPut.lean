import WasmLinkMeaningField
import WasmLinkRelocProofs

/-! A linker that copies contents and then writes over each field, one after another, leaves what `Same` describes. -/
namespace WasmLink.Meaning
open CoreLink

/-- `b` with `new` over what was there from position `p` on. -/
def put (b : Bytes) (p : Nat) (new : Bytes) : Bytes := b.take p ++ new ++ b.drop (p+new.length)

/-- `b` after writing all numbers, in this order. -/
def putAll (b : Bytes) : List (Fixup × Int) → Bytes
  | [] => b
  | (fx, v) :: rest => putAll (match rule fx.kind with
    | some r => put b fx.offset (r.field.encode v)
    | none => b) rest

/-- Fields from position `p` on, in order, apart and in bounds. In `b` each is a number that takes up all bytes that the
relocation reserves, as compilers write them. -/
def Whole (b : Bytes) : Nat → List Fixup → Prop
  | _, [] => True
  | p, fx :: rest => ∃ r f role was, rule fx.kind = some r ∧ field? fx.kind = some (f, role) ∧ p ≤ fx.offset ∧
      fx.offset+r.field.width ≤ b.length ∧ f.read ((b.drop fx.offset).take r.field.width) = some (was, []) ∧
      Whole b (fx.offset+r.field.width) rest

private theorem mark_cons (d e : Nat) (tail : List Nat) : mark (d :: e :: tail) = UInt8.ofNat (d+128) :: mark (e :: tail) := by
  rw [mark]; simp

private theorem uleb_mark (n : Nat) (ds : List Nat) (some_ : ds ≠ []) (small : ∀ d ∈ ds, d < 128) (fits : ds.length ≤ n) :
    uleb n (mark ds) = some (total 128 ds, []) := by
  induction ds generalizing n with
  | nil => contradiction
  | cons d rest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by simp at fits; omega⟩
    have hd : d < 128 := small d (by simp)
    cases rest with
    | nil =>
      have : (UInt8.ofNat d).toNat = d := by simp [UInt8.toNat_ofNat']; omega
      simp [mark, uleb, this, hd, total]
    | cons e tail =>
      have := ih n (by simp) (fun x hx => small x (by simp [hx])) (by simpa using fits)
      have hb : (UInt8.ofNat (d+128)).toNat = d+128 := by simp [UInt8.toNat_ofNat']; omega
      rw [mark_cons, uleb, hb, ite_eq_right (by omega), this]
      simp [total]

private theorem sleb_mark (n : Nat) (ds : List Nat) (some_ : ds ≠ []) (small : ∀ d ∈ ds, d < 128) (fits : ds.length ≤ n) :
    sleb n (mark ds) = some (wrap true (128^ds.length) (total 128 ds), []) := by
  induction ds generalizing n with
  | nil => contradiction
  | cons d rest ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by simp at fits; omega⟩
    have hd : d < 128 := small d (by simp)
    cases rest with
    | nil =>
      have : (UInt8.ofNat d).toNat = d := by simp [UInt8.toNat_ofNat']; omega
      simp only [mark, sleb, this, total, wrap]
      by_cases h : d < 64 <;> simp [h, hd] <;> omega
    | cons e tail =>
      have := ih n (by simp) (fun x hx => small x (by simp [hx])) (by simpa using fits)
      have hb : (UInt8.ofNat (d+128)).toNat = d+128 := by simp [UInt8.toNat_ofNat']; omega
      rw [mark_cons, sleb, hb, ite_eq_right (by omega), ite_eq_right (by omega), this]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      have pos : 0 < 128^(e :: tail).length := Nat.pow_pos (by decide)
      have whole : total 128 (d :: e :: tail) = d + 128*total 128 (e :: tail) := rfl
      rw [List.length_cons (a := d), Nat.pow_succ, whole]
      have even : 128^(e :: tail).length % 2 = 0 := by rw [List.length_cons, Nat.pow_succ]; omega
      generalize 128^(e :: tail).length = m at pos even ⊢
      generalize total 128 (e :: tail) = t
      simp only [wrap, true_and]
      have : ((d + 128*t : Nat) : Int) % ((m*128 : Nat) : Int) = d + 128*((t : Int) % m) := by
        have := Int.emod_add_mul_ediv (t : Int) m
        have lo := Int.emod_nonneg (t : Int) (b := m) (by omega)
        have hi := Int.emod_lt_of_pos (t : Int) (b := m) (by omega)
        rw [show ((d + 128*t : Nat) : Int) = (d + 128*((t : Int) % m)) + ((m*128 : Nat) : Int)*((t : Int)/m) by
          push_cast; rw [Int.mul_assoc, Int.mul_left_comm]; omega]
        rw [Int.add_mul_emod_self_left]
        exact Int.emod_eq_of_lt (by omega) (by push_cast; omega)
      rw [this]
      have lo := Int.emod_nonneg (t : Int) (b := m) (by omega)
      have hi := Int.emod_lt_of_pos (t : Int) (b := m) (by omega)
      clear this
      generalize (t : Int) % m = q at lo hi ⊢
      push_cast
      split <;> split <;> omega

private theorem fixed_plain (ds : List Nat) (small : ∀ d ∈ ds, d < 256) :
    fixed ds.length (ds.map UInt8.ofNat) = some (total 256 ds, []) := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have : (UInt8.ofNat d).toNat = d := by simp [UInt8.toNat_ofNat']; have := small d (by simp); omega
    simp [fixed, ih fun x hx => small x (by simp [hx]), this, total]

/-- An engine reads the number of a filled field, modulo the width of its type. -/
theorem read_field {k : Nat} {r : Rule} {f : Format} {role : Role} (known : rule k = some r) (same : field? k = some (f, role)) (v : Int) :
    f.read (r.field.encode v) = some ((v % 2^f.bits).toNat, []) := by
  have pads := wrap_number r.field v
  have cong := number_congr r.field v
  have range := number_range r.field v
  unfold Field.encode
  simp only []
  generalize hn : r.field.number v = n at pads cong range ⊢
  have len := digits_length r.field.base r.field.width (n % (r.field.base^r.field.width : Nat)).toNat
  have tot := total_digits r.field.base r.field.width (n % (r.field.base^r.field.width : Nat)).toNat
  have small := digits_below (b := r.field.base) (by unfold Field.base; split <;> decide) r.field.width
    (n % (r.field.base^r.field.width : Nat)).toNat
  generalize digits r.field.base r.field.width (n % (r.field.base^r.field.width : Nat)).toNat = ds at len tot small ⊢
  have some_ : ds ≠ [] := by
    rintro rfl
    rcases r with ⟨_, ⟨_ | _, _ | _, _⟩, _, _, _⟩ <;> cases len
  rw [← tot, ← len] at pads
  unfold rule at known
  unfold field? at same
  split at known <;> cases known <;> cases same
  all_goals
    simp only [uleb32, sleb32, uleb64, sleb64, u32, s32, u64, s64, Field.width, Field.base, Field.bits, ite_true, ite_false,
      Bool.false_eq_true, Format.read] at pads cong range len tot small ⊢
    first
    | rw [show (32+6)/7 = 5 from rfl]
    | rw [show (64+6)/7 = 10 from rfl]
    | skip
    first
    | rw [uleb_mark _ ds some_ small (by omega)]
    | rw [sleb_mark _ ds some_ small (by omega)]
    | (have := fixed_plain ds small; rw [len] at this; simp only [Nat.reduceDiv]; rw [this])
    rw [len] at pads
    simp only [wrap, Bool.false_eq_true, false_and, true_and, ite_false, Option.bind_some] at pads ⊢
  all_goals
    try rw [len]
    clear hn small some_ len
    try clear this
    generalize total _ ds = t at pads tot ⊢
    first
    | (have e : t = (v % 2^32).toNat := by omega
       subst e
       first | rfl | rw [ite_eq_left (by omega)])
    | (have e : t = (v % 2^64).toNat := by omega
       subst e
       first | rfl | rw [ite_eq_left (by omega)])
    | (rw [pads, ite_eq_left (by omega)]
       refine congrArg some (Prod.ext ?_ rfl)
       show Int.toNat _ = Int.toNat _
       congr 1)

/-- With all of its reserved bytes, the number of a type has room for a sign. So it reads the same after the start of a block. -/
theorem type_signed (v : Int) : sleb 5 (uleb32.encode v) = some (((v % 2^32).toNat : Int), []) := by
  have number : uleb32.number v = v % 2^32 := by
    simp [Field.number, uleb32, wrap, Field.bits]
  have lo := Int.emod_nonneg v (b := 2^32) (by decide)
  have hi := Int.emod_lt_of_pos v (b := 2^32) (by decide)
  have five : uleb32.width = 5 := rfl
  have base : uleb32.base = 128 := rfl
  unfold Field.encode
  rw [number, five, base]
  generalize v % 2^32 = n at lo hi ⊢
  have len := digits_length 128 5 (n % (128^5 : Nat)).toNat
  have tot := total_digits 128 5 (n % (128^5 : Nat)).toNat
  have small := digits_below (b := 128) (by decide) 5 (n % (128^5 : Nat)).toNat
  generalize digits 128 5 (n % (128^5 : Nat)).toNat = ds at len tot small ⊢
  show sleb 5 (mark ds) = _
  rw [sleb_mark 5 ds (by rintro rfl; cases len) small (by omega), len]
  have t : (total 128 ds : Int) = n := by omega
  simp only [wrap, true_and, t]
  have : n % ((128^5 : Nat) : Int) = n := Int.emod_eq_of_lt lo (by omega)
  rw [this, ite_eq_right (by omega), Int.toNat_of_nonneg lo]

/-- Everything before a position keeps its bytes. -/
private theorem put_take (b new : Bytes) {p q : Nat} (h : p ≤ q) (fits : q ≤ b.length) : (put b q new).take p = b.take p := by
  unfold put
  rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left h]

private theorem put_drop (b new : Bytes) {q : Nat} (fits : q+new.length ≤ b.length) :
    (put b q new).drop (q+new.length) = b.drop (q+new.length) := by
  unfold put
  rw [List.drop_append_of_le_length (by simp; omega)]
  simp [List.drop_eq_nil_of_le, Nat.min_eq_left (show q ≤ b.length by omega)]

theorem put_length (b new : Bytes) {q : Nat} (fits : q+new.length ≤ b.length) : (put b q new).length = b.length := by
  simp [put]; omega

/-- Fields only depend on the bytes from their start on. -/
private theorem Whole.congr {b b' : Bytes} {p : Nat} {fs : List Fixup} (h : Whole b p fs) (len : b'.length = b.length)
    (same : b'.drop p = b.drop p) : Whole b' p fs := by
  induction fs generalizing p with
  | nil => trivial
  | cons fx rest ih =>
    obtain ⟨r, f, role, was, known, form, le, room, old, more⟩ := h
    have drop : ∀ q, p ≤ q → b'.drop q = b.drop q := by
      intro q hq
      have := congrArg (List.drop (q-p)) same
      simpa [List.drop_drop, Nat.add_sub_cancel' hq] using this
    exact ⟨r, f, role, was, known, form, le, by omega, by rw [drop _ le]; exact old, ih more (drop _ (by omega))⟩

/-- The value that a reader finds in a field, once `v` is stored there. -/
def stored (fx : Fixup) (v : Int) : Nat :=
  match field? fx.kind with
  | some (f, _) => (v % 2^f.bits).toNat
  | none => 0

theorem put_same (code : Bool) {b : Bytes} {p : Nat} {l : List (Fixup × Int)} (h : Whole b p (l.map (·.1))) (start : p ≤ b.length) :
    (putAll b l).length = b.length ∧ (putAll b l).take p = b.take p ∧
      Same code p (b.drop p) (l.map (·.1)) ((putAll b l).drop p) (l.map fun x => (x.1, stored x.1 x.2)) := by
  induction l generalizing b p with
  | nil => exact ⟨rfl, rfl, .rest⟩
  | cons x rest ih =>
    obtain ⟨fx, v⟩ := x
    obtain ⟨r, f, role, was, known, form, le, room, old, more⟩ := h
    simp only [] at known form le room old more
    have wide := encode_length r.field v
    have fits : fx.offset+(r.field.encode v).length ≤ b.length := by omega
    have run : putAll b ((fx, v) :: rest) = putAll (put b fx.offset (r.field.encode v)) rest := by simp [putAll, known]
    have len := put_length b (r.field.encode v) fits
    have drop := put_drop b (r.field.encode v) fits
    rw [wide] at drop
    obtain ⟨len', take, same⟩ := ih (more.congr len drop) (by omega)
    rw [run]
    generalize putAll (put b fx.offset (r.field.encode v)) rest = out at len' take same ⊢
    refine ⟨len'.trans len, ?_, ?_⟩
    · have := congrArg (List.take p) take
      rw [List.take_take, List.take_take, Nat.min_eq_left (by omega), put_take _ _ le (by omega)] at this
      exact this
    · rw [drop] at same
      have split : ∀ (c : Bytes) (w : Nat), c.drop p = (c.drop p).take (fx.offset-p) ++ (c.drop fx.offset).take w ++ c.drop (fx.offset+w) := by
        intro c w
        have one := List.take_append_drop (fx.offset-p) (c.drop p)
        have two := List.take_append_drop w (c.drop fx.offset)
        rw [List.drop_drop, Nat.add_sub_cancel' le] at one
        rw [List.drop_drop] at two
        rw [List.append_assoc, two, one]
      have before := split b r.field.width
      have cut : ∀ c : Bytes, c.take (fx.offset+r.field.width) = c.take fx.offset ++ (c.drop fx.offset).take r.field.width :=
        fun c => by rw [List.take_add]
      have filled : (put b fx.offset (r.field.encode v)).take (fx.offset+r.field.width) = b.take fx.offset ++ r.field.encode v := by
        unfold put
        rw [List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega)]
      rw [cut out, filled] at take
      obtain ⟨gap, new⟩ := List.append_inj take (by simp; omega)
      have after := split out r.field.width
      rw [new, show (out.drop p).take (fx.offset-p) = (b.drop p).take (fx.offset-p) by
        rw [List.take_drop, List.take_drop, Nat.add_sub_cancel' le, gap]] at after
      rw [before, after]
      have value : stored fx v = (v % 2^f.bits).toNat := by simp [stored, form]
      simp only [List.map_cons, value]
      refine .field (f := f) (was := was) ?_ (by simp [form]) old (read_field known form v) ?_ ?_
      · simp; omega
      · intro six _
        rw [six] at known form
        cases known
        cases form
        exact type_signed v
      · have : ((b.drop fx.offset).take r.field.width).length = r.field.width := by simp; omega
        rw [this]
        exact same

end WasmLink.Meaning
