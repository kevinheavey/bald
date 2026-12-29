import WasmLinkReloc

/-! Fields hold what they are meant to: reading an encoded field gives back
the number, and the range checks say when that is the number asked for. -/
namespace WasmLink
open CoreLink

theorem digits_length (b n v : Nat) : (digits b n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digits,ih]

theorem digits_below {b : Nat} (h : 0 < b) (n v : Nat) : ∀ d ∈ digits b n v, d < b := by
  induction n generalizing v with
  | zero => simp [digits]
  | succ n ih =>
    intro d hd
    simp only [digits,List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact Nat.mod_lt _ h
    · exact ih _ _ hd

theorem total_digits (b n v : Nat) : total b (digits b n v) = v % b^n := by
  induction n generalizing v with
  | zero => simp [digits,total,Nat.mod_one]
  | succ n ih => rw [digits,total,ih,Nat.pow_succ',Nat.mod_mul]

theorem mark_length (ds : List Nat) : (mark ds).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons d rest ih => cases rest <;> simp_all [mark]

theorem unmark_mark (ds : List Nat) (some_ : ds ≠ []) (small : ∀ d ∈ ds, d < 128) :
    unmark (mark ds) = some ds := by
  induction ds with
  | nil => contradiction
  | cons d rest ih =>
    have hd : d < 128 := small d (by simp)
    cases rest with
    | nil =>
      have : (UInt8.ofNat d).toNat = d := by simp [UInt8.toNat_ofNat']; omega
      simp [mark,unmark,this,hd]
    | cons e tail =>
      have hr := ih (by simp) (fun x hx => small x (by simp [hx]))
      have hb : (d+128) % 256 = d+128 := by omega
      have ne : mark (e :: tail) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp [mark_length] at this
      rw [mark]
      · cases hm : mark (e :: tail) with
        | nil => exact absurd hm ne
        | cons x xs =>
          rw [hm] at hr
          simp [unmark,hb,hr]
      · simp

theorem plain_bytes (ds : List Nat) (small : ∀ d ∈ ds, d < 256) :
    (ds.map UInt8.ofNat).map UInt8.toNat = ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have := small d (by simp)
    have hd : (UInt8.ofNat d).toNat = d := by simp [UInt8.toNat_ofNat']; omega
    simp only [List.map_cons,hd]
    rw [ih fun x hx => small x (by simp [hx])]

/-- The stored number differs from the one asked for by a multiple of the
field's modulus. -/
theorem number_congr (f : Field) (v : Int) :
    f.number v % (2^f.bits : Nat) = v % (2^f.bits : Nat) := by
  rcases f with ⟨_, _ | _, _ | _⟩ <;>
    simp only [Field.number,wrap,Field.bits] <;> split <;> omega

/-- The stored number fits the type that the field declares. -/
theorem number_range (f : Field) (v : Int) :
    (if f.signed then -(2^(f.bits-1)) else 0) ≤ f.number v ∧
      f.number v < (if f.signed then 2^(f.bits-1) else 2^f.bits) := by
  rcases f with ⟨_, _ | _, _ | _⟩ <;>
    simp only [Field.number,wrap,Field.bits] <;> simp <;> omega

/-- Storing loses nothing for any number of the field's type. -/
theorem number_exact (f : Field) (v : Int)
    (low : (if f.signed then -(2^(f.bits-1)) else 0) ≤ v)
    (high : v < (if f.signed then 2^(f.bits-1) else 2^f.bits)) : f.number v = v := by
  rcases f with ⟨_, _ | _, _ | _⟩ <;>
    simp [Field.number,wrap,Field.bits] at low high ⊢ <;> omega

theorem number_idem (f : Field) (v : Int) : f.number (f.number v) = f.number v :=
  number_exact f _ (number_range f v).1 (number_range f v).2

/-- Sign extension undoes the reduction to the padded width. -/
theorem wrap_number (f : Field) (v : Int) :
    wrap f.signed (f.base^f.width)
      ((f.number v % (f.base^f.width : Nat)).toNat % f.base^f.width : Nat) = f.number v := by
  have h := number_range f v
  generalize f.number v = n at h ⊢
  rcases f with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [wrap,Field.bits,Field.base,Field.width] at h ⊢ <;> omega

theorem encode_length (f : Field) (v : Int) : (f.encode v).length = f.width := by
  unfold Field.encode
  dsimp only
  split <;> simp [mark_length,digits_length]

/-- Reading a finished field gives the stored number. -/
theorem read_encode (f : Field) (v : Int) : f.read (f.encode v) = some (f.number v) := by
  have len := encode_length f v
  have key := wrap_number f v
  unfold Field.read
  rw [len]
  simp only [Nat.lt_irrefl,ne_eq,not_true_eq_false,and_false,or_self,gt_iff_lt,ite_false]
  have bytes : (if f.leb then unmark (f.encode v) else some ((f.encode v).map UInt8.toNat)) =
      some (digits f.base f.width (f.number v % (f.base^f.width : Nat)).toNat) := by
    unfold Field.encode
    dsimp only
    cases h : f.leb with
    | true =>
      simp only [ite_true]
      apply unmark_mark
      · intro e
        have := congrArg List.length e
        rw [digits_length] at this
        rcases f with ⟨_ | _, _ | _, _⟩ <;> simp [Field.width] at this
      · have := digits_below (b := f.base) (by unfold Field.base; split <;> decide) f.width
          (f.number v % (f.base^f.width : Nat)).toNat
        simpa [Field.base,h] using this
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      rw [plain_bytes]
      have := digits_below (b := f.base) (by unfold Field.base; split <;> decide) f.width
        (f.number v % (f.base^f.width : Nat)).toNat
      simpa [Field.base,h] using this
  rw [bytes]
  simp only [digits_length,total_digits,key,number_idem,ite_true]

/-- Type indices are also read as signed numbers, in block types and heap
types. The padded form means the same index both ways. -/
theorem index_signed (v : Nat) (h : v < 2^32) :
    wrap true (128^5) (total 128 (digits 128 5 v)) = v := by
  rw [total_digits]
  simp [wrap]
  omega

theorem uleb_digits (v : Nat) (h : v < 2^32) :
    uleb32.encode v = mark (digits 128 5 v) := by
  have e : uleb32.number v = v :=
    number_exact uleb32 v (by simp [uleb32]) (by simp [uleb32,Field.bits]; omega)
  have : ((v : Int) % ((128^5 : Nat) : Int)).toNat = v := by omega
  unfold Field.encode
  rw [e]
  show mark (digits 128 5 ((v : Int) % ((128^5 : Nat) : Int)).toNat) = _
  rw [this]

/-! ## Ranges -/

theorem fits_exact {r : Rule} {memory64 : Bool} {v : Int} (kind : r.fit = .exact)
    (h : r.fits memory64 v = true) : r.field.number v = v := by
  simpa [Rule.fits,kind] using h

/-- With 32-bit addresses, or a field as wide as an address, the program
finds the right pointer after its arithmetic wraps. -/
theorem fits_pointer {r : Rule} {memory64 : Bool} (v : Int)
    (wide : r.field.wide = true ∨ memory64 = false) :
    r.field.number v % (2^(if memory64 then 64 else 32) : Nat) =
      v % (2^(if memory64 then 64 else 32) : Nat) := by
  have h := number_congr r.field v
  rcases wide with w | w <;> cases memory64 <;> cases q : r.field.wide <;>
    simp_all [Field.bits] <;> omega

/-- A 32-bit field for a 64-bit address holds the address itself, or a
negative reading of one that needs all 32 bits. -/
theorem fits_narrow {r : Rule} {v : Int} (kind : r.fit = .pointer) (narrow : r.field.wide = false)
    (h : r.fits true v = true) :
    r.field.number v = v ∨ (r.field.signed = true ∧ r.field.number v + 2^32 = v) := by
  rcases r with ⟨_, ⟨_, wide, signed⟩, _, _, _⟩
  cases kind
  cases narrow
  cases signed <;> simp [Rule.fits,Field.number,wrap,Field.bits] at h ⊢ <;> omega

/-! ## Requests -/

/-- Where a stored number comes from. -/
def Request.Holds (q : Request) (r : Rule) (v : Int) : Prop :=
  rule q.kind = some r ∧ r.accepts q.target = true ∧ q.number r = some v ∧ q.fits r v = true

theorem settle_sound {q : Request} {r : Rule} {v : Int} (h : q.settle = .ok (r,v)) :
    q.Holds r v := by
  unfold Request.settle require at h
  unfold Request.Holds
  repeat' split at h
  all_goals simp_all [bind,Except.bind,pure,Except.pure,throw,throwThe,MonadExceptOf.throw]

/-- Fixed-address code that adds the base to the field of a missing weak
symbol gets a null pointer. -/
theorem absent_null (m : Meaning) :
    Value.slotFromBase.absent m false = some (0 - (m.tableBase : Int)) ∧
    Value.addressFromBase.absent m false = some (0 - (m.memoryBase : Int)) := by
  simp [Value.absent]

/-- A filled field takes up its reserved bytes, and an engine reads the
number of the type's formula from it. -/
theorem fill_sound {q : Request} {bytes : List UInt8} (h : q.fill = .ok bytes) :
    ∃ r v, q.Holds r v ∧ bytes.length = r.field.width ∧
      r.field.read bytes = some (r.field.number v) := by
  unfold Request.fill at h
  cases hs : q.settle with
  | error e => simp [hs,bind,Except.bind] at h
  | ok p =>
    obtain ⟨r,v⟩ := p
    simp [hs,bind,Except.bind,pure,Except.pure] at h
    subst h
    exact ⟨r,v,settle_sound hs,encode_length _ _,read_encode _ _⟩

/-- The same for bytes that another linker wrote. -/
theorem Request.check_sound {q : Request} {bytes : List UInt8} (h : q.check bytes = true) :
    ∃ r v, q.Holds r v ∧ r.field.read bytes = some (r.field.number v) := by
  unfold Request.check at h
  cases hs : q.settle with
  | error e => simp [hs] at h
  | ok p =>
    obtain ⟨r,v⟩ := p
    simp [hs] at h
    exact ⟨r,v,settle_sound hs,h⟩

theorem fill_checks {q : Request} {bytes : List UInt8} (h : q.fill = .ok bytes) :
    q.check bytes = true := by
  unfold Request.fill at h
  unfold Request.check
  cases hs : q.settle with
  | error e => simp [hs,bind,Except.bind] at h
  | ok p =>
    obtain ⟨r,v⟩ := p
    simp [hs,bind,Except.bind,pure,Except.pure] at h
    subst h
    simp [read_encode]

end WasmLink
