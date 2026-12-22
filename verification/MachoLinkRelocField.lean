import MachoLinkInput

/-! The fields that Mach-O relocations fill in: how each one stores a
value, and which address the stored bits then denote. `Form.write` is for
the linker and `Form.read` for anyone looking at the finished bytes. The
theorems at the end say that reading gives back what was meant, and that
the rest of an instruction is unchanged. -/
namespace MachoLink.Reloc
open CoreLink

/-- Replace the `w` bits of an instruction that start at bit `lo`. -/
def insert (old : BitVec 32) (lo : Nat) {w : Nat} (v : BitVec w) : BitVec 32 :=
  (old &&& ~~~((BitVec.allOnes w).setWidth 32 <<< lo)) ||| (v.setWidth 32 <<< lo)

inductive Form where
  /-- A little-endian number of this many bytes. -/
  | number (width : Nat)
  /-- Four signed bytes, counted from this far past the field's start. -/
  | relative (past : Nat)
  /-- The 26-bit word distance of an arm64 `b` or `bl`. -/
  | branch
  /-- The 21-bit page distance of an arm64 `adrp`. -/
  | page
  /-- The low 12 bits of an address in an arm64 `add`, load or store. -/
  | low
  deriving DecidableEq, Repr, Inhabited

/-- Bytes that the field occupies. -/
def Form.width : Form → Nat
  | .number w => w
  | _ => 4

def pageOf (a : Int) : Int := a - a % 4096

/-- log2 of the unit that the 12-bit immediate counts. Loads and stores
count their access size and `add` counts bytes. -/
def scale (i : BitVec 32) : Option Nat :=
  if i &&& 0x1fc00000 = 0x11000000 then some 0            -- add, sub
  else if i &&& 0x3b000000 = 0x39000000 then
    let size := (i >>> 30).toNat
    if i &&& 0x04800000 = 0x04800000 then                 -- 128-bit
      if size = 0 then some 4 else none
    else some size
  else none

def isBranch (i : BitVec 32) : Bool := i &&& 0x7c000000 == 0x14000000
def isAdrp (i : BitVec 32) : Bool := i &&& 0x9f000000 == 0x90000000

def fits (bits : Nat) (v : Int) : Bool := decide (-(2^(bits-1) : Int) ≤ v ∧ v < 2^(bits-1))

/-- Four-byte numbers hold an unsigned address or a negative constant. -/
def numberFits (width : Nat) (v : Int) : Bool :=
  width == 8 || (width == 4 && decide (-(2^31 : Int) ≤ v ∧ v < 2^32))

/-- The new contents of a field at address `at_` that held `old` and
should refer to `target`. -/
def Form.write (f : Form) (old : Nat) (at_ target : Int) : Result Nat := do
  let i := BitVec.ofNat 32 old
  match f with
  | .number w =>
      require (numberFits w target) s!"{target} does not fit a {w}-byte field"
      return (BitVec.ofInt (8*w) target).toNat
  | .relative past =>
      let d := target-(at_+past)
      require (fits 32 d) "PC-relative target is out of range"
      return (BitVec.ofInt 32 d).toNat
  | .branch =>
      let d := target-at_
      require (isBranch i) "BRANCH26 is not on a B or BL instruction"
      require (d % 4 == 0) "branch target is not a multiple of four bytes away"
      require (fits 26 (d/4)) "branch target is out of range"
      return (insert i 0 (BitVec.ofInt 26 (d/4))).toNat
  | .page =>
      let d := (pageOf target-pageOf at_)/4096
      require (isAdrp i) "page relocation is not on an ADRP instruction"
      require (fits 21 d) "ADRP target is out of range"
      let v := BitVec.ofInt 21 d
      return (insert (insert i 29 (v.extractLsb' 0 2)) 5 (v.extractLsb' 2 19)).toNat
  | .low =>
      let some s := scale i | throw "page offset is not on an ADD, load or store"
      let v := target % 4096
      require (v % (2^s : Nat) == 0) s!"target of a {2^s}-byte access is not aligned"
      return (insert i 10 (BitVec.ofInt 12 (v/(2^s : Nat)))).toNat

/-- The address that a finished field at `at_` denotes. An `adrp` denotes
a page, and `low` the position in it. Numbers are read as signed. -/
def Form.read (f : Form) (word : Nat) (at_ : Int) : Option Int :=
  let i := BitVec.ofNat 32 word
  match f with
  | .number w => some (BitVec.ofNat (8*w) word).toInt
  | .relative past => some (at_+past+(BitVec.ofNat 32 word).toInt)
  | .branch => some (at_+4*(i.extractLsb' 0 26).toInt)
  | .page => some (pageOf at_+4096*(i.extractLsb' 5 19 ++ i.extractLsb' 29 2 : BitVec 21).toInt)
  | .low => (scale i).map fun s => (i.extractLsb' 10 12).toNat*2^s

/-- What a reader of the field must find for it to mean `target`. -/
def Form.expects (f : Form) (target : Int) : Int :=
  match f with
  | .number w => (BitVec.ofInt (8*w) target).toInt
  | .page => pageOf target
  | .low => target % 4096
  | _ => target

/-! ### Proofs -/

theorem insert_get (old : BitVec 32) (lo : Nat) {w : Nat} (v : BitVec w) (n : Nat) (h : n < 32) :
    (insert old lo v).getLsbD n =
      if lo ≤ n ∧ n < lo+w then v.getLsbD (n-lo) else old.getLsbD n := by
  unfold insert
  simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth,BitVec.getLsbD_allOnes]
  by_cases a : lo ≤ n
  · by_cases b : n < lo+w
    · have c : ¬ n < lo := by omega
      have d : n-lo < w := by omega
      have e : n-lo < 32 := by omega
      simp [a,b,c,d,e,h]
    · have c : ¬ n < lo := by omega
      have d : ¬ n-lo < w := by omega
      have g : v.getLsbD (n-lo) = false := BitVec.getLsbD_of_ge _ _ (by omega)
      simp [b,c,d,g,h]
  · have c : n < lo := by omega
    simp [a,c,h]

/-- The inserted bits can be read back. -/
theorem insert_same (old : BitVec 32) (lo : Nat) {w : Nat} (v : BitVec w) (h : lo+w ≤ 32) :
    (insert old lo v).extractLsb' lo w = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [BitVec.getLsbD_extractLsb',insert_get _ _ _ _ (by omega)]
  simp [hn]

/-- Bits outside the field keep their value. -/
theorem insert_other (old : BitVec 32) (lo : Nat) {w : Nat} (v : BitVec w) (a n : Nat)
    (h : a+n ≤ 32) (apart : a+n ≤ lo ∨ lo+w ≤ a) :
    (insert old lo v).extractLsb' a n = old.extractLsb' a n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_extractLsb',insert_get _ _ _ _ (by omega)]
  have : ¬ (lo ≤ a+i ∧ a+i < lo+w) := by omega
  simp [this]

theorem ofNat_toNat {n : Nat} (v : BitVec n) : BitVec.ofNat n v.toNat = v := by simp

theorem fits_exact {n : Nat} {v : Int} (pos : 0 < n) (h : fits n v = true) :
    (BitVec.ofInt n v).toInt = v := by
  simp only [fits,decide_eq_true_eq] at h
  exact BitVec.toInt_ofInt_eq_self pos h.1 h.2

/-- Changing the immediate leaves the instruction's kind alone, so a
reader still sees the same access size. -/
theorem scale_insert (i : BitVec 32) (v : BitVec 12) : scale (insert i 10 v) = scale i := by
  have mask (m : BitVec 32) (h : ∀ n, 10 ≤ n → n < 22 → m.getLsbD n = false) :
      insert i 10 v &&& m = i &&& m := by
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    rw [BitVec.getLsbD_and,BitVec.getLsbD_and,insert_get _ _ _ _ hn]
    split
    · rename_i k
      simp [h n k.1 k.2]
    · rfl
  have top : insert i 10 v >>> 30 = i >>> 30 := by
    apply BitVec.eq_of_getLsbD_eq
    intro n hn
    rw [BitVec.getLsbD_ushiftRight,BitVec.getLsbD_ushiftRight]
    by_cases k : 30+n < 32
    · rw [insert_get _ _ _ _ k,ite_eq_right (by omega)]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega),BitVec.getLsbD_of_ge _ _ (by omega)]
  have clear (m : BitVec 32) (h : (List.range' 10 12).all (fun n => !m.getLsbD n) = true) :
      ∀ n, 10 ≤ n → n < 22 → m.getLsbD n = false := by
    intro n a b
    have := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨a,by omega⟩)
    simpa using this
  unfold scale
  rw [mask 0x1fc00000 (clear _ (by decide)),mask 0x3b000000 (clear _ (by decide)),
    mask 0x04800000 (clear _ (by decide)),top]

theorem pageOf_divides (a b : Int) : 4096 * ((pageOf a-pageOf b)/4096) = pageOf a-pageOf b := by
  unfold pageOf
  omega

theorem require_then {c : Bool} {reason : String} {next : Result α} {x : α}
    (h : (do require c reason; next) = .ok x) : c = true ∧ next = .ok x := by
  cases c with
  | false => cases h
  | true => exact ⟨rfl,h⟩

theorem halves (v : BitVec 21) : (v.extractLsb' 2 19 ++ v.extractLsb' 0 2 : BitVec 21) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [BitVec.getLsbD_append]
  split
  · rename_i k
    simp [k]
  · rename_i k
    rw [BitVec.getLsbD_extractLsb']
    have e : 2+(n-2) = n := by omega
    have g : n-2 < 19 := by omega
    simp [e,g]

/-- Whatever `write` accepts reads back as the target it was given. -/
theorem Form.read_write {f : Form} {old new : Nat} {at_ target : Int}
    (h : f.write old at_ target = .ok new) : f.read new at_ = some (f.expects target) := by
  cases f with
  | number w =>
    obtain ⟨_,h⟩ := require_then h
    cases h
    simp only [Form.read,Form.expects,ofNat_toNat]
  | relative past =>
    obtain ⟨k,h⟩ := require_then h
    cases h
    simp only [Form.read,Form.expects,ofNat_toNat]
    rw [fits_exact (by decide) k]
    congr 1; omega
  | branch =>
    obtain ⟨_,h⟩ := require_then h
    obtain ⟨b,h⟩ := require_then h
    obtain ⟨c,h⟩ := require_then h
    cases h
    simp only [Form.read,Form.expects,ofNat_toNat]
    rw [insert_same (w := 26) _ 0 _ (by decide),fits_exact (by decide) c]
    have := beq_iff_eq.mp b
    congr 1; omega
  | page =>
    obtain ⟨_,h⟩ := require_then h
    obtain ⟨c,h⟩ := require_then h
    cases h
    simp only [Form.read,Form.expects,ofNat_toNat]
    rw [insert_same (w := 19) _ 5 _ (by decide),
      insert_other (w := 19) _ 5 _ 29 2 (by decide) (by decide),
      insert_same (w := 2) _ 29 _ (by decide),halves,fits_exact (by decide) c,pageOf_divides]
    congr 1; omega
  | low =>
    dsimp only [Form.write] at h
    cases a : scale (BitVec.ofNat 32 old) with
    | none => rw [a] at h; cases h
    | some s =>
      rw [a] at h
      obtain ⟨b,h⟩ := require_then h
      cases h
      simp only [Form.read,Form.expects,ofNat_toNat,scale_insert,a,Option.map_some]
      rw [insert_same (w := 12) _ 10 _ (by decide)]
      congr 1
      have b := beq_iff_eq.mp b
      have lo : 0 ≤ target % 4096 := Int.emod_nonneg _ (by decide)
      have hi : target % 4096 < 4096 := Int.emod_lt_of_pos _ (by decide)
      generalize target % 4096 = v at *
      have part : ((2^s : Nat) : Int) * (v/((2^s : Nat) : Int)) = v :=
        Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero b)
      have qlo : 0 ≤ v/((2^s : Nat) : Int) := Int.ediv_nonneg lo (by omega)
      have qhi : v/((2^s : Nat) : Int) ≤ v := Int.ediv_le_self _ lo
      rw [BitVec.toNat_ofInt,Int.emod_eq_of_lt qlo (by omega),Int.toNat_of_nonneg qlo,Int.mul_comm]
      simpa using part

/-- An `adrp` and the instruction that completes it name the target
together, wherever each of them is. -/
theorem page_low (target : Int) : Form.page.expects target + Form.low.expects target = target := by
  simp only [Form.expects,pageOf]
  omega

end MachoLink.Reloc
