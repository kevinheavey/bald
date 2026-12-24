import PeRelocArm

/-! What the reference's rules store, as the numbers that the Rust code
computes. -/
open PeLink.Reloc PeField PeRelocArm
namespace PeRelocRule

/-- The new contents of the field, or nothing if the rule is refused. -/
def new (u : Rule) (p : Place) (t : Target) (w : Nat) : Option Nat := (u.apply p t 0 w).toOption

theorem require_option {α} (c : Bool) (e : String) (f : Unit → CoreLink.Result α) :
    (CoreLink.require c e >>= f).toOption = if c = true then (f ()).toOption else none := by
  by_cases h : c = true <;> simp [CoreLink.require,h] <;> rfl

/-- A rule without the MOVZ replacement. -/
theorem plain (u : Rule) (p : Place) (t : Target) (w : Nat) (h : u.field ≠ .adr ∨ t.absolute = false) :
    new u p t w = (u.formula.compute p t (u.field.read w)).toOption.bind fun v => (u.field.write w v).toOption := by
  have none : u.constant p t 0 w = none := by
    rw [Rule.constant]
    exact ite_eq_right (fun ⟨a,b,_⟩ => h.elim (fun h => h a) (fun h => by simp [h] at b))
  simp only [new,Rule.apply,Rule.value,Int.add_zero,none]
  cases u.formula.compute p t (u.field.read w) with
  | error e => rfl
  | ok v =>
    change Except.toOption (match u.field.write w v with | .ok out => .ok out | .error e => _) = (u.field.write w v).toOption
    cases u.field.write w v <;> rfl

theorem bytes (f : Formula) (n : Nat) (fit : Fit) (p : Place) (t : Target) (w : Nat) :
    new ⟨f,.bytes n fit⟩ p t w = (f.compute p t (extend (8*n) w)).toOption.bind (fitted fit (8*n)) := by
  rw [plain _ _ _ _ (.inl (by simp))]
  congr 1; funext v
  rw [Field.write,require_option]; rfl

theorem adr_write (w : Nat) (v : Int) : (Field.adr.write w v).toOption =
    if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v) else none := by
  rw [Field.write,require_option]; simp only [decide_eq_true_eq]; rfl

theorem add_write (w : Nat) (v : Int) : (Field.add.write w v).toOption =
    if 0 ≤ v ∧ v < 4096 then some (insert w 10 12 v.toNat) else none := by
  rw [Field.write,require_option]; simp only [decide_eq_true_eq]; rfl

theorem branch_write (w l n : Nat) (v : Int) : (branch w l n v).toOption =
    if v % 4 = 0 ∧ -(2 ^ (n + 1) : Nat) ≤ v ∧ v < (2 ^ (n + 1) : Nat) then some (insert w l n (low n (v / 4))) else none := by
  rw [branch,require_option,require_option]; simp only [decide_eq_true_eq,ite_and]; rfl

/-- ADD takes the low 12 bits of a sum. -/
theorem add_low (w : Nat) (v : Int) (o : Nat) (h : (v - o) % 4096 = 0) :
    (Field.add.write w ((v + bits w 10 12) % 4096)).toOption = some (insert w 10 12 ((o + bits w 10 12) % 4096)) := by
  rw [add_write,ite_eq_left (by omega)]
  congr 2; omega

/-- A load or store takes them in units of its size. -/
theorem access_low (w : Nat) (v : Int) (o : Nat) (h : (v - o) % 4096 = 0) :
    (Field.access.write w ((v + Field.access.read w) % 4096)).toOption = if o % 2 ^ scale w = 0 then
      some (insert w 10 12 ((o % 4096 / 2 ^ scale w + bits w 10 12) % 2 ^ (12 - scale w))) else none := by
  have small : scale w ≤ 7 := by
    have : bits w 30 2 < 2 ^ 2 := Nat.mod_lt _ (by decide)
    rw [scale]; split <;> omega
  rw [Field.write,require_option,require_option,Field.read]
  generalize scale w = s at small ⊢
  generalize bits w 10 12 = i
  simp only [decide_eq_true_eq]
  rw [ite_eq_left (by omega)]
  interval_cases s <;> norm_num
  · rw [ite_eq_left (Nat.mod_one _)]
    change some _ = _
    congr 2; omega
  all_goals
    (split <;> split
     · change some _ = _
       congr 2; omega
     · omega
     · omega
     · rfl)

theorem adr_moving (f : Formula) (p : Place) (t : Target) (w : Nat) (h : t.absolute = false) :
    new ⟨f,.adr⟩ p t w = (f.compute p t (extend 21 (bits w 5 19 * 4 + bits w 29 2))).toOption.bind fun v =>
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v) else none := by
  rw [plain _ _ _ _ (.inr h)]
  congr 1; funext v
  exact adr_write w v

/-- ADR (`s` 0) and ADRP (`s` 12) to an absolute value. -/
theorem adr_fixed (s : Nat) (f : Formula) (p : Place) (t : Target) (w : Nat) (h : t.absolute = true)
    (is : (f = .relative 0 ∧ s = 0) ∨ (f = .page ∧ s = 12)) (whole_base : p.base % 4096 = 0) :
    new ⟨f,.adr⟩ p t w =
      let v := units s (t.rva + p.base) (p.base + p.field : Nat) w
      let c := whole s (t.rva + p.base) w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v)
      else if 0 ≤ c ∧ c < 65536 then some (movz w c.toNat) else none := by
  generalize ha : extend 21 (bits w 5 19 * 4 + bits w 29 2) = a
  have value : f.compute p t a = .ok (units s (t.rva + p.base) (p.base + p.field : Nat) w) := by
    rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [Formula.compute,units,ha] <;> congr 1 <;> norm_num <;> omega
  have constant : Rule.constant ⟨f,.adr⟩ p t 0 w =
      let c := whole s (t.rva + p.base) w
      if 0 ≤ c ∧ c < 65536 then some (movz w c.toNat) else none := by
    have e : (if f = .page then (p.base + t.rva + (a + 0)) / 4096 * 4096 else p.base + t.rva + (a + 0)) =
        whole s (t.rva + p.base) w := by
      rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rw [whole,ha] <;> norm_num <;> omega
    simp only [Rule.constant,Field.read,ha,h,true_and]
    rw [e]
  simp only [new,Rule.apply,Rule.value,Field.read,Int.add_zero,ha,constant]
  rw [value]
  change Except.toOption (match Field.adr.write w _ with | .ok out => .ok out | .error e => _) = _
  have out := adr_write w (units s (t.rva + p.base) (p.base + p.field : Nat) w)
  cases r : Field.adr.write w (units s (t.rva + p.base) (p.base + p.field : Nat) w) with
  | ok v =>
    rw [r] at out
    simp only [Except.toOption] at out ⊢
    by_cases fits : -2 ^ 20 ≤ units s (t.rva + p.base) (p.base + p.field : Nat) w ∧ units s (t.rva + p.base) (p.base + p.field : Nat) w < 2 ^ 20
    · rw [ite_eq_left fits] at out ⊢; exact out
    · rw [ite_eq_right fits] at out; cases out
  | error e =>
    rw [r] at out
    by_cases fits : -2 ^ 20 ≤ units s (t.rva + p.base) (p.base + p.field : Nat) w ∧ units s (t.rva + p.base) (p.base + p.field : Nat) w < 2 ^ 20
    · rw [ite_eq_left fits] at out; cases out
    · simp only [fits,ite_false]
      split <;> rfl

/-- A distance modulo 2^64 that fits a branch is the distance. -/
theorem reach (w l n : Nat) (hn : n ≤ 26) (v d : Int) (e : d = Int.bmod v (2 ^ 64)) (near : -2 ^ 64 + 2 ^ 40 < v ∧ v < 2 ^ 64 - 2 ^ 40) :
    (branch w l n v).toOption = if d % 4 = 0 ∧ -(2 ^ (n + 1) : Nat) ≤ d ∧ d < (2 ^ (n + 1) : Nat) then
      some (insert w l n (low n (d / 4))) else none := by
  rw [branch_write]
  have small : (2 ^ (n + 1) : Nat) ≤ 2 ^ 27 := Nat.pow_le_pow_right (by decide) (by omega)
  generalize 2 ^ (n + 1) = m at small ⊢
  have cases : d = v ∨ (d = v + 2 ^ 64 ∧ v < -2 ^ 40) ∨ (d = v - 2 ^ 64 ∧ 2 ^ 40 < v) := by
    rw [e,Int.bmod_def]; norm_num; split <;> omega
  rcases cases with h | ⟨h,far⟩ | ⟨h,far⟩
  · rw [h]
  all_goals rw [ite_eq_right (by omega),ite_eq_right (by omega)]

end PeRelocRule
