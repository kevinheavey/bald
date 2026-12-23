import PeRelocRule
import PeRelocData

/-! `apply` stores what the reference's rule for the relocation type says,
refuses what the reference refuses, and records the base relocation that
the field needs. -/
open Aeneas Aeneas.Std Result bald_pe_reloc_field bald_pe_reloc_field.bald_pe_output_field
open PeLink PeLink.Reloc PeField PeRelocArm PeRelocRule
namespace PeRelocApply
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

def place (i : RelocInput) : Place := {base := i.image_base.val, field := i.site_rva.val}

/-- An absolute symbol's value is a number in two's complement. It has no
section, though the caller may give it a number. -/
def target (i : RelocInput) : Target where
  rva := if i.target_absolute then extend 64 i.target_rva.val - i.image_base.val else i.target_rva.val
  absolute := i.target_absolute
  origin := if i.target_absolute then none else i.target_section_offset.map fun n => (i.target_rva.val : Int) - n.val
  number := i.target_section_number.map (·.val)

/-- The base relocation for a rule. -/
def movement (u : Rule) (i : RelocInput) : List (Std.U64 × Std.U16) :=
  match u.rebase (target i) with
  | .ok (some k) => [(i.site_rva,⟨BitVec.ofNat 16 k⟩)]
  | _ => []

/-- The result `r` and the contents that a relocation leaves. -/
def Follows (e : Entry) (i : RelocInput) (file after : Slice Std.U8) (moves moved : alloc.vec.Vec (Std.U64 × Std.U16))
    (r : core.result.Result Unit Failure) : Prop :=
  match e with
  | .none => r = .Ok () ∧ after = file ∧ moved = moves
  | .refused _ => (∃ e, r = .Err e) ∧ after = file ∧ moved = moves
  | .rule u => Edited file after i.field.val u.field.width r (new u (place i) (target i)) ∧ Moved moves moved r (movement u i)

def Does (run : Result (core.result.Result Unit Failure × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16)))
    (e : Entry) (i : RelocInput) (file : Slice Std.U8) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) : Prop :=
  ∃ r after moved, run = ok (r,after,moved) ∧ Follows e i file after moves moved r

/-- What a caller guarantees: a layout below 2^62 and sections below 4 GiB. -/
structure Laid (i : RelocInput) : Prop where
  base : i.image_base.val % 4096 = 0
  site : i.image_base.val + i.site_rva.val < 2 ^ 62
  target : i.target_absolute = false → i.target_rva.val < 2 ^ 62
  offset : ∀ n, i.target_section_offset = some n → n.val ≤ 4294967295

theorem edited {a b : Slice Std.U8} {p n r f g} (h : Edited a b p n r f) (e : ∀ w, f w = g w) : Edited a b p n r g :=
  funext e ▸ h

theorem low_extend (n w : Nat) (v : Int) : low n (extend n w + v) = low n (w + v) := by
  rw [low,low,extend]
  split
  · rfl
  · rw [show (w : Int) - (2 ^ n : Nat) + v = w + v + (2 ^ n : Nat) * (-1) by ring,Int.add_mul_emod_self_left]

theorem low_extend' (n w : Nat) (v : Int) : low n (v + extend n w) = low n (v + w) := by
  rw [Int.add_comm,low_extend,Int.add_comm]

theorem low_shift (n : Nat) (a b : Int) (h : ((2 ^ n : Nat) : Int) ∣ a - b) : low n a = low n b := by
  rw [low,low,Int.emod_emod_of_dvd _ (Int.dvd_refl _) |>.symm,(Int.emod_emod_of_dvd b (Int.dvd_refl _)).symm,
    Int.emod_emod_of_dvd _ (Int.dvd_refl _),Int.emod_emod_of_dvd _ (Int.dvd_refl _),Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)]

theorem fitted_wrap (n : Nat) (v : Int) : fitted .wrap n v = some (low n v) := by simp [fitted,Fit.holds]

/-- A function that leaves the base relocations alone. -/
theorem still {run : Result (core.result.Result Unit Failure × Slice Std.U8)} {u : Rule} {i file moves f n}
    (h : ∃ r after, run = ok (r,after) ∧ Edited file after i.field.val n r f) (width : u.field.width = n)
    (same : ∀ w, f w = new u (place i) (target i) w) (stay : movement u i = []) :
    Does (do let (r,after) ← run; ok (r,after,moves)) (.rule u) i file moves := by
  obtain ⟨r,after,is,e⟩ := h
  subst width
  exact ⟨r,after,moves,by rw [is]; simp only [bind_ok,bind_tc_ok,uncurry],edited e same,stay ▸ unmoved moves r⟩

/-- A relocation that is refused before it reads the field. -/
theorem none_at (a : Slice Std.U8) (p n : Nat) (e : Failure) (g : Nat → Option Nat) (h : ∀ w, g w = none) :
    Edited a a p n (.Err e) g := refused (fun _ => h _) rfl

/-! The numbers that 64-bit registers hold -/

theorem add_mod (x y : Std.U64) : (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  change (x.bv + y.bv).toNat = _
  rw [BitVec.toNat_add]; rfl

theorem sub_mod (x y : Std.U64) : ((core.num.U64.wrapping_sub x y).val : Int) = ((x.val : Int) - y.val) % 2 ^ 64 := by
  have hx : x.val < 2 ^ 64 := x.bv.isLt
  have hy : y.val < 2 ^ 64 := y.bv.isLt
  have e : (core.num.U64.wrapping_sub x y).val = (2 ^ 64 - y.val + x.val) % 2 ^ 64 := by
    change (x.bv - y.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  omega

theorem low_mod (n : Nat) (a b : Int) (h : ((2 ^ n : Nat) : Int) ∣ a - b) : low n a = low n b := low_shift n a b h

theorem signed (x : Std.U64) : extend 64 x.val = x.val ∨ extend 64 x.val = (x.val : Int) - 2 ^ 64 := by
  rw [extend]; split
  · exact .inl rfl
  · exact .inr rfl

section Data
variable (i : RelocInput)

theorem known {f : Formula} {n : Nat} {fit : Fit} {p : Place} {t : Target} {w : Nat} {v : Int}
    (h : f.compute p t (extend (8*n) w) = .ok v) : new ⟨f,.bytes n fit⟩ p t w = fitted fit (8*n) v := by
  rw [bytes,h]; rfl

theorem wrapped {f : Formula} {n : Nat} {p : Place} {t : Target} {w : Nat} {v u : Int}
    (h : f.compute p t (extend (8*n) w) = .ok (u + extend (8*n) w)) (e : ((2 ^ (8*n) : Nat) : Int) ∣ v - (w + u)) :
    some (low (8*n) v) = new ⟨f,.bytes n .wrap⟩ p t w := by
  rw [known h,fitted_wrap,low_extend',Int.add_comm u,low_shift _ _ _ e]

theorem number_rule (w : Nat) : (i.target_section_number.map fun n => low 16 (w + n.val)) =
    new ⟨.sectionNumber,.bytes 2 .wrap⟩ (place i) (target i) w := by
  cases h : i.target_section_number with
  | none => rw [bytes]; simp [Formula.compute,target,h,section?]; rfl
  | some n =>
    refine wrapped (n := 2) (u := n.val) ?_ ?_
    · simp only [Formula.compute,target,h,section?,Option.map,Option.elim]; rfl
    · simp

/-! Targets in the image -/

variable (moving : i.target_absolute = false)
include moving

theorem target_moving : target i = Target.mk i.target_rva.val false
    (i.target_section_offset.map fun n => (i.target_rva.val : Int) - n.val) (i.target_section_number.map (·.val)) := by
  simp [target,moving]

theorem address_rule (w : Nat) : fitted .either 32 (i.target_rva.val + i.image_base.val + extend 32 w) =
    new ⟨.address,.bytes 4 .either⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine (known (n := 4) ?_).symm
  change Except.ok _ = Except.ok _
  congr 1; simp only [place,Nat.reduceMul]; omega

theorem address64_rule (w : Nat) : some (low 64 (w + i.target_rva.val + i.image_base.val)) =
    new ⟨.address,.bytes 8 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine wrapped (n := 8) (u := i.image_base.val + i.target_rva.val) rfl ⟨0,by ring⟩

theorem rva_rule (w : Nat) : fitted .either 32 (extend 32 w + i.target_rva.val) =
    new ⟨.rva,.bytes 4 .either⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine (known (n := 4) ?_).symm
  rw [Formula.compute,Int.add_comm]; rfl

theorem relative_rule (n : Nat) (w : Nat) :
    fitted .signed 32 (i.target_rva.val - i.site_rva.val - n + extend 32 w) =
    new ⟨.relative n,.bytes 4 .signed⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine (known (n := 4) ?_).symm
  change Except.ok _ = Except.ok _
  congr 1; simp only [place,Nat.reduceMul]; omega

theorem offset_rule (h : Laid i) (w : Nat) : (i.target_section_offset.bind fun n =>
    if n.val ≤ 4294967295 then fitted .either 32 (extend 32 w + n.val) else none) =
    new ⟨.sectionOffset,.bytes 4 .either⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  cases e : i.target_section_offset with
  | none => rw [bytes]; rfl
  | some n =>
    refine (ite_eq_left (h.offset n e)).trans (known (n := 4) ?_).symm
    change Except.ok _ = Except.ok _
    congr 1; simp only [Nat.reduceMul]; omega

theorem offset_wrap_rule (h : Laid i) (w : Nat) : (i.target_section_offset.bind fun n =>
    if n.val ≤ 4294967295 then some (low 32 (w + n.val)) else none) =
    new ⟨.sectionOffset,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  cases e : i.target_section_offset with
  | none => rw [bytes]; rfl
  | some n =>
    refine (ite_eq_left (h.offset n e)).trans (wrapped (n := 4) (u := n.val) ?_ (by simp))
    change Except.ok _ = Except.ok _
    congr 1; simp only [Nat.reduceMul]; omega

theorem relative64_rule (w : Nat) : some (low 64 (w + ((core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
    i.target_rva i.site_rva) 8#u64).val : Nat))) = new ⟨.relative 8,.bytes 8 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine wrapped (n := 8) (u := i.target_rva.val - (i.site_rva.val + 8)) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · rw [sub_mod,sub_mod]; change (2 ^ 64 : Int) ∣ w + (_ - 8) % _ - _; omega

theorem relative_wrap_rule (w : Nat) : some (low 32 (w + ((core.num.U64.wrapping_sub (core.num.U64.wrapping_sub
    i.target_rva i.site_rva) 4#u64).val : Nat))) = new ⟨.relative 4,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine wrapped (n := 4) (u := i.target_rva.val - (i.site_rva.val + 4)) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · rw [sub_mod,sub_mod]; change (2 ^ 32 : Int) ∣ w + (_ - 4) % _ - _; omega

theorem address_wrap_rule (w : Nat) : some (low 32 (w + (core.num.U64.wrapping_add i.target_rva i.image_base).val)) =
    new ⟨.address,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  refine wrapped (n := 4) (u := i.image_base.val + i.target_rva.val) rfl ?_
  rw [add_mod]; change (2 ^ 32 : Int) ∣ _; omega

theorem rva_wrap_rule (w : Nat) : some (low 32 (w + i.target_rva.val)) =
    new ⟨.offset,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_moving i moving]
  exact wrapped (n := 4) (u := i.target_rva.val) rfl (by simp)

theorem page_rule (w : Nat) : (let v := units 12 i.target_rva.val i.site_rva.val w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v) else none) = new ⟨.page,.adr⟩ (place i) (target i) w := by
  rw [target_moving i moving,adr_moving _ _ _ _ rfl]; rfl

theorem near_rule (w : Nat) : (let v := units 0 i.target_rva.val i.site_rva.val w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v) else none) = new ⟨.relative 0,.adr⟩ (place i) (target i) w := by
  rw [target_moving i moving,adr_moving _ _ _ _ rfl]
  simp only [Formula.compute,Except.toOption,Option.bind,units,place,Nat.pow_zero,Nat.cast_one,Int.ediv_one,Nat.cast_zero,Int.add_zero]

theorem sectionLow_rule (w : Nat) : (i.target_section_offset.bind fun n =>
      some (insert w 10 12 ((n.val + bits w 10 12) % 4096))) = new ⟨.sectionLow,.add⟩ (place i) (target i) w := by
  rw [target_moving i moving,plain _ _ _ _ (.inr rfl)]
  cases e : i.target_section_offset with
  | none => rfl
  | some n =>
    refine (add_low w n.val n.val (by simp)).symm.trans ?_
    change _ = (Field.add.write w _).toOption
    congr 3; simp only [Field.read]; omega

theorem sectionAccess_rule (w : Nat) : (i.target_section_offset.bind fun n => if n.val % 2 ^ scale w = 0 then
      some (insert w 10 12 ((n.val % 4096 / 2 ^ scale w + bits w 10 12) % 2 ^ (12 - scale w))) else none) =
    new ⟨.sectionLow,.access⟩ (place i) (target i) w := by
  rw [target_moving i moving,plain _ _ _ _ (.inr rfl)]
  cases e : i.target_section_offset with
  | none => rfl
  | some n =>
    refine (access_low w n.val n.val (by simp)).symm.trans ?_
    change _ = (Field.access.write w _).toOption
    congr 3; dsimp only; omega

theorem sectionHigh_rule (w : Nat) : (i.target_section_offset.bind fun n =>
      let v := (n.val + bits w 10 12) / 4096
      if v < 4096 then some (insert w 10 12 v) else none) = new ⟨.sectionHigh,.add⟩ (place i) (target i) w := by
  rw [target_moving i moving,plain _ _ _ _ (.inr rfl)]
  cases e : i.target_section_offset with
  | none => rfl
  | some n =>
    trans (Field.add.write w (((n.val + bits w 10 12) / 4096 : Nat) : Int)).toOption
    · rw [add_write]
      simp only [Option.bind,Int.toNat_natCast]
      exact if_congr (by omega) rfl rfl
    · change _ = (Field.add.write w _).toOption
      congr 2; simp only [Field.read]; omega

end Data

section Low
variable (i : RelocInput)

/-- The low 12 bits of an address do not depend on the image base. -/
theorem page_part (h : Laid i) : ((target i).rva - i.target_rva.val) % 4096 = 0 := by
  have := h.base
  rw [target]
  cases i.target_absolute <;> simp only [ite_true,ite_false,Bool.false_eq_true,extend] <;> (try split) <;> omega

theorem low_rule (h : Laid i) (w : Nat) : some (insert w 10 12 ((i.target_rva.val + bits w 10 12) % 4096)) =
    new ⟨.pageOffset,.add⟩ (place i) (target i) w := by
  rw [plain _ _ _ _ (.inl (by simp))]
  exact (add_low w _ _ (page_part i h)).symm

theorem access_rule (h : Laid i) (w : Nat) : (if i.target_rva.val % 2 ^ scale w = 0 then
      some (insert w 10 12 ((i.target_rva.val % 4096 / 2 ^ scale w + bits w 10 12) % 2 ^ (12 - scale w))) else none) =
    new ⟨.pageOffset,.access⟩ (place i) (target i) w := by
  rw [plain _ _ _ _ (.inl (by simp))]
  exact (access_low w _ _ (page_part i h)).symm

/-- The fields of the three branches. -/
def Jump (f : Field) (l n : Nat) : Prop :=
  (f = .branch26 ∧ l = 0 ∧ n = 26) ∨ (f = .branch19 ∧ l = 5 ∧ n = 19) ∨ (f = .branch14 ∧ l = 5 ∧ n = 14)

/-- The distance modulo 2^64 decides a branch, from an address or an RVA. -/
theorem branch_rule (h : Laid i) (site : Std.U64) (is : site.val = if i.target_absolute then i.image_base.val + i.site_rva.val
      else i.site_rva.val) {f : Field} {l n : Nat} (shape : Jump f l n) (w : Nat) :
    (let v := distance i.target_rva.val site.val (4 * extend n (bits w l n))
     if v % 4 = 0 ∧ -(2 ^ (n + 1) : Nat) ≤ v ∧ v < (2 ^ (n + 1) : Nat) then some (insert w l n (low n (v / 4))) else none) =
    new ⟨.relative 0,f⟩ (place i) (target i) w := by
  have small : n ≤ 26 := by rcases shape with ⟨_,_,h⟩ | ⟨_,_,h⟩ | ⟨_,_,h⟩ <;> omega
  have near : -2 ^ 28 ≤ extend n (bits w l n) ∧ extend n (bits w l n) < 2 ^ 28 := by
    have a : bits w l n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos _)
    have b : 2 ^ n ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) small
    rw [extend]; split <;> omega
  have ht : i.target_rva.val < 2 ^ 64 := i.target_rva.bv.isLt
  have := h.site
  have := h.target
  have out := reach w l n small ((target i).rva + 4 * extend n (bits w l n) - (i.site_rva.val + 0 : Nat))
    (distance i.target_rva.val site.val (4 * extend n (bits w l n))) (by
      rw [distance,is,target]
      cases i.target_absolute
      · simp
      · simp only [ite_true]
        have same : ∀ a b : Int, a % ((2 ^ 64 : Nat) : Int) = b % ((2 ^ 64 : Nat) : Int) → Int.bmod a (2 ^ 64) = Int.bmod b (2 ^ 64) := by
          intro a b e; rw [Int.bmod_def,Int.bmod_def,e]
        apply same
        rcases signed i.target_rva with e | e <;> rw [e] <;> push_cast <;> omega) (by
      rw [target]
      cases e : i.target_absolute
      · have := this e
        simp only [ite_false,Bool.false_eq_true]; omega
      · have e : i.target_rva.bv.toInt = extend 64 i.target_rva.val := extend_int i.target_rva.bv
        have := i.target_rva.bv.le_toInt
        have := i.target_rva.bv.toInt_lt
        simp only [ite_true]; omega)
  rw [plain _ _ _ _ (.inl (by rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp))]
  rcases shape with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact out.symm

end Low

/-! Absolute symbols -/

section Fixed
variable (i : RelocInput)

theorem absolute_distance_is : ∃ d, absolute_distance i = ok d ∧
    (d.val : Int) = (i.target_rva.val - i.image_base.val - i.site_rva.val) % 2 ^ 64 := by
  refine ⟨_,by simp only [absolute_distance,lift,bind_ok,bind_tc_ok]; rfl,?_⟩
  rw [sub_mod,sub_mod]; omega

variable (fixed : i.target_absolute = true)
include fixed

theorem target_fixed : target i = Target.mk (extend 64 i.target_rva.val - i.image_base.val) true none
    (i.target_section_number.map (·.val)) := by
  simp [target,fixed]

theorem absolute_rule (w : Nat) : fitted .either 32 (extend 32 w + extend 64 i.target_rva.val) =
    new ⟨.address,.bytes 4 .either⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine (known (n := 4) ?_).symm
  change Except.ok _ = Except.ok _
  congr 1; simp only [place,Nat.reduceMul]; omega

theorem absolute64_rule (w : Nat) : some (low 64 (w + i.target_rva.val)) =
    new ⟨.address,.bytes 8 .wrap⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine wrapped (n := 8) (u := extend 64 i.target_rva.val) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · rw [extend]; split <;> (push_cast; omega)

theorem absolute_wrap_rule (w : Nat) : some (low 32 (w + i.target_rva.val)) =
    new ⟨.address,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine wrapped (n := 4) (u := extend 64 i.target_rva.val) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · rw [extend]; split <;> (push_cast; omega)

theorem absolute_rva_rule (w : Nat) : (let v := extend 64 i.target_rva.val - i.image_base.val + extend 32 w
      if v < 0 then none else fitted .either 32 v) = new ⟨.rva,.bytes 4 .either⟩ (place i) (target i) w := by
  rw [target_fixed i fixed,bytes,Formula.compute,require_option]
  simp only [Bool.true_eq_false,false_or,decide_eq_true_eq,Nat.reduceMul]
  split
  · rw [ite_eq_right (by omega)]; rfl
  · rw [ite_eq_left (by omega)]; rfl

theorem absolute_offset_rule (w : Nat) : some (low 32 (w + (core.num.U64.wrapping_sub i.target_rva i.image_base).val)) =
    new ⟨.offset,.bytes 4 .wrap⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine wrapped (n := 4) (u := extend 64 i.target_rva.val - i.image_base.val) rfl ?_
  rw [sub_mod,extend]; split <;> (push_cast; omega)

theorem absolute_relative_rule (extra n : Nat) (is : n = 4 + extra) (w : Nat) : fitted .signed 32 (extend 32 w +
      extend 64 i.target_rva.val - i.image_base.val - i.site_rva.val - 4 - extra) =
    new ⟨.relative n,.bytes 4 .signed⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine (known (n := 4) ?_).symm
  change Except.ok _ = Except.ok _
  congr 1; simp only [place,Nat.reduceMul]; omega

theorem absolute_relative_wrap_rule (bits : Nat) (k d : Std.U64) (small : bits = 4 ∨ bits = 8)
    (hd : (d.val : Int) = (i.target_rva.val - i.image_base.val - i.site_rva.val) % 2 ^ 64) (hk : k.val = bits) (w : Nat) :
    some (low (8 * bits) (w + (core.num.U64.wrapping_sub d k).val)) =
    new ⟨.relative bits,.bytes bits .wrap⟩ (place i) (target i) w := by
  rw [target_fixed i fixed]
  refine wrapped (u := extend 64 i.target_rva.val - i.image_base.val - (i.site_rva.val + bits)) ?_ ?_
  · change Except.ok _ = Except.ok _
    congr 1; simp only [place]; omega
  · rw [sub_mod,hd,hk,extend]
    rcases small with rfl | rfl <;> split <;> (push_cast; omega)

theorem constant_rule (h : Laid i) (site : Std.U64) (is : site.val = i.image_base.val + i.site_rva.val) (s : Nat) (f : Formula)
    (shape : (f = .relative 0 ∧ s = 0) ∨ (f = .page ∧ s = 12)) (w : Nat) :
    (let v := units s (extend 64 i.target_rva.val) site.val w
      let c := whole s (extend 64 i.target_rva.val) w
      if -2 ^ 20 ≤ v ∧ v < 2 ^ 20 then some (adr w v)
      else if 0 ≤ c ∧ c < 65536 then some (PeLink.Reloc.movz w c.toNat) else none) =
    new ⟨f,.adr⟩ (place i) (target i) w := by
  rw [adr_fixed s f _ _ w (by rw [target_fixed i fixed]) shape h.base,target_fixed i fixed,is]
  simp only [place,Int.sub_add_cancel]

end Fixed

/-! The choice of a rule by machine and type -/

/-- A type that the reference refuses. -/
theorem refuses {e : Entry} {i file moves f} (h : ∃ s, e = .refused s) :
    Does (ok (.Err f,file,moves)) e i file moves := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨_,_,_,rfl,⟨_,rfl⟩,rfl,rfl⟩

theorem ignores {i file moves} : Does (ok (.Ok (),file,moves)) .none i file moves := ⟨_,_,_,rfl,rfl,rfl,rfl⟩

/-- A rule whose section the symbol lacks. -/
theorem homeless {u : Rule} {i file moves f} (h : ∀ w, new u (place i) (target i) w = none) :
    Does (ok (.Err f,file,moves)) (.rule u) i file moves := ⟨_,_,_,rfl,none_at _ _ _ _ _ h,rfl⟩

/-- A function that records a base relocation. -/
theorem moves_too {run : Result (core.result.Result Unit Failure × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))}
    {u : Rule} {i file moves f n l}
    (h : ∃ r after moved, run = ok (r,after,moved) ∧ Moved moves moved r l ∧ Edited file after i.field.val n r f)
    (width : u.field.width = n) (same : ∀ w, f w = new u (place i) (target i) w) (kind : movement u i = l) :
    Does run (.rule u) i file moves := by
  obtain ⟨r,after,moved,is,m,e⟩ := h
  subst width kind
  exact ⟨r,after,moved,is,edited e same,m⟩

theorem away (i : RelocInput) (u : Rule) (h : u.formula ≠ .address ∨ i.target_absolute = true) : movement u i = [] := by
  have : u.formula ≠ .address ∨ (target i).absolute = true := h
  simp [movement,Rule.rebase,this]

theorem loader (i : RelocInput) (h : i.target_absolute = false) (n k : Nat) (fit : Fit)
    (is : (n = 8 ∧ k = 10) ∨ (n = 4 ∧ k = 3)) : movement ⟨.address,.bytes n fit⟩ i = [(i.site_rva,⟨BitVec.ofNat 16 k⟩)] := by
  have : ¬(Formula.address ≠ .address ∨ (target i).absolute = true) := by
    rintro (h' | h')
    · exact h' rfl
    · exact Bool.false_ne_true (h.symm.trans h')
  rw [movement,Rule.rebase,ite_eq_right this]
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

/-- The entry for a type that is known. -/
theorem typed {t : Std.U16 → Entry} {rtype k : Std.U16} (e : rtype = k) : t rtype = t k := congrArg t e

theorem type_is (x : Std.U16) (n : Nat) (h : x.val = n) : x = ⟨BitVec.ofNat 16 n⟩ := by
  apply UScalar.eq_of_val_eq
  change x.bv.toNat = (BitVec.ofNat 16 n).toNat
  have : x.bv.toNat < 2 ^ 16 := x.bv.isLt
  change x.bv.toNat = n at h
  rw [BitVec.toNat_ofNat]; omega

theorem arm_moving (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (h : Laid i)
    (space : moves.val.length < Std.Usize.max) (moving : i.target_absolute = false) (m : i.machine.val = 0xaa64) :
    Does (bald_pe_reloc_field.arm64.apply file i moves) (PeLink.Reloc.arm64 i.rtype.val) i file moves := by
  have site : i.site_rva.val = if i.target_absolute then i.image_base.val + i.site_rva.val else i.site_rva.val := by
    rw [moving]; rfl
  unfold bald_pe_reloc_field.arm64.apply
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.arm64 t.val) e]
  · exact ignores
  · exact moves_too (PeRelocData.address32 file i moves space) rfl (address_rule i moving) (loader i moving 4 3 _ (.inr ⟨rfl,rfl⟩))
  · exact still (PeRelocData.rva32 file i) rfl (rva_rule i moving) (away i _ (.inl nofun))
  · exact moves_too (PeRelocData.address64 file i moves space) rfl (address64_rule i moving) (loader i moving 8 10 _ (.inl ⟨rfl,rfl⟩))
  · refine still (PeRelocData.section_offset file i) rfl (fun w => ?_) (away i _ (.inl nofun))
    rw [← offset_rule i moving h w]
    simp only [m,Nat.reduceEqDiff,ite_false]
  · exact still (PeRelocData.section_number file i) rfl (number_rule i) (away i _ (.inl nofun))
  · exact still (patch_address file i.field i.target_rva i.site_rva 12#u32 (by decide)) rfl (page_rule i moving) (away i _ (.inl nofun))
  · exact still (patch_address file i.field i.target_rva i.site_rva 0#u32 (by decide)) rfl (near_rule i moving) (away i _ (.inl nofun))
  · exact still (patch_add file i.field i.target_rva) rfl (low_rule i h) (away i _ (.inl nofun))
  · exact still (patch_access file i.field i.target_rva) rfl (access_rule i h) (away i _ (.inl nofun))
  · exact still (patch_branch file i.field i.target_rva i.site_rva 28#u32 (.inl ⟨rfl,rfl,rfl⟩)) rfl
      (branch_rule i h i.site_rva site (.inl ⟨rfl,rfl,rfl⟩)) (away i _ (.inl nofun))
  · exact still (patch_branch file i.field i.target_rva i.site_rva 21#u32 (.inr (.inl ⟨rfl,rfl,rfl⟩))) rfl
      (branch_rule i h i.site_rva site (.inr (.inl ⟨rfl,rfl,rfl⟩))) (away i _ (.inl nofun))
  · exact still (patch_branch file i.field i.target_rva i.site_rva 16#u32 (.inr (.inr ⟨rfl,rfl,rfl⟩))) rfl
      (branch_rule i h i.site_rva site (.inr (.inr ⟨rfl,rfl,rfl⟩))) (away i _ (.inl nofun))
  · refine moves_too (n := 4) (l := []) (f := fun w => fitted .signed 32 (extend 32 w + i.target_rva.val - i.site_rva.val - 4))
      ?_ rfl (fun w => ?_) (away i _ (.inl nofun))
    · by_cases room : i.field.val + 4 ≤ file.val.length
      · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file i.field room
        obtain ⟨va,_,_,_⟩ := int32 a
        obtain ⟨vt,_,_⟩ := nat64 i.target_rva
        obtain ⟨vs,_,_⟩ := nat64 i.site_rva
        obtain ⟨z1,p1,p1',v1⟩ := plus _ _ va vt (by omega)
        obtain ⟨z2,p2,p2',v2⟩ := minus _ _ v1 vs (by omega)
        obtain ⟨z3,p3,p3',v3⟩ := minus (b := 4) _ 4#i128 v2 rfl (by omega)
        obtain ⟨r,b,write,done⟩ := checked_i32 a z3
        rw [v3] at done
        exact ⟨_,_,_,by follow [run,p1,p1',p2,p2',p3,p3',write],unmoved moves r,filled room value same put done⟩
      · obtain ⟨back,run,keep⟩ := outside 4#usize file i.field room
        exact ⟨_,_,_,by follow [run],kept _ _ _,refused (fun h => absurd h room) (keep _)⟩
    · rw [← relative_rule i moving 4 w]
      congr 1; push_cast; omega
  · cases o : i.target_section_offset with
    | none => exact homeless (fun w => by rw [← sectionLow_rule i moving w,o]; rfl)
    | some n => exact still (patch_add file i.field n) rfl (fun w => by rw [← sectionLow_rule i moving w,o]; rfl) (away i _ (.inl nofun))
  · cases o : i.target_section_offset with
    | none => exact homeless (fun w => by rw [← sectionHigh_rule i moving w,o]; rfl)
    | some n => exact still (patch_high file i.field n) rfl (fun w => by rw [← sectionHigh_rule i moving w,o]; rfl) (away i _ (.inl nofun))
  · cases o : i.target_section_offset with
    | none => exact homeless (fun w => by rw [← sectionAccess_rule i moving w,o]; rfl)
    | some n => exact still (patch_access file i.field n) rfl (fun w => by rw [← sectionAccess_rule i moving w,o]; rfl) (away i _ (.inl nofun))
  · refine refuses ?_
    unfold PeLink.Reloc.arm64
    split
    all_goals first
      | exact ⟨_,rfl⟩
      | (rename_i k; have := type_is _ _ k; contradiction)

/-- Like `Does`, for the functions that record no base relocation. -/
def Leaves (run : Result (core.result.Result Unit Failure × Slice Std.U8)) (e : Entry) (i : RelocInput)
    (file : Slice Std.U8) : Prop :=
  ∀ moves, Does (do let (r,after) ← run; ok (r,after,moves)) e i file moves

theorem leaves_error {e : Entry} {i file f} (h : ∃ s, e = .refused s) : Leaves (ok (.Err f,file)) e i file := by
  intro moves; simp only [bind_ok,bind_tc_ok,uncurry]; exact refuses h

theorem leaves_same {i file} : Leaves (ok (.Ok (),file)) .none i file := by
  intro moves; simp only [bind_ok,bind_tc_ok,uncurry]; exact ignores

theorem leaves {run : Result (core.result.Result Unit Failure × Slice Std.U8)} {u : Rule} {i file f n}
    (fixed : i.target_absolute = true)
    (h : ∃ r after, run = ok (r,after) ∧ Edited file after i.field.val n r f) (width : u.field.width = n)
    (same : ∀ w, f w = new u (place i) (target i) w) : Leaves run (.rule u) i file :=
  fun _ => still h width same (away i u (.inr fixed))

/-- A rule that needs the section of an absolute symbol. -/
theorem leaves_homeless {u : Rule} {i file f} (fixed : i.target_absolute = true)
    (h : u.formula = .sectionOffset ∨ u.formula = .sectionLow ∨ u.formula = .sectionHigh) (g : u.field ≠ .adr) :
    Leaves (ok (.Err f,file)) (.rule u) i file := by
  intro moves
  simp only [bind_ok,bind_tc_ok,uncurry]
  refine homeless (fun w => ?_)
  rw [plain _ _ _ _ (.inl g),target_fixed i fixed]
  rcases h with h | h | h <;> rw [h] <;> rfl

theorem arm_fixed (file : Slice Std.U8) (i : RelocInput) (h : Laid i) (fixed : i.target_absolute = true) :
    Leaves (bald_pe_reloc_field.arm64.apply_absolute file i) (PeLink.Reloc.arm64 i.rtype.val) i file := by
  unfold bald_pe_reloc_field.arm64.apply_absolute
  simp only [lift,bind_ok,bind_tc_ok]
  have at_ : (core.num.U64.wrapping_add i.image_base i.site_rva).val = i.image_base.val + i.site_rva.val := by
    have := h.site; rw [add_mod]; omega
  generalize core.num.U64.wrapping_add i.image_base i.site_rva = place at at_ ⊢
  have site : place.val = if i.target_absolute then i.image_base.val + i.site_rva.val else i.site_rva.val := by
    rw [fixed,at_]; rfl
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.arm64 t.val) e]
  · exact leaves_same
  · exact leaves fixed (PeRelocData.absolute32 file i) rfl (absolute_rule i fixed)
  · exact leaves fixed (PeRelocData.absolute_rva32 file i) rfl (absolute_rva_rule i fixed)
  · exact leaves fixed (PeRelocData.add64 file i.field i.target_rva) rfl (absolute64_rule i fixed)
  · exact leaves fixed (PeRelocData.section_number file i) rfl (number_rule i)
  · exact leaves fixed (patch_constant file i.field i.target_rva place 12#u32 (by decide)) rfl
      (constant_rule i fixed h place at_ 12 _ (.inr ⟨rfl,rfl⟩))
  · exact leaves fixed (patch_constant file i.field i.target_rva place 0#u32 (by decide)) rfl
      (constant_rule i fixed h place at_ 0 _ (.inl ⟨rfl,rfl⟩))
  · exact leaves fixed (patch_add file i.field i.target_rva) rfl (low_rule i h)
  · exact leaves fixed (patch_access file i.field i.target_rva) rfl (access_rule i h)
  · exact leaves fixed (patch_branch file i.field i.target_rva place 28#u32 (.inl ⟨rfl,rfl,rfl⟩)) rfl
      (branch_rule i h place site (.inl ⟨rfl,rfl,rfl⟩))
  · exact leaves fixed (patch_branch file i.field i.target_rva place 21#u32 (.inr (.inl ⟨rfl,rfl,rfl⟩))) rfl
      (branch_rule i h place site (.inr (.inl ⟨rfl,rfl,rfl⟩)))
  · exact leaves fixed (patch_branch file i.field i.target_rva place 16#u32 (.inr (.inr ⟨rfl,rfl,rfl⟩))) rfl
      (branch_rule i h place site (.inr (.inr ⟨rfl,rfl,rfl⟩)))
  · exact leaves fixed (PeRelocData.absolute_relative32 file i 0#u16) rfl (absolute_relative_rule i fixed 0 4 rfl)
  · unfold PeLink.Reloc.arm64
    split
    all_goals first
      | (rename_i k; have := type_is _ _ k; contradiction)
      | exact leaves_error ⟨_,rfl⟩
      | exact leaves_homeless fixed (by simp) (by simp)

theorem i386_moving (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (h : Laid i)
    (space : moves.val.length < Std.Usize.max) (moving : i.target_absolute = false) (m : i.machine.val = 0x14c) :
    Does (bald_pe_reloc_field.apply_i386 file i moves) (PeLink.Reloc.i386 .microsoft i.rtype.val) i file moves := by
  unfold bald_pe_reloc_field.apply_i386
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.i386 .microsoft t.val) e]
  · exact ignores
  · obtain ⟨r,after,run,done⟩ := PeRelocData.add32 file i.field (core.num.U64.wrapping_add i.target_rva i.image_base)
    obtain ⟨moved,push,is⟩ := pushed moves (i.site_rva,3#u16) space
    refine moves_too (n := 4) (l := [(i.site_rva,3#u16)]) ?_ rfl (address_wrap_rule i moving) (loader i moving 4 3 _ (.inr ⟨rfl,rfl⟩))
    cases r with
    | Ok u => exact ⟨_,_,_,by follow [run,BASED_HIGHLOW,push,core.result.Result.Insts.CoreOpsTry.branch],is,done⟩
    | Err f => exact ⟨_,_,_,by follow [run,core.result.Result.Insts.CoreOpsTry.branch],kept _ _ _,done⟩
  · exact still (PeRelocData.add32 file i.field i.target_rva) rfl (rva_wrap_rule i moving) (away i _ (.inl nofun))
  · simp only [lift,bind_ok,bind_tc_ok]
    exact still (PeRelocData.add32 file i.field _) rfl (relative_wrap_rule i moving) (away i _ (.inl nofun))
  · exact still (PeRelocData.section_number file i) rfl (number_rule i) (away i _ (.inl nofun))
  · refine still (PeRelocData.section_offset file i) rfl (fun w => ?_) (away i _ (.inl nofun))
    rw [← offset_wrap_rule i moving h w]
    simp only [m,ite_true]
  · refine refuses ?_
    unfold PeLink.Reloc.i386
    split
    all_goals first
      | exact ⟨_,rfl⟩
      | (rename_i k; have := type_is _ _ k; contradiction)

theorem i386_fixed (file : Slice Std.U8) (i : RelocInput) (fixed : i.target_absolute = true) (m : i.machine.val = 0x14c) :
    Leaves (bald_pe_reloc_field.apply_absolute file i) (PeLink.Reloc.i386 .microsoft i.rtype.val) i file := by
  have m' : i.machine = 332#u16 := type_is _ _ m
  obtain ⟨d,far,vd⟩ := absolute_distance_is i
  unfold bald_pe_reloc_field.apply_absolute
  simp only [m',bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386,far,lift,bind_ok,bind_tc_ok]
  rw [ite_eq_right (by decide),ite_eq_left (by decide)]
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.i386 .microsoft t.val) e]
  · exact leaves_same
  · exact leaves fixed (PeRelocData.add32 file i.field i.target_rva) rfl (absolute_wrap_rule i fixed)
  · exact leaves fixed (PeRelocData.add32 file i.field _) rfl (absolute_offset_rule i fixed)
  · exact leaves fixed (PeRelocData.add32 file i.field _) rfl (absolute_relative_wrap_rule i fixed 4 _ d (.inl rfl) vd rfl)
  · exact leaves fixed (PeRelocData.section_number file i) rfl (number_rule i)
  · unfold PeLink.Reloc.i386
    split
    all_goals first
      | (rename_i k; have := type_is _ _ k; contradiction)
      | exact leaves_error ⟨_,rfl⟩
      | exact leaves_homeless fixed (by simp) (by simp)

theorem minus16 (x y : Std.U16) (h : y.val ≤ x.val) : ∃ z, x - y = ok z ∧ Std.U16.wrapping_sub x y = z ∧
    z.val = x.val - y.val := by
  obtain ⟨z,run,v,_⟩ := Straight.result (UScalar.sub_spec h)
  have := UScalar.sub_equiv x y
  rw [run] at this ⊢
  exact ⟨z,rfl,((UScalar.eq_equiv_bv_eq _ _).mpr this.2.2).symm,by omega⟩

theorem x64_type (n : Std.U16) (lo : 4 ≤ n.val) (hi : n.val ≤ 9) :
    PeLink.Reloc.x64 .microsoft n.val = .rule ⟨.relative n.val,.bytes 4 .signed⟩ := by
  generalize n.val = k at lo hi ⊢
  interval_cases k <;> rfl

theorem x64_moving (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (h : Laid i)
    (space : moves.val.length < Std.Usize.max) (moving : i.target_absolute = false)
    (m : i.machine.val ≠ 0xaa64 ∧ i.machine.val ≠ 0x14c) :
    Does (bald_pe_reloc_field.apply file i moves) (PeLink.Reloc.x64 .microsoft i.rtype.val) i file moves := by
  have m1 : ¬i.machine = 43620#u16 := fun e => m.1 (congrArg UScalar.val e)
  have m2 : ¬i.machine = 332#u16 := fun e => m.2 (congrArg UScalar.val e)
  unfold bald_pe_reloc_field.apply
  rw [ite_eq_right (by simp [moving])]
  simp only [bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386,lift,bind_ok,bind_tc_ok]
  rw [ite_eq_right (by exact m1),ite_eq_right (by exact m2)]
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.x64 .microsoft t.val) e]
  · exact ignores
  · exact still (PeRelocData.add64 file i.field _) rfl (relative64_rule i moving) (away i _ (.inl nofun))
  · exact moves_too (PeRelocData.address64 file i moves space) rfl (address64_rule i moving) (loader i moving 8 10 _ (.inl ⟨rfl,rfl⟩))
  · exact moves_too (PeRelocData.address32 file i moves space) rfl (address_rule i moving) (loader i moving 4 3 _ (.inr ⟨rfl,rfl⟩))
  · exact still (PeRelocData.rva32 file i) rfl (rva_rule i moving) (away i _ (.inl nofun))
  · refine still (PeRelocData.section_offset file i) rfl (fun w => ?_) (away i _ (.inl nofun))
    rw [← offset_rule i moving h w]
    simp only [m.2,ite_false]
  · exact still (PeRelocData.section_number file i) rfl (number_rule i) (away i _ (.inl nofun))
  · by_cases lo : 4#u16 ≤ i.rtype
    · have lo' : 4 ≤ i.rtype.val := lo
      by_cases hi : i.rtype ≤ 9#u16
      · have hi' : i.rtype.val ≤ 9 := hi
        obtain ⟨x,p1,p1',vx⟩ := minus16 i.rtype 4#u16 lo'
        change x.val = i.rtype.val - 4 at vx
        rw [x64_type _ lo' hi']
        refine moves_too (n := 4) (l := [])
          (f := fun w => fitted .signed 32 (i.target_rva.val - i.site_rva.val - 4 - x.val + extend 32 w)) ?_ rfl (fun w => ?_)
          (away i _ (.inl nofun))
        · by_cases room : i.field.val + 4 ≤ file.val.length
          · obtain ⟨a,back,run,value,same,put⟩ := inside 4#usize (n := 4) rfl file i.field room
            obtain ⟨r,b,write,done⟩ := PeRelocData.write_relative32 a i.target_rva i.site_rva x
            exact ⟨_,_,_,by follow [lo,hi,bald_coff_types.IMAGE_REL_AMD64_REL32,run,p1,p1',write],unmoved moves r,
              filled room value same put done⟩
          · obtain ⟨back,run,keep⟩ := outside 4#usize file i.field room
            exact ⟨_,_,_,by follow [lo,hi,run],kept _ _ _,refused (fun h => absurd h room) (keep _)⟩
        · rw [← relative_rule i moving _ w]
          congr 1; omega
      · have hi' : ¬i.rtype.val ≤ 9 := hi
        rw [ite_eq_left lo,ite_eq_right hi]
        refine refuses ?_
        unfold PeLink.Reloc.x64
        split
        all_goals first
          | exact ⟨_,rfl⟩
          | (rename_i k; have := type_is _ _ k; contradiction)
          | omega
          | (dsimp only; split <;> exact ⟨_,rfl⟩)
    · have lo' : ¬4 ≤ i.rtype.val := lo
      rw [ite_eq_right lo]
      refine refuses ?_
      unfold PeLink.Reloc.x64
      split
      all_goals first
        | exact ⟨_,rfl⟩
        | (rename_i k; have := type_is _ _ k; contradiction)
        | omega
        | (dsimp only; split <;> exact ⟨_,rfl⟩)

theorem x64_fixed (file : Slice Std.U8) (i : RelocInput) (fixed : i.target_absolute = true)
    (m : i.machine.val ≠ 0xaa64 ∧ i.machine.val ≠ 0x14c) :
    Leaves (bald_pe_reloc_field.apply_absolute file i) (PeLink.Reloc.x64 .microsoft i.rtype.val) i file := by
  have m1 : ¬i.machine = 43620#u16 := fun e => m.1 (congrArg UScalar.val e)
  have m2 : ¬i.machine = 332#u16 := fun e => m.2 (congrArg UScalar.val e)
  obtain ⟨d,far,vd⟩ := absolute_distance_is i
  unfold bald_pe_reloc_field.apply_absolute
  simp only [bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386,lift,far,bind_ok,bind_tc_ok]
  rw [ite_eq_right (by exact m1),ite_eq_right (by exact m2)]
  split <;> rename_i e
  all_goals try rw [typed (t := fun t => PeLink.Reloc.x64 .microsoft t.val) e]
  · exact leaves_same
  · exact leaves fixed (PeRelocData.add64 file i.field i.target_rva) rfl (absolute64_rule i fixed)
  · exact leaves fixed (PeRelocData.absolute32 file i) rfl (absolute_rule i fixed)
  · exact leaves fixed (PeRelocData.absolute_rva32 file i) rfl (absolute_rva_rule i fixed)
  · exact leaves fixed (PeRelocData.section_number file i) rfl (number_rule i)
  · exact leaves fixed (PeRelocData.add64 file i.field _) rfl (absolute_relative_wrap_rule i fixed 8 _ d (.inr rfl) vd rfl)
  · by_cases lo : 4#u16 ≤ i.rtype
    · have lo' : 4 ≤ i.rtype.val := lo
      by_cases hi : i.rtype ≤ 9#u16
      · have hi' : i.rtype.val ≤ 9 := hi
        obtain ⟨x,p1,p1',vx⟩ := minus16 i.rtype 4#u16 lo'
        change x.val = i.rtype.val - 4 at vx
        rw [x64_type _ lo' hi',ite_eq_left lo,ite_eq_left hi]
        simp only [bald_coff_types.IMAGE_REL_AMD64_REL32,p1,p1',bind_ok,bind_tc_ok]
        exact leaves fixed (PeRelocData.absolute_relative32 file i x) rfl
          (absolute_relative_rule i fixed x.val _ (by omega))
      · have hi' : ¬i.rtype.val ≤ 9 := hi
        rw [ite_eq_left lo,ite_eq_right hi]
        unfold PeLink.Reloc.x64
        split
        all_goals first
          | exact leaves_error ⟨_,rfl⟩
          | (rename_i k; have := type_is _ _ k; contradiction)
          | omega
          | (dsimp only; split <;> exact leaves_error ⟨_,rfl⟩)
          | exact leaves_homeless fixed (by simp) (by simp)
    · have lo' : ¬4 ≤ i.rtype.val := lo
      rw [ite_eq_right lo]
      unfold PeLink.Reloc.x64
      split
      all_goals first
        | exact leaves_error ⟨_,rfl⟩
        | (rename_i k; have := type_is _ _ k; contradiction)
        | omega
        | (dsimp only; split <;> exact leaves_error ⟨_,rfl⟩)

/-- The reference's machine. The caller passes no other number than these. -/
def machine (i : RelocInput) : Machine :=
  if i.machine.val = 0xaa64 then .arm64 else if i.machine.val = 0x14c then .i386 else .x64

/-- `apply` does what the reference's entry for the relocation type says.
It writes the rule's value to the field and changes no other byte, or
refuses what the reference refuses and changes nothing. -/
theorem apply_follows (file : Slice Std.U8) (i : RelocInput) (moves : alloc.vec.Vec (Std.U64 × Std.U16)) (h : Laid i)
    (space : moves.val.length < Std.Usize.max) :
    Does (bald_pe_reloc_field.apply file i moves) (entry .microsoft (machine i) i.rtype.val) i file moves := by
  cases fixed : i.target_absolute
  · by_cases a : i.machine.val = 0xaa64
    · have := arm_moving file i moves h space fixed a
      rw [machine,ite_eq_left a]
      unfold bald_pe_reloc_field.apply
      simp only [bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386]
      rw [ite_eq_right (by simp [fixed]),ite_eq_left (by exact type_is _ _ a)]
      exact this
    by_cases b : i.machine.val = 0x14c
    · have := i386_moving file i moves h space fixed b
      rw [machine,ite_eq_right a,ite_eq_left b]
      unfold bald_pe_reloc_field.apply
      simp only [bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386]
      rw [ite_eq_right (by simp [fixed]),ite_eq_right (by exact fun e => a (congrArg UScalar.val e)),ite_eq_left (by exact type_is _ _ b)]
      exact this
    · rw [machine,ite_eq_right a,ite_eq_right b]
      exact x64_moving file i moves h space fixed ⟨a,b⟩
  · unfold bald_pe_reloc_field.apply
    rw [ite_eq_left fixed]
    by_cases a : i.machine.val = 0xaa64
    · rw [machine,ite_eq_left a]
      unfold bald_pe_reloc_field.apply_absolute
      simp only [bald_coff_types.IMAGE_FILE_MACHINE_ARM64,bald_coff_types.IMAGE_FILE_MACHINE_I386]
      rw [ite_eq_left (by exact type_is _ _ a)]
      exact arm_fixed file i h fixed moves
    by_cases b : i.machine.val = 0x14c
    · rw [machine,ite_eq_right a,ite_eq_left b]
      exact i386_fixed file i fixed b moves
    · rw [machine,ite_eq_right a,ite_eq_right b]
      exact x64_fixed file i fixed ⟨a,b⟩ moves

#print axioms apply_follows

end PeRelocApply
