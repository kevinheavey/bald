import PeLinkReloc

/-! What a program finds in a linked field. The results below read the
field back the way the processor or the loader does, so they do not
depend on how it was written. -/
namespace PeLink.Reloc
open CoreLink

private theorem required {c : Prop} [Decidable c] {e : String} {x : Result α} {out : α}
    (h : (do require (decide c) e; x) = .ok out) : c ∧ x = .ok out := by
  by_cases hc : c
  · refine ⟨hc,?_⟩
    simpa [require,hc,Bind.bind,Except.bind] using h
  · simp [require,hc,Bind.bind,Except.bind] at h

private theorem required' {c : Bool} {e : String} {x : Result α} {out : α}
    (h : (do require c e; x) = .ok out) : c = true ∧ x = .ok out := by
  cases c <;> simp_all [require,Bind.bind,Except.bind]

private theorem low_cast (n : Nat) (v : Int) : (low n v : Int) = v % ((2^n : Nat) : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (by decide)))))

theorem low_lt (n : Nat) (v : Int) : low n v < 2^n := by
  have := Int.emod_lt_of_pos v (Int.natCast_pos.mpr (Nat.pow_pos (n := n) (show 0 < 2 by decide)))
  rw [← low_cast] at this
  exact Int.ofNat_lt.mp this

/-- Reading `n` bits as signed changes only what does not fit them. -/
theorem extend_mod (n v : Nat) (h : v < 2^n) : low n (extend n v) = v := by
  apply Int.ofNat.inj
  change (low n (extend n v) : Int) = v
  rw [low_cast]
  unfold extend
  have := Int.ofNat_lt.mpr h
  split
  · exact Int.emod_eq_of_lt (by omega) this
  · rw [Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) this

theorem extend_low (n : Nat) (v : Int) (fits : Fit.signed.holds n v = true) : extend n (low n v) = v := by
  simp only [Fit.holds,decide_eq_true_eq] at fits
  have cast := low_cast n v
  unfold extend
  generalize low n v = u at *
  generalize 2^n = m at *
  by_cases h : 0 ≤ v
  · rw [Int.emod_eq_of_lt h (by omega)] at cast
    split <;> omega
  · rw [show v % (m : Int) = v+m by
      rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)] at cast
    split <;> omega

/-- The word without its field. An instruction keeps its opcode, its
registers and its access size there. -/
def Field.rest : Field → Nat → Nat
  | .bytes _ _, _ => 0
  | .adr, w => w - bits w 5 19*2^5 - bits w 29 2*2^29
  | .add, w | .access, w => w - bits w 10 12*2^10
  | .branch26, w => w - bits w 0 26
  | .branch19, w => w - bits w 5 19*2^5
  | .branch14, w => w - bits w 5 14*2^5

/-- Reading a field written with `v` gives `v`, or for plain data what is
left of `v` after cutting it to the width. -/
def Field.reads (f : Field) (out : Nat) (v : Int) : Prop :=
  match f with
  | .bytes n fit => out = low (8*n) v ∧ (fit = .signed → f.read out = v)
  | _ => f.read out = v

private theorem branch_exact {w n out : Nat} {v : Int} {start : Nat}
    (shape : (start = 0 ∧ n = 26) ∨ (start = 5 ∧ n = 19) ∨ (start = 5 ∧ n = 14))
    (h : Reloc.branch w start n v = .ok out) :
    4*extend n (bits out start n) = v ∧ out - bits out start n*2^start = w - bits w start n*2^start := by
  unfold Reloc.branch at h
  obtain ⟨four,h⟩ := required h
  obtain ⟨⟨a,b⟩,h⟩ := required h
  cases h
  have fits : Fit.signed.holds n (v/4) = true := by
    simp only [Fit.holds,decide_eq_true_eq]
    rw [Nat.pow_succ] at a b
    omega
  have back := extend_low n (v/4) fits
  have small := low_lt n (v/4)
  generalize low n (v/4) = u at *
  have same : bits (insert w start n u) start n = u ∧
      insert w start n u - u*2^start = w - bits w start n*2^start := by
    rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [bits,insert,Nat.reducePow] at * <;> omega
  rw [same.1]
  exact ⟨by omega,same.2⟩

private theorem insert_access (w v : Nat) (h : v < 4096) :
    bits (insert w 10 12 v) 10 12 = v ∧ scale (insert w 10 12 v) = scale w ∧
      insert w 10 12 v - v*2^10 = w - bits w 10 12*2^10 := by
  have a : bits (insert w 10 12 v) 30 2 = bits w 30 2 := by
    simp only [bits,insert,Nat.reducePow]; omega
  have b : bits (insert w 10 12 v) 23 1 = bits w 23 1 := by
    simp only [bits,insert,Nat.reducePow]; omega
  have c : bits (insert w 10 12 v) 26 1 = bits w 26 1 := by
    simp only [bits,insert,Nat.reducePow]; omega
  refine ⟨?_,by unfold scale; rw [a,b,c],?_⟩ <;>
    simp only [bits,insert,Nat.reducePow] <;> omega

theorem Field.write_exact {f : Field} {w out : Nat} {v : Int} (h : f.write w v = .ok out) :
    f.reads out v ∧ f.rest out = f.rest w := by
  cases f with
  | bytes n fit =>
    obtain ⟨fits,h⟩ := required' h
    cases h
    refine ⟨⟨rfl,?_⟩,rfl⟩
    rintro rfl
    exact extend_low _ _ fits
  | adr =>
    obtain ⟨range,h⟩ := required h
    cases h
    have back := extend_low 21 v (by simp only [Fit.holds,decide_eq_true_eq]; omega)
    have small := low_lt 21 v
    generalize low 21 v = u at *
    have same : bits (insert (insert w 5 19 (u/4)) 29 2 (u%4)) 5 19 = u/4 ∧
        bits (insert (insert w 5 19 (u/4)) 29 2 (u%4)) 29 2 = u%4 := by
      simp only [bits,insert,Nat.reducePow] at *; omega
    refine ⟨?_,?_⟩
    · change extend 21 _ = v
      rw [same.1,same.2,Nat.div_add_mod' u 4]
      exact back
    · simp only [Field.rest]
      rw [same.1,same.2]
      simp only [bits,insert,Nat.reducePow] at *; omega
  | add =>
    obtain ⟨range,h⟩ := required h
    cases h
    obtain ⟨a,_,c⟩ := insert_access w v.toNat (by omega)
    refine ⟨?_,?_⟩
    · change ((bits _ 10 12 : Nat) : Int) = v
      rw [a]; omega
    · simp only [Field.rest]
      rw [a]; exact c
  | access =>
    obtain ⟨range,h⟩ := required h
    obtain ⟨aligned,h⟩ := required h
    cases h
    have pos : (0:Int) < (2^scale w : Nat) := Int.natCast_pos.mpr (Nat.pow_pos (by decide))
    have nonneg : 0 ≤ v / (2^scale w : Nat) := Int.ediv_nonneg range.1 (by omega)
    have le : v / (2^scale w : Nat) ≤ v := Int.ediv_le_self _ range.1
    obtain ⟨a,b,c⟩ := insert_access w (v / (2^scale w : Nat)).toNat (by omega)
    refine ⟨?_,?_⟩
    · change ((bits _ 10 12 * 2^scale _ : Nat) : Int) = v
      rw [a,b,Int.natCast_mul,Int.toNat_of_nonneg nonneg]
      exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero aligned)
    · simp only [Field.rest]
      rw [a]; exact c
  | branch26 =>
    have := branch_exact (.inl ⟨rfl,rfl⟩) h
    exact ⟨this.1,by simpa [Field.rest] using this.2⟩
  | branch19 => exact branch_exact (.inr (.inl ⟨rfl,rfl⟩)) h
  | branch14 => exact branch_exact (.inr (.inr ⟨rfl,rfl⟩)) h

/-- A successful link stores the value of the formula and keeps the rest
of the instruction, or it uses the constant form of the instruction. -/
theorem Rule.apply_exact {r : Rule} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (h : r.apply p t extra w = .ok out) :
    (∃ v, r.value p t extra w = .ok v ∧ r.field.reads out v ∧ r.field.rest out = r.field.rest w) ∨
      r.constant p t extra w = some out := by
  unfold Rule.apply at h
  cases hv : r.value p t extra w with
  | error => simp [hv,Bind.bind,Except.bind] at h
  | ok v =>
    simp only [hv,Bind.bind,Except.bind] at h
    cases hw : r.field.write w v with
    | ok u =>
      simp only [hw,Except.ok.injEq] at h
      subst h
      exact .inl ⟨v,rfl,Field.write_exact hw⟩
    | error e =>
      simp only [hw] at h
      cases hc : r.constant p t extra w with
      | none => simp [hc] at h
      | some u =>
        simp only [hc,Option.elim,Except.ok.injEq] at h
        exact .inr (by rw [h])

/-- Only ADR and ADRP have a constant form. -/
theorem Rule.apply_value {r : Rule} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (h : r.apply p t extra w = .ok out) (plain : r.field ≠ .adr ∨ t.absolute = false) :
    ∃ v, r.value p t extra w = .ok v ∧ r.field.reads out v ∧ r.field.rest out = r.field.rest w := by
  rcases Rule.apply_exact h with h | h
  · exact h
  · unfold Rule.constant at h
    rcases plain with n | n <;> simp [n] at h

/-- An x86 or ARM64 relative field, added to the address it is measured
from, reaches S + A. -/
theorem relative_reaches {n : Nat} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (h : Rule.apply ⟨.relative n,.bytes 4 .signed⟩ p t extra w = .ok out) :
    ((p.base+p.field+n : Nat) : Int)+extend 32 out = p.base+t.rva+(extend 32 w+extra) := by
  obtain ⟨v,hv,⟨_,hr⟩,_⟩ := Rule.apply_value h (.inl (by simp))
  have read : extend 32 out = v := hr rfl
  have hv : t.rva+(extend 32 w+extra)-(p.field+n) = v := Except.ok.inj hv
  omega

/-- The same for the fields that wrap, in an address space of that size. -/
theorem relative_wraps {n k : Nat} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (h : Rule.apply ⟨.relative n,.bytes k .wrap⟩ p t extra w = .ok out) :
    low (8*k) (p.base+p.field+n+out) = low (8*k) (p.base+t.rva+(extend (8*k) w+extra)) := by
  obtain ⟨v,hv,⟨hr,_⟩,_⟩ := Rule.apply_value h (.inl (by simp))
  simp only [Rule.value,Formula.compute,Field.read,Except.ok.injEq] at hv
  subst hr
  unfold low
  congr 1
  rw [show ((v % ((2^(8*k) : Nat) : Int)).toNat : Int) = _ from low_cast (8*k) v,Int.add_emod_emod]
  congr 1
  omega

/-- Adding the image base to an RVA gives B + S + A. A field that reads
as a different number stands for a negative one, which only S + A for a
symbol in the image can be. -/
theorem rva_reaches {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (h : Rule.apply ⟨.rva,.bytes 4 .either⟩ p t extra w = .ok out) :
    (0 ≤ t.rva+(extend 32 w+extra) → (p.base+out : Int) = p.base+t.rva+(extend 32 w+extra)) ∧
      (t.rva+(extend 32 w+extra) < 0 →
        t.absolute = false ∧ (p.base : Int)+extend 32 out = p.base+t.rva+(extend 32 w+extra)) := by
  rcases Rule.apply_exact h with ⟨v,hv,⟨hr,_⟩,_⟩ | h
  · have value := hv
    obtain ⟨sign,hv⟩ := required hv
    have hv : t.rva+(extend 32 w+extra) = v := Except.ok.inj hv
    unfold Rule.apply at h
    have fits : Fit.either.holds 32 v = true := by
      cases hc : Fit.either.holds 32 v with
      | true => rfl
      | false =>
        rw [value] at h
        simp [Bind.bind,Except.bind,Field.write,hc,require,Rule.constant] at h
    simp only [Fit.holds,decide_eq_true_eq] at fits
    have cast := low_cast 32 v
    have hr : out = low 32 v := hr
    constructor
    · intro pos
      rw [Int.emod_eq_of_lt (by omega) (by omega)] at cast
      omega
    · intro neg
      refine ⟨sign.resolve_right (by change ¬ 0 ≤ t.rva+(extend 32 w+extra); omega),?_⟩
      rw [hr,extend_low 32 v (by simp only [Fit.holds,decide_eq_true_eq]; omega)]
      omega
  · simp [Rule.constant] at h

/-- What a branch reaches. -/
theorem branch_reaches {f : Field} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (kind : f = .branch26 ∨ f = .branch19 ∨ f = .branch14)
    (h : Rule.apply ⟨.relative 0,f⟩ p t extra w = .ok out) :
    ((p.base+p.field : Nat) : Int)+f.read out = p.base+t.rva+(f.read w+extra) := by
  obtain ⟨v,hv,hr,_⟩ := Rule.apply_value h (.inl (by rcases kind with rfl | rfl | rfl <;> simp))
  have read : f.read out = v := by rcases kind with rfl | rfl | rfl <;> exact hr
  simp only [Rule.value,Formula.compute,Except.ok.injEq] at hv
  omega

/-- ADRP and an ADD or access that relocate the same S + A together
form B + S + A, provided that the image base is a whole number of pages. -/
theorem page_pair {f : Field} {p q : Place} {t : Target} {x y : Int} {w u hi lo : Nat}
    (kind : f = .add ∨ f = .access) (base : p.base % 4096 = 0) (moves : t.absolute = false)
    (same : Field.read .adr w+x = f.read u+y)
    (high : Rule.apply ⟨.page,.adr⟩ p t x w = .ok hi)
    (part : Rule.apply ⟨.pageOffset,f⟩ q t y u = .ok lo) :
    ((p.base+p.field : Nat) : Int)/4096*4096+Field.read .adr hi*4096+f.read lo =
      p.base+t.rva+(f.read u+y) := by
  obtain ⟨a,ha,ra,_⟩ := Rule.apply_value high (.inr moves)
  obtain ⟨b,hb,rb,_⟩ := Rule.apply_value part (.inl (by rcases kind with rfl | rfl <;> simp))
  have ra : Field.read .adr hi = a := ra
  have rb : f.read lo = b := by rcases kind with rfl | rfl <;> exact rb
  simp only [Rule.value,Formula.compute,Except.ok.injEq] at ha hb
  rw [same] at ha
  omega

/-- The two halves of a section offset add up to S + A - O. -/
theorem section_pair {f : Field} {p q : Place} {t : Target} {x y : Int} {w u hi lo : Nat} {origin : Int}
    (kind : f = .add ∨ f = .access) (inside : t.origin = some origin)
    (same : Field.read .add w+x = f.read u+y)
    (high : Rule.apply ⟨.sectionHigh,.add⟩ p t x w = .ok hi)
    (part : Rule.apply ⟨.sectionLow,f⟩ q t y u = .ok lo) :
    Field.read .add hi*4096+f.read lo = t.rva+(f.read u+y)-origin := by
  obtain ⟨a,ha,ra,_⟩ := Rule.apply_value high (.inl (by simp))
  obtain ⟨b,hb,rb,_⟩ := Rule.apply_value part (.inl (by rcases kind with rfl | rfl <;> simp))
  have ra : Field.read .add hi = a := ra
  have rb : f.read lo = b := by rcases kind with rfl | rfl <;> exact rb
  simp only [Rule.value,Formula.compute,inside,section?,Option.elim,Bind.bind,Except.bind,pure,
    Except.pure,Except.ok.injEq] at ha hb
  rw [same] at ha
  omega

/-- The register that ADR, ADRP or MOVZ sets, and the number it gets. -/
def sets (w pc : Nat) : Option (Nat × Int) :=
  if bits w 23 9 = 0x1a5 then some (w%32,bits w 5 16)
  else if bits w 24 5 ≠ 0x10 then none
  else if bits w 31 1 = 0 then some (w%32,(pc : Int)+Field.read .adr w)
  else some (w%32,(pc : Int)/4096*4096+Field.read .adr w*4096)

private theorem outside (w : Nat) :
    bits (Field.rest .adr w) 24 5 = bits w 24 5 ∧ bits (Field.rest .adr w) 31 1 = bits w 31 1 ∧
      Field.rest .adr w%32 = w%32 := by
  refine ⟨?_,?_,?_⟩ <;> simp only [Field.rest,bits,Nat.reducePow] <;> omega

private theorem opcode {w out : Nat} (rest : Field.rest .adr out = Field.rest .adr w) :
    bits out 24 5 = bits w 24 5 ∧ bits out 31 1 = bits w 31 1 ∧ out%32 = w%32 := by
  obtain ⟨a,b,c⟩ := outside w
  obtain ⟨d,e,f⟩ := outside out
  rw [rest] at d e f
  exact ⟨d.symm.trans a,e.symm.trans b,f.symm.trans c⟩

private theorem movz_sets (w v pc : Nat) (h : v < 65536) : sets (movz w v) pc = some (w%32,(v : Int)) := by
  have a : bits (movz w v) 23 9 = 0x1a5 := by simp only [bits,movz,Nat.reducePow]; omega
  have b : bits (movz w v) 5 16 = v := by simp only [bits,movz,Nat.reducePow]; omega
  have c : movz w v%32 = w%32 := by simp only [movz]; omega
  simp only [sets,a,b,c,ite_true]

/-- After linking, ADR sets its register to B + S + A and ADRP to the page
of it, also when the link had to replace the instruction. -/
theorem adr_sets {page : Bool} {p : Place} {t : Target} {extra : Int} {w out : Nat}
    (isAdr : bits w 24 5 = 0x10) (high : bits w 31 1 = if page then 1 else 0)
    (base : p.base % 4096 = 0)
    (h : Rule.apply ⟨if page then .page else .relative 0,.adr⟩ p t extra w = .ok out) :
    let v := p.base+t.rva+(Field.read .adr w+extra)
    sets out (p.base+p.field) = some (w%32,if page then v/4096*4096 else v) := by
  intro v
  rcases Rule.apply_exact h with ⟨u,hu,hr,rest⟩ | h
  · obtain ⟨a,b,c⟩ := opcode rest
    have hr : Field.read .adr out = u := hr
    have ne : bits out 23 9 ≠ 0x1a5 := by
      have : bits out 24 5 = 0x10 := a.trans isAdr
      simp only [bits,Nat.reducePow] at *; omega
    unfold sets
    rw [ite_eq_right ne,ite_eq_right (by rw [a,isAdr]; simp),b,high,c,hr]
    cases page <;>
      simp only [Rule.value,Formula.compute,Except.ok.injEq,Bool.false_eq_true,ite_false,ite_true,
        Nat.one_ne_zero,Option.some.injEq,Prod.mk.injEq,true_and] at hu ⊢ <;> omega
  · unfold Rule.constant at h
    cases page <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,reduceCtorEq,true_and,Option.ite_none_right_eq_some,
        Option.some.injEq] at h ⊢ <;> obtain ⟨⟨_,a,b⟩,rfl⟩ := h <;>
      rw [movz_sets _ _ _ (by omega),Int.toNat_of_nonneg a]

/-- What the loader stores when it puts the image at `base'`. Each kind
of base relocation adds the distance modulo its width. -/
def moved (width : Nat) (p : Place) (base' : Nat) (out : Nat) : Nat :=
  low (8*width) (out+((base' : Int)-p.base))

/-- After loading, an address field holds the address of S + A in the
image where it is, cut to the width of the field. -/
theorem address_moves {k : Nat} {fit : Fit} {p : Place} {t : Target} {extra : Int} {w out base' : Nat}
    (h : Rule.apply ⟨.address,.bytes k fit⟩ p t extra w = .ok out) :
    moved k p base' out = low (8*k) (base'+t.rva+(extend (8*k) w+extra)) := by
  obtain ⟨v,hv,⟨hr,_⟩,_⟩ := Rule.apply_value h (.inl (by simp))
  simp only [Rule.value,Formula.compute,Field.read,Except.ok.injEq] at hv
  subst hr
  unfold moved low
  congr 1
  rw [show ((v % ((2^(8*k) : Nat) : Int)).toNat : Int) = _ from low_cast (8*k) v,Int.emod_add_emod]
  congr 1
  omega

/-- A field is moved exactly when it holds an address in the image. -/
theorem rebase_exact {r : Rule} {t : Target} {kind : Nat} (h : r.rebase t = .ok (some kind)) :
    r.formula = .address ∧ t.absolute = false ∧
      ∃ fit, (r.field = .bytes 8 fit ∧ kind = 10) ∨ (r.field = .bytes 4 fit ∧ kind = 3) ∨
        (r.field = .bytes 2 fit ∧ kind = 2) := by
  unfold Rule.rebase at h
  split at h
  · cases h
  next c =>
    simp only [not_or,Decidable.not_not,Bool.not_eq_true] at c
    refine ⟨c.1,c.2,?_⟩
    split at h
    next fit field => exact ⟨fit,.inl ⟨field,by simpa using h.symm⟩⟩
    next fit field => exact ⟨fit,.inr (.inl ⟨field,by simpa using h.symm⟩)⟩
    next fit field => exact ⟨fit,.inr (.inr ⟨field,by simpa using h.symm⟩)⟩
    next => cases h

end PeLink.Reloc
