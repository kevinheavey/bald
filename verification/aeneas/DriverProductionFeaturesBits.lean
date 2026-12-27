import InputParse
import ParseRun

/-! Bit zero of the production feature word. The parser calls
observed_ifunc. The scan calls has_ifunc with the same mask. -/
open Aeneas Aeneas.Std Result ParseRun bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures
open bald_input_parse.bald_elf_abi (Sym)
open bald_input_parse.bald_input_facts.symbol_features

def resolver (s : Sym) := decide (s.st_info.val % 16 = 10)

/-- The Bool returned by SymbolFeatures::has_ifunc. -/
def hasIfunc (f : SymbolFeatures) := f &&& 1#u16 != 0#u16

theorem observed_ifunc (f : SymbolFeatures) : SymbolFeatures.observed_ifunc f = ok (hasIfunc f) := by
  simp [SymbolFeatures.observed_ifunc,hasIfunc,lift]

private def low (f : Std.U16) := f.bv.getLsbD 0

private theorem mask (f : Std.U16) : hasIfunc f = low f := by
  have val : (f &&& 1#u16).val = f.val % 2 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  apply Bool.eq_iff_iff.mpr
  rw [hasIfunc,bne_iff_ne,ne_eq,UScalar.eq_equiv,val]
  change f.val % 2 ≠ 0 ↔ f.val.testBit 0 = true
  rw [Nat.testBit_zero,decide_eq_true_eq]
  omega

private theorem low_or (f g : Std.U16) : low (f ||| g) = (low f || low g) := by simp [low]

private theorem shifted (n : Std.I32) (safe : 0 ≤ n.val ∧ n.toNat < 16)
    (pos : 0 < n.toNat) {x y : Std.U16} (h : x <<< n = ok y) : low y = false := by
  rw [Straight.shl _ _ safe] at h
  cases same h
  simp [low,pos]

private theorem wrapped (n : Std.I32) (safe : 0 ≤ n.val ∧ n.toNat < 16)
    (pos : 0 < n.toNat) {x y : Std.U16}
    (h : lift (Std.U16.wrapping_shl x (IScalar.hcast .U32 n)) = ok y) : low y = false := by
  rw [Straight.shlU16 _ _ safe] at h
  exact shifted n safe pos (x := x) (by rw [Straight.shl _ _ safe]; exact h)

local macro "above_zero " n:term " via " h:ident : tactic =>
  `(tactic| first | exact shifted $n (by decide) (by decide) $h | exact wrapped $n (by decide) (by decide) $h)

private theorem first_bit (s : Sym) :
    low (core.convert.num.FromU16Bool.from (decide (s.st_info &&& 15#u8 = bald_elf_types.STT_GNU_IFUNC))) =
      resolver s := by
  have val : (s.st_info &&& 15#u8).val = s.st_info.val % 16 := by
    rw [UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 4
  simp only [UScalar.eq_equiv,val,bald_elf_types.STT_GNU_IFUNC]
  change low (core.convert.num.FromU16Bool.from (resolver s)) = resolver s
  cases resolver s <;> rfl

/-- Offsets, TLS, COMMON and unique binding do not affect bit zero. -/
theorem observe {f s g} (h : SymbolFeatures.observe f s = ok g) :
    hasIfunc g = (hasIfunc f || resolver s) := by
  unfold SymbolFeatures.observe at h
  peel h with i kind
  cases same kind
  peel h with flag set
  cases same set
  iterate 4 peel h with _v _e
  peel h with high shift
  have a : low high = false := by above_zero 1#i32 via shift
  peel h with u eq
  cases same eq
  iterate 2 peel h with _v _e
  peel h with tls shift
  have b : low tls = false := by above_zero 4#i32 via shift
  peel h with v eq
  cases same eq
  iterate 2 peel h with _v _e
  peel h with common_ shift
  have c : low common_ = false := by above_zero 6#i32 via shift
  peel h with w eq
  cases same eq
  iterate 2 peel h with _v _e
  peel h with unique shift
  have d : low unique = false := by above_zero 8#i32 via shift
  simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h
  subst g
  simp only [mask,low_or,a,b,c,d,Bool.or_false,first_bit]

theorem tls_kept {f b g} (h : SymbolFeatures.with_tls_sections f b = ok g) :
    hasIfunc g = hasIfunc f := by
  unfold SymbolFeatures.with_tls_sections at h
  iterate 3
    peel h with v eq
    cases same eq
  peel h with _v _e
  peel h with tls shift
  have a : low tls = false := by above_zero 2#i32 via shift
  simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h
  subst g
  rw [mask,mask,low_or,a,Bool.or_false]
  simp [low]

theorem pure_kept {f b g} (h : SymbolFeatures.with_purecode_sections f b = ok g) :
    hasIfunc g = hasIfunc f := by
  unfold SymbolFeatures.with_purecode_sections at h
  iterate 2
    peel h with v eq
    cases same eq
  peel h with _v _e
  peel h with pure_ shift
  have a : low pure_ = false := by above_zero 7#i32 via shift
  simp only [lift,Aeneas.Std.bind_ok,Result.ok.injEq] at h
  subst g
  rw [mask,mask,low_or,a,Bool.or_false]
  simp [low]

#print axioms observed_ifunc
#print axioms observe
#print axioms tls_kept
#print axioms pure_kept
end LinkReference.Equivalence.DriverProductionFeatures
