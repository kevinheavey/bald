import MachoSymbolPlan
import MachoLinkChoice
import Straight

/-! What Bald makes of all tentative definitions of a name is what the Lean linker makes of them. -/
open Aeneas Aeneas.Std Result bald_macho_symbol_plan
open MachoLink (Claim)
open CoreLink (Choice Offer winner contest)
namespace MachoTentative
set_option linter.unusedSimpArgs false

/-! ## Alignment -/

/-- The least power of two that is not below a number. -/
theorem enough_is (size : Std.U64) : ∃ r, 64#u32 - core.num.U64.leading_zeros (core.num.U64.saturating_sub size 1#u64) = ok r ∧
    Std.U32.wrapping_sub 64#u32 (core.num.U64.leading_zeros (core.num.U64.saturating_sub size 1#u64)) = r ∧ r.val ≤ 64 ∧ ∀ k, r.val ≤ k ↔ size.val ≤ 2^k := by
  obtain ⟨x,hx⟩ : ∃ x, x = core.num.U64.saturating_sub size 1#u64 := ⟨_,rfl⟩
  have top : size.val < 2^64 := by have := size.bv.isLt; simpa using this
  have xv : x.val = size.val - 1 := by
    rw [hx]
    change (BitVec.ofNat _ (max 0 (size.val - 1))).toNat = _
    rw [BitVec.toNat_ofNat,Nat.zero_max]; exact Nat.mod_eq_of_lt (by simp; omega)
  rw [← hx]
  -- How many bits `size - 1` has.
  obtain ⟨n,hn,le,is⟩ : ∃ n, (core.num.U64.leading_zeros x).val = 64 - n ∧ n ≤ 64 ∧ ∀ k, n ≤ k ↔ size.val ≤ 2^k := by
    have val : (core.num.U64.leading_zeros x).val = Aeneas.Std.BitVec.leadingZeros x.bv % 2^32 := BitVec.toNat_ofNat _ _
    rw [val]; unfold Aeneas.Std.BitVec.leadingZeros
    by_cases z : x.bv = 0
    · have : x.val = 0 := by change x.bv.toNat = 0; rw [z]; rfl
      refine ⟨0,by simp [z],by omega,fun k => ⟨fun _ => ?_,fun _ => Nat.zero_le _⟩⟩
      have := Nat.one_le_two_pow (n := k); omega
    · have pos : x.val ≠ 0 := fun h => z (BitVec.eq_of_toNat_eq (by change x.val = _; rw [h]; rfl))
      have lt : Nat.log 2 x.val < 64 := Nat.log_lt_of_lt_pow pos (by omega)
      refine ⟨Nat.log 2 x.val + 1,?_,by omega,fun k => ?_⟩
      · rw [ite_eq_right z]; change (64 - Nat.log 2 x.val - 1) % 2^32 = _; omega
      · rw [Nat.succ_le_iff,Nat.log_lt_iff_lt_pow (by omega) pos]
        omega
  obtain ⟨r,run,wrap,rv⟩ := Straight.minus32 64#u32 (core.num.U64.leading_zeros x) (by rw [hn]; simp)
  have : r.val = n := by rw [rv,hn]; simp; omega
  exact ⟨r,run,wrap,by omega,fun k => by rw [this]; exact is k⟩

theorem common_align (size n : Nat) (h : ∀ k, n ≤ k ↔ size ≤ 2^k) : MachoLink.commonAlign size 0 = 2^(min n 15) := by
  unfold MachoLink.commonAlign
  have : ((List.range 15).find? fun k => decide (size ≤ 2^k)) = if n < 15 then some n else none := by
    split
    · rename_i lt
      rw [List.find?_range_eq_some]
      exact ⟨by simpa using (h n).mp (Nat.le_refl _),by simpa using lt,fun j lt => by
        have : ¬ size ≤ 2^j := fun x => by have := (h j).mpr x; omega
        simpa using this⟩
    · rename_i ge
      rw [List.find?_range_eq_none]
      intro i lt
      have : ¬ size ≤ 2^i := fun x => by have := (h i).mpr x; omega
      simpa using this
  rw [this]
  by_cases lt : n < 15
  · simp [lt,Nat.min_eq_left (Nat.le_of_lt lt)]
  · simp [lt,Nat.min_eq_right (Nat.le_of_not_lt lt)]

/-- **The alignment of tentative storage,** with the usual cap of `-max_default_common_align`. -/
theorem alignment_is (size : Std.U64) (stated : Std.U8) (few : stated.val < 16) :
    ∃ a, tentative.alignment size stated 15#u8 = ok a ∧ 2^a.val = MachoLink.commonAlign size.val (if stated.val = 0 then 0 else 2^stated.val) := by
  by_cases z : stated.val = 0
  · have : stated = 0#u8 := UScalar.eq_of_val_eq z
    subst this
    obtain ⟨r,run,wrap,le,is⟩ := enough_is size
    have cast : (UScalar.cast .U8 r : Std.U8).val = r.val := by
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.U8_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_left z,common_align _ _ is]
    by_cases l : (UScalar.cast .U8 r : Std.U8) < 15#u8
    · refine ⟨UScalar.cast .U8 r,by simp only [tentative.alignment,bne_self_eq_false,Bool.false_eq_true,ite_false,lift,bind_ok,bind_tc_ok,run,wrap,l,ite_true],?_⟩
      have : (UScalar.cast .U8 r : Std.U8).val < 15 := l
      rw [cast] at this ⊢; rw [Nat.min_eq_left (by omega)]
    · refine ⟨15#u8,by simp only [tentative.alignment,bne_self_eq_false,Bool.false_eq_true,ite_false,lift,bind_ok,bind_tc_ok,run,wrap,l],?_⟩
      have : ¬ (UScalar.cast .U8 r : Std.U8).val < 15 := l
      rw [cast] at this; rw [Nat.min_eq_right (by omega)]; rfl
  · refine ⟨stated,?_,?_⟩
    · have : (stated != 0#u8) = true := by simpa [UScalar.eq_equiv] using z
      simp only [tentative.alignment,this,ite_true]
    · simp [z,MachoLink.commonAlign]

/-! ## All definitions of a name -/

abbrev Definition := bald_macho_link_synthetics.common.Definition

/-- What Bald knows of tentative storage stands for what the claim says of it. If linkers differ on whether the name is hidden, Bald may say either. -/
structure Stands (c : Claim) (d : Definition) : Prop where
  common : c.common = some (d.size.val,2^d.align.val)
  hidden : c.mixed = false → d.private = c.hidden

/-- **One more definition.** -/
theorem add_is {old new : Claim} {a b : Definition} (h : Stands old a) (h' : Stands new b) (text : String) :
    ∃ d r c, tentative.add a b = ok d ∧ Claim.join text old new = .ok (r,c) ∧ Stands c d := by
  have big : ∀ x y : Nat, max (2^x) (2^y) = 2^(max x y) := fun x y => ((pow_right_mono₀ (by omega : 1 ≤ 2)).map_max (a := x) (b := y)).symm
  have sizes : ∀ x y : Std.U64, (x ≥ y) ↔ y.val ≤ x.val := fun _ _ => Iff.rfl
  have aligns : ∀ x y : Std.U32, (x > y) ↔ y.val < x.val := fun _ _ => Iff.rfl
  obtain ⟨oc,ow,oh,om⟩ := old
  obtain ⟨nc,nw,nh,nm⟩ := new
  obtain ⟨hc,hh⟩ := h
  obtain ⟨hc',hh'⟩ := h'
  simp only at hc hh hc' hh'
  subst hc; subst hc'
  have join : Claim.join text ⟨some (a.size.val,2^a.align.val),ow,oh,om⟩ ⟨some (b.size.val,2^b.align.val),nw,nh,nm⟩ = .ok (decide (a.size.val < b.size.val),
      if a.size.val < b.size.val then ⟨some (max a.size.val b.size.val,max (2^a.align.val) (2^b.align.val)),nw,nh,nm⟩
      else if b.size.val < a.size.val then ⟨some (max a.size.val b.size.val,max (2^a.align.val) (2^b.align.val)),ow,oh,om⟩
      else ⟨some (max a.size.val b.size.val,max (2^a.align.val) (2^b.align.val)),ow,oh || nh,om || nm || oh != nh⟩) := rfl
  refine ⟨⟨if b.size ≥ a.size then b.size else a.size,if b.align > a.align then b.align else a.align,if b.size ≥ a.size then b.private else a.private,
    if b.size ≥ a.size then b.object else a.object⟩,_,_,?_,join,?_⟩
  · unfold tentative.add
    by_cases x : b.size ≥ a.size <;> by_cases y : b.align > a.align <;> simp only [x,y,ite_true,ite_false,bind_ok,bind_tc_ok,uncurry]
  · have size : (if b.size ≥ a.size then b.size else a.size).val = max a.size.val b.size.val := by
      by_cases x : b.size ≥ a.size <;> simp only [x,ite_true,ite_false] <;> rw [sizes] at x <;> omega
    have align : (if b.align > a.align then b.align else a.align).val = max a.align.val b.align.val := by
      by_cases x : b.align > a.align <;> simp only [x,ite_true,ite_false] <;> rw [aligns] at x <;> omega
    rw [big]
    by_cases l : a.size.val < b.size.val
    · have x : b.size ≥ a.size := (sizes _ _).mpr (by omega)
      simp only [l,ite_true]
      exact ⟨by simp only [size,align],fun m => by simp only [x,ite_true]; exact hh' m⟩
    · by_cases l' : b.size.val < a.size.val
      · have x : ¬ b.size ≥ a.size := fun x => by have := (sizes _ _).mp x; omega
        simp only [l,l',ite_true,ite_false]
        exact ⟨by simp only [size,align],fun m => by simp only [x,ite_false]; exact hh m⟩
      · have x : b.size ≥ a.size := (sizes _ _).mpr (by omega)
        simp only [l,l',ite_false]
        refine ⟨by simp only [size,align],fun m => ?_⟩
        simp only [x,ite_true]
        simp only [Bool.or_eq_false_iff] at m
        have := hh' m.1.2
        have eq : oh = nh := by simpa using m.2
        rw [this,eq,Bool.or_self]

/-- **All of them.** Bald adds the definitions of the name in the order of the files, and its result stands for the Lean linker's. -/
theorem all_is {lax : Bool} {text : String} : ∀ {es : List (Nat × Offer Claim)} {ds : List Definition}, List.Forall₂ (fun e d => Stands e.2.claim d) es ds →
    ∀ {x : Choice Claim} {a : Definition} {c : Option (Choice Claim)}, Stands x.claim a →
      es.foldlM (contest (if lax then Claim.first else Claim.join) text) (some x) = .ok c →
      ∃ d y, ds.foldlM tentative.add a = ok d ∧ c = some y ∧ Stands y.claim d := by
  intro es ds all
  induction all with
  | nil => intro x a c h ok; cases ok; exact ⟨a,x,rfl,rfl,h⟩
  | @cons e d es ds one _ ih =>
    intro x a c h ok
    obtain ⟨b,r,claim,add,join,stands⟩ := add_is h one text
    have join' : (if lax then Claim.first else Claim.join) text x.claim e.2.claim = .ok (r,claim) := by
      cases lax
      · exact join
      · simp only [ite_true,Claim.first,join]
    obtain ⟨z,step,ok⟩ := CoreLink.bind_ok.mp (by simpa only [List.foldlM_cons] using ok)
    simp only [contest,join',Except.ok.injEq] at step
    subst step
    obtain ⟨d',y,run,cy,s⟩ := ih (x := if r then ⟨e.1,e.2.symbol,claim⟩ else { x with claim }) (a := b) (by cases r <;> exact stands) ok
    exact ⟨d',y,by rw [List.foldlM_cons,add,bind_tc_ok]; exact run,cy,s⟩

#print axioms alignment_is
#print axioms add_is
#print axioms all_is
end MachoTentative
