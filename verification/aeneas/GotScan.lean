import Straight
import GotRange

/-! The scan after a layout: a GOT load that it clears of needing a slot can
still be written without one after the next layout. -/
open Aeneas Aeneas.Std Result bald_got_reach bald_got_reach.bald_x86_got_relax Got.Range
set_option linter.unusedSimpArgs false

namespace Got.Scan

/-- The margin the scan keeps, which bounds how far a layout moves things. -/
def slack : Int := 2 ^ 24

/-- No slot is needed: the load stays as it is, an absolute target becomes an
    immediate, or the known target is in reach with the margin. -/
def Clear (kind : GotUse) (rtype : Nat) (pic absolute : Bool) (value : Option Std.U64) (a p : Int) : Prop :=
  kind = .Slot ∨ (absolute = true ∧ promise rtype ≠ none ∧ ¬ Arithmetic kind) ∨
    ∃ v ∈ value, settle slack kind rtype pic absolute v.bv.toInt (distance v.bv.toInt a p) ≠ .Slot

private theorem unequal (g : GotReach) :
    core.cmp.PartialEq.ne.trait_default GotReach.Insts.CoreCmpPartialEqGotReach g .Slot = ok (decide (g ≠ .Slot)) := by
  cases g <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    GotReach.Insts.CoreCmpPartialEqGotReach.eq, Discriminant.read_discriminant, GotReach.read_discriminant]

private theorem slotted (k : GotUse) : GotUse.Insts.CoreCmpPartialEqGotUse.eq k .Slot = ok (decide (k = .Slot)) := by
  cases k <;> simp [GotUse.Insts.CoreCmpPartialEqGotUse.eq, Discriminant.read_discriminant, GotUse.read_discriminant]

private theorem known (value : Option Std.U64) (a p : Std.I64) (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) :
    core.option.Option.is_some_and x86_in_reach.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool value
      (a, p, kind, rtype, pic, absolute) = ok (decide (∃ v ∈ value,
        settle slack kind rtype.val pic absolute v.bv.toInt (distance v.bv.toInt a.val p.val) ≠ .Slot)) := by
  cases value with
  | none => simp [core.option.Option.is_some_and]
  | some v =>
    have margin : (16777216#i64 : Std.I64).val = slack := by decide +kernel
    have same : (UScalar.hcast .I64 v : Std.I64).val = v.bv.toInt := by
      change (v.bv.setWidth 64).toInt = _
      rw [BitVec.setWidth_eq]
    simp only [core.option.Option.is_some_and, x86_in_reach.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,
      uncurry, lift, bind_ok, bind_tc_ok, reach_exact 16777216#i64 kind rtype pic absolute _ a p (by rw [margin]; decide),
      unequal, margin, same, Option.mem_some_iff, exists_eq_left']

theorem in_reach_exact (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) (value : Option Std.U64) (a p : Std.I64) :
    ∃ b, x86_in_reach kind rtype pic absolute (value, a, p) = ok b ∧
      (b = true ↔ Clear kind rtype.val pic absolute value a.val p.val) := by
  unfold x86_in_reach Clear
  simp only [uncurry, slotted, known, promised, bind_ok, bind_tc_ok, decide_eq_true_eq]
  cases kind <;> cases absolute <;> cases hq : promise rtype.val <;> simp [Arithmetic]

/-- The displacement moves by at most the margin, and wraps as addresses do. -/
theorem drifts (kind : GotUse) (d d' drift : Int) (small : -slack ≤ drift ∧ drift ≤ slack)
    (moves : d' = (d + drift).bmod (2 ^ 64)) (direct : Direct slack kind d) : Direct 0 kind d' := by
  refine ⟨direct.1, ?_⟩
  obtain ⟨low, high⟩ := direct.2
  simp only [slack] at *
  rw [moves, Int.bmod_eq_of_le (by omega) (by omega)]
  constructor <;> omega

/-- A load that needed no slot by its reach needs none when it is written,
    whichever way the dialect prefers an absolute target. A target that can
    become an immediate must keep its own address. -/
theorem scan_covers (kind : GotUse) (rtype : Std.U32) (pic absolute prefers : Bool) (v v' : Std.U64) (a p p' : Std.I64)
    (drift : Int) (loads : kind ≠ .Slot) (measured : absolute = false ∨ promise rtype.val = none ∨ Arithmetic kind)
    (cleared : x86_in_reach kind rtype pic absolute (some v, a, p) = ok true)
    (small : -slack ≤ drift ∧ drift ≤ slack)
    (moves : distance v'.bv.toInt a.val p'.val = (distance v.bv.toInt a.val p.val + drift).bmod (2 ^ 64))
    (fixed : v' = v ∨ promise rtype.val = none ∨ pic = true) :
    ∃ g, gotpcrel_reach 0#i64 kind rtype pic prefers (UScalar.hcast .I64 v', a, p') = ok g ∧ g ≠ .Slot := by
  have zero : (0#i64 : Std.I64).val = 0 := by decide +kernel
  have same : (UScalar.hcast .I64 v' : Std.I64).val = v'.bv.toInt := by
    change (v'.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq]
  refine ⟨_, reach_exact 0#i64 kind rtype pic prefers _ a p' (by rw [zero]; decide), ?_⟩
  rw [zero, same]
  obtain ⟨b, run, clear⟩ := in_reach_exact kind rtype pic absolute (some v) a p
  rw [run] at cleared
  have yes : b = true := by simpa using cleared
  subst yes
  have near : settle slack kind rtype.val pic absolute v.bv.toInt (distance v.bv.toInt a.val p.val) ≠ .Slot := by
    rcases clear.mp rfl with h | h | ⟨w, is, h⟩
    · exact absurd h loads
    · rcases measured with m | m | m
      · rw [m] at h; exact absurd h.1 (by decide)
      · exact absurd m h.2.1
      · exact absurd m h.2.2
    · cases is; exact h
  have direct := drifts kind (distance v.bv.toInt a.val p.val) _ drift small moves
  generalize distance v.bv.toInt a.val p.val = d at *
  generalize distance v'.bv.toInt a.val p'.val = d' at *
  have constant : ∀ s, Constant slack kind s → Constant 0 kind s := by
    intro s h
    cases kind <;> simp only [Constant, Near, slack] at * <;> omega
  by_cases reaches : Direct 0 kind d'
  · unfold settle
    split
    · simp
    · rw [ite_eq_left reaches]; simp
  · have far : ¬ Direct slack kind d := fun h => reaches (direct h)
    unfold settle at near ⊢
    cases hq : promise rtype.val with
    | none => simp [hq, far] at near
    | some q =>
      cases pic with
      | true => simp [far] at near
      | false =>
        have still : v' = v := by simpa [hq] using fixed
        by_cases c : Constant slack kind v.bv.toInt
        · simp [still, constant _ c, reaches]
        · simp [c, far] at near

/-- GOTPCREL never becomes an immediate, so a `mov` or a call needs its slot
    exactly when its target is unknown or out of reach. -/
theorem legacy_exact (kind : GotUse) (rtype : Std.U32) (pic absolute : Bool) (value : Option Std.U64) (a p : Std.I64)
    (loads : kind ≠ .Slot) (moves : ¬ Arithmetic kind) (legacy : promise rtype.val = none) :
    x86_in_reach kind rtype pic absolute (value, a, p) =
      ok (decide (∃ v ∈ value, Near slack (distance v.bv.toInt a.val p.val))) := by
  obtain ⟨b, run, clear⟩ := in_reach_exact kind rtype pic absolute value a p
  rw [run]
  refine congrArg ok (Bool.eq_iff_iff.mpr (clear.trans ?_))
  simp only [decide_eq_true_eq, Clear, loads, legacy, ne_eq, not_true_eq_false, false_and, and_false, false_or, settle, ite_self]
  constructor <;> rintro ⟨v, is, h⟩ <;> refine ⟨v, is, ?_⟩
  · by_cases k : Near slack (distance v.bv.toInt a.val p.val)
    · exact k
    · simp [Direct, k] at h
  · simp [Direct, moves, h]

#print axioms in_reach_exact
#print axioms scan_covers
#print axioms legacy_exact

end Got.Scan
