import MachoFinishDyld
import MachoChained

/-! The encoder of chains is translated twice: on its own, and with the code that calls it. Both are the same function. -/
open Aeneas Aeneas.Std Lean Elab Tactic Meta Result
namespace MachoSlotSame
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
/-- Lets the kernel compare two sides, which it does faster than the elaborator. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_,l,_) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← mkEqRefl l)
  setGoals []


/-! One translation may use a comparison of pairs that the other leaves at its default. -/

theorem unequal {U T : Type} {a : core.cmp.PartialEq U U} {b : core.cmp.PartialEq T T} (ha : ∀ x y, a.ne x y = (a.eq x y >>= fun c => ok !c))
    (hb : ∀ x y, b.ne x y = (b.eq x y >>= fun c => ok !c)) : core.tuple.PartialEqPair.ne a b = fun x y => (core.tuple.PartialEqPair.eq a b x y >>= fun c => ok !c) := by
  funext x y
  unfold core.tuple.PartialEqPair.ne core.tuple.PartialEqPair.eq
  rw [ha,hb]
  simp only [bind_assoc]
  refine congrArg (a.eq x.1 y.1 >>= ·) (funext fun c => ?_)
  cases c <;> simp

theorem less {U T : Type} {a : core.cmp.PartialOrd U U} {b : core.cmp.PartialOrd T T} (hb : ∀ x y, b.lt x y = core.cmp.PartialOrd.lt_body b.partial_cmp x y) :
    core.tuple.PartialOrdPair.lt a b = core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp a b) := by
  funext x y
  unfold core.tuple.PartialOrdPair.lt core.cmp.PartialOrd.lt_body core.tuple.PartialOrdPair.partial_cmp
  simp only [bind_assoc]
  refine congrArg (a.partial_cmp x.1 y.1 >>= ·) (funext fun c => ?_)
  rcases c with _ | c
  · simp
  · cases c <;> simp [hb,core.cmp.PartialOrd.lt_body]

theorem eqs {U T : Type} {a : core.cmp.PartialEq U U} {b : core.cmp.PartialEq T T} (ha : ∀ x y, a.ne x y = (a.eq x y >>= fun c => ok !c))
    (hb : ∀ x y, b.ne x y = (b.eq x y >>= fun c => ok !c)) : bald_macho_finish_dyld.Pair.Insts.CoreCmpPartialEqPair a b = _root_.bald_macho_chained.Pair.Insts.CoreCmpPartialEqPair a b := by
  unfold bald_macho_finish_dyld.Pair.Insts.CoreCmpPartialEqPair _root_.bald_macho_chained.Pair.Insts.CoreCmpPartialEqPair
  first | rfl | rw [unequal ha hb]

theorem ords {U T : Type} {a : core.cmp.Ord U} {b : core.cmp.Ord T} 
    (h1 : ∀ x y, a.partialOrdInst.partialEqInst.ne x y = (a.partialOrdInst.partialEqInst.eq x y >>= fun c => ok !c)) (h2 : ∀ x y, b.partialOrdInst.partialEqInst.ne x y = (b.partialOrdInst.partialEqInst.eq x y >>= fun c => ok !c))
    (h3 : ∀ x y, a.eqInst.partialEqInst.ne x y = (a.eqInst.partialEqInst.eq x y >>= fun c => ok !c)) (h4 : ∀ x y, b.eqInst.partialEqInst.ne x y = (b.eqInst.partialEqInst.eq x y >>= fun c => ok !c))
    (hb : ∀ x y, b.partialOrdInst.lt x y = core.cmp.PartialOrd.lt_body b.partialOrdInst.partial_cmp x y) :
    bald_macho_finish_dyld.Pair.Insts.CoreCmpOrd a b = _root_.bald_macho_chained.Pair.Insts.CoreCmpOrd a b := by
  have e : bald_macho_finish_dyld.Pair.Insts.CoreCmpPartialOrdPair a.partialOrdInst b.partialOrdInst = _root_.bald_macho_chained.Pair.Insts.CoreCmpPartialOrdPair a.partialOrdInst b.partialOrdInst := by
    unfold bald_macho_finish_dyld.Pair.Insts.CoreCmpPartialOrdPair _root_.bald_macho_chained.Pair.Insts.CoreCmpPartialOrdPair
    rw [eqs h1 h2]
    first | rfl | rw [less hb]
  have f : bald_macho_finish_dyld.Pair.Insts.CoreCmpEq a.eqInst b.eqInst = _root_.bald_macho_chained.Pair.Insts.CoreCmpEq a.eqInst b.eqInst := by
    unfold bald_macho_finish_dyld.Pair.Insts.CoreCmpEq _root_.bald_macho_chained.Pair.Insts.CoreCmpEq
    rw [eqs h3 h4]
  unfold bald_macho_finish_dyld.Pair.Insts.CoreCmpOrd _root_.bald_macho_chained.Pair.Insts.CoreCmpOrd
  first
    | rfl
    | (rw [f]; simp only [e]; first | done | rfl | (simp only [less hb]; first | done | rfl))

theorem apart {t : UScalarTy} (x y : UScalar t) : x.val = y.val ↔ x = y := ⟨UScalar.eq_of_val_eq,congrArg _⟩

theorem isame {t : IScalarTy} (x y : IScalar t) : x.val = y.val ↔ x = y := ⟨IScalar.eq_of_val_eq,congrArg _⟩

theorem places : bald_macho_finish_dyld.Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize = _root_.bald_macho_chained.Pair.Insts.CoreCmpOrd core.cmp.OrdU64 core.cmp.OrdUsize :=
  ords (fun x y => by simp [apart]) (fun _ _ => by simp [apart]) (fun _ _ => by simp [apart]) (fun _ _ => by simp [apart]) fun x y => by
    simp only [core.cmp.PartialOrd.lt_body,liftFun2,lift,bind_ok,core.cmp.impls.PartialOrdUsize.lt,core.cmp.impls.PartialOrdUsize.partial_cmp]
    simp [Nat.compare_eq_lt]

theorem keys : bald_macho_finish_dyld.Pair.Insts.CoreCmpEq bald_macho_finish_dyld.bald_macho_chain_encoding.ImportId.Insts.CoreCmpEq core.cmp.EqI64 =
    _root_.bald_macho_chained.Pair.Insts.CoreCmpEq _root_.bald_macho_chained.bald_macho_chain_encoding.ImportId.Insts.CoreCmpEq core.cmp.EqI64 := by
  have := eqs (a := _root_.bald_macho_chained.bald_macho_chain_encoding.ImportId.Insts.CoreCmpEq.partialEqInst) (b := core.cmp.EqI64.partialEqInst) (fun x y => rfl) (fun x y => by simp [isame])
  unfold bald_macho_finish_dyld.Pair.Insts.CoreCmpEq _root_.bald_macho_chained.Pair.Insts.CoreCmpEq
  exact congrArg (fun p : core.cmp.PartialEq (Std.U32 × Std.I64) (Std.U32 × Std.I64) => (⟨p,core.cmp.Eq.assert_fields_are_eq.default ⟨p,fun _ => ok ()⟩⟩ : core.cmp.Eq (Std.U32 × Std.I64))) this

theorem order_same : @bald_macho_finish_dyld.bald_macho_chained.plan.segment_order = @_root_.bald_macho_chained.plan.segment_order := by
  unfold bald_macho_finish_dyld.bald_macho_chained.plan.segment_order
  rw [places]
  kernel_rfl

theorem number_same : @bald_macho_finish_dyld.bald_macho_chained.plan.number = @_root_.bald_macho_chained.plan.number := by
  unfold bald_macho_finish_dyld.bald_macho_chained.plan.number bald_macho_finish_dyld.bald_macho_chained.plan.number_loop bald_macho_finish_dyld.bald_macho_chained.plan.number_loop.body
  rw [keys]
  kernel_rfl

/-- **Both translations of the encoder are the same.** -/
theorem describe_same : @bald_macho_finish_dyld.bald_macho_chained.describe = @_root_.bald_macho_chained.describe := by
  unfold bald_macho_finish_dyld.bald_macho_chained.describe
  rw [order_same,number_same]
  kernel_rfl
#print axioms describe_same

end MachoSlotSame
