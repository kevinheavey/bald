import Straight
import MachoIncrClear
import RangeGaps

/-! A freed slot is filled wherever the new image wrote nothing. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_incr_clear
open core.iter.traits.iterator
open RangeMerge RangeGaps
namespace ClearSlot
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {F : Type}

abbrev Gaps := IteratorFilterMap (IteratorChain (IteratorTakeWhile (IteratorCopied (IteratorSliceIter Range) (BuiltinCopy Range))
  bald_macho_incr_clear.bald_macho_incr_ranges.Ranges.gaps.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1PairU64U64Bool) (IteratorOnce Range))
  bald_macho_incr_clear.bald_macho_incr_ranges.Ranges.gaps.closure_2.Insts.CoreOpsFunctionFnMutTuplePairU64U64OptionPairU64U64

/-- What a write returns. -/
abbrev Done := core.result.Result Unit bald_failure.Failure

/-- Make each write, given as an address and a length, until one fails. -/
def writes (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done) (fill : F) :
    List (Std.U64 × Std.U64) → Result Done
  | [] => ok (.Ok ())
  | w :: rest => do
    let (done_,fill) ← inst.call_mut fill w
    match done_ with
    | .Ok _ => writes inst fill rest
    | .Err e => ok (.Err e)

/-- A range's start and length. -/
def sized (r : Range) : Std.U64 × Std.U64 := (r.1,core.num.U64.wrapping_sub r.2 r.1)

theorem sized_val (r : Range) (h : r.1.val ≤ r.2.val) : (sized r).2.val = r.2.val - r.1.val := by
  obtain ⟨z,_,w,v⟩ := Straight.minus64 r.2 r.1 h
  change (core.num.U64.wrapping_sub r.2 r.1).val = _
  rw [show core.num.U64.wrapping_sub r.2 r.1 = z from w,v]

/-- The writes are in order, disjoint and never empty, and hit exactly the bytes of `lo..hi` that no range covers. -/
def Clears (covered : List Range) (lo hi : Nat) (ws : List (Std.U64 × Std.U64)) : Prop :=
  (∀ w ∈ ws, 0 < w.2.val) ∧ ws.Pairwise (fun a b => a.1.val + a.2.val ≤ b.1.val) ∧
  ∀ x, (∃ w ∈ ws, w.1.val ≤ x ∧ x < w.1.val + w.2.val) ↔ lo ≤ x ∧ x < hi ∧ ¬ Holds covered x

theorem body_stop (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done) {s t} (stop : Gaps.next s = ok (none,t)) (fill : F) :
    clear_gaps_loop.body inst s fill = ok (done (.Ok ())) := by
  unfold clear_gaps_loop.body
  exact (Straight.pass stop _).trans rfl

private theorem after {α β : Type} (m : Result α) {f g : α → Result β} (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  rw [show f = g from funext h]

theorem body_step (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done) {s t r} (step : Gaps.next s = ok (some r,t))
    (whole : r.1.val ≤ r.2.val) (fill : F) :
    clear_gaps_loop.body inst s fill = (do
      let (done_,fill) ← inst.call_mut fill (sized r)
      match done_ with
      | .Ok _ => ok (cont (t,fill))
      | .Err e => ok (done (.Err e))) := by
  obtain ⟨a,b⟩ := r
  obtain ⟨z,sub,wsub,_⟩ := Straight.minus64 b a whole
  subst wsub
  unfold clear_gaps_loop.body
  refine (Straight.pass step _).trans ?_
  first
  | refine (Straight.pass sub _).trans ?_
  | refine (Straight.pass (x := Std.U64.wrapping_sub b a) rfl _).trans ?_
  refine after (inst.call_mut fill (sized (a,b))) fun ⟨o,g⟩ => ?_
  cases o with
  | Ok u => exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Continue u) rfl _).trans rfl
  | Err e =>
    have residual : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame bald_failure.Failure) (.Err e) =
        ok (.Err e) := by
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,bind_tc_ok]
    exact (Straight.pass (x := core.ops.control_flow.ControlFlow.Break (.Err e : core.result.Result Never bald_failure.Failure)) rfl _).trans ((Straight.pass residual _).trans rfl)

theorem loop_exact (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done) {it} {parts : List Range}
    (yields : Gaps.Yields it parts) (whole : ∀ r ∈ parts, r.1.val ≤ r.2.val) (fill : F) :
    clear_gaps_loop inst it fill = writes inst fill (parts.map sized) := by
  induction yields generalizing fill with
  | nil stop =>
    unfold clear_gaps_loop
    rw [loop.eq_1]
    simp only [body_stop inst stop,bind_ok]
    rfl
  | @cons s t r rest step _ ih =>
    replace ih := fun f => ih (fun r m => whole r (List.mem_cons_of_mem _ m)) f
    unfold clear_gaps_loop at ih ⊢
    rw [loop.eq_1]
    simp only [body_step inst step (whole r List.mem_cons_self),List.map_cons,writes,bind_assoc_eq]
    refine (bind_assoc_eq (inst.call_mut fill (sized r)) _ _).trans (after _ fun ⟨o,g⟩ => ?_)
    cases o with
    | Err e => exact (Straight.pass (x := done (.Err e : Done)) rfl _).trans rfl
    | Ok u => exact (Straight.pass (x := cont (t,g)) rfl _).trans (ih g)

theorem ordered_apart {stop : Nat} (low : Nat) (rows : List Range) (o : Ordered stop low rows) :
    (∀ r ∈ rows, low ≤ r.1.val ∧ r.1.val < r.2.val) ∧ rows.Pairwise (fun a b => a.2.val ≤ b.1.val) := by
  induction rows generalizing low with
  | nil => exact ⟨fun _ m => absurd m List.not_mem_nil,.nil⟩
  | cons r rest ih =>
    obtain ⟨a,b,_,tail⟩ := o
    obtain ⟨here,apart⟩ := ih _ tail
    refine ⟨fun s m => ?_,List.pairwise_cons.mpr ⟨fun s m => (here s m).1,apart⟩⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨a,b⟩
    · have := here s m; omega

/-- `clear_gaps` writes the uncovered bytes of `lo..hi`, and nothing else. -/
theorem clear_gaps_exact (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done) (fill : F)
    (covered : alloc.vec.Vec Range) (proper : Proper covered.val) (lo hi : Std.U64) :
    ∃ ws, Clears covered.val lo.val hi.val ws ∧ clear_gaps inst covered lo hi fill = writes inst fill ws := by
  obtain ⟨it,parts,run,yields,order,cover⟩ := gaps_exact covered proper lo hi
  obtain ⟨here,apart⟩ := ordered_apart _ _ order
  refine ⟨parts.map sized,⟨?_,?_,?_⟩,?_⟩
  · intro w m
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    have := here r mr
    rw [sized_val r (by omega)]; omega
  · refine List.pairwise_map.mpr (apart.imp_of_mem fun {a b} ma _ le => ?_)
    have := here a ma
    rw [sized_val a (by omega)]; change a.1.val + _ ≤ b.1.val; omega
  · intro x
    rw [← cover x]
    constructor
    · rintro ⟨w,m,a,b⟩
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
      have := here r mr
      rw [sized_val r (by omega)] at b
      change r.1.val ≤ x at a
      change x < r.1.val + _ at b
      exact ⟨r,mr,a,by omega⟩
    · rintro ⟨r,m,a,b⟩
      have := here r m
      refine ⟨sized r,List.mem_map_of_mem m,a,?_⟩
      rw [sized_val r (by omega)]; change x < r.1.val + _; omega
  · have run' : bald_macho_incr_clear.bald_macho_incr_ranges.Ranges.gaps covered lo hi = ok it := run
    unfold clear_gaps
    refine (Straight.pass run' _).trans ?_
    exact loop_exact inst yields (fun r m => by have := here r m; omega) fill

/-- What `clear_slot` returns after the writes. -/
def reported (done_ : Done) : core.result.Result Unit Str :=
  match done_ with
  | .Ok _ => .Ok ()
  | .Err _ => .Err (toStr "a freed atom cannot be cleared")

/-- A slot is cleared if its address was freed. A shared one is kept unless the new image starts something there.
Clearing one writes exactly the uncovered bytes of the slot. A slot outside the file or past the address space is an error,
and one that is not cleared is left alone. -/
theorem clear_slot_exact {T1 T2 T3 T4 : Type}
    (inst : core.ops.function.FnMut F (Std.U64 × Std.U64) Done)
    (starts_ : core.ops.function.FnOnce T1 Std.U64 Bool) (cleared_ : core.ops.function.FnOnce T2 Std.U64 Bool)
    (offset_ : core.ops.function.FnOnce T3 Std.U64 (Option Std.U64)) (fill_ : core.ops.function.FnOnce T4 Unit F)
    (atom : bald_macho_incr_state.AtomState) (covered : alloc.vec.Vec Range) (proper : Proper covered.val)
    (starts : T1) (cleared : T2) (offset : T3) (fill : T4) {begins freed : Bool} {place : Option Std.U64} {f : F}
    (hs : starts_.call_once starts atom.addr = ok begins) (hc : cleared_.call_once cleared atom.addr = ok freed)
    (ho : offset_.call_once offset atom.addr = ok place) (hf : fill_.call_once fill () = ok f) :
    ∃ m, clear_slot inst starts_ cleared_ offset_ fill_ atom covered starts cleared offset fill = m ∧
      if freed = true ∧ (atom.shared = true → begins = true) then
        match (generalizing := false) place with
        | none => m = ok (.Err (toStr "a freed atom lies outside the file"))
        | some at_ =>
          if at_.val + atom.slot.val < 2 ^ 64 then
            ∃ ws, Clears covered.val at_.val (at_.val + atom.slot.val) ws ∧
              m = (do let done_ ← writes inst f ws; ok (reported done_))
          else m = ok (.Err (toStr "an old slot overflows"))
      else m = ok (.Ok ()) := by
  refine ⟨_,rfl,?_⟩
  have work : ∀ at_, place = some at_ →
      if at_.val + atom.slot.val < 2 ^ 64 then
        ∃ ws hi, Std.U64.checked_add at_ atom.slot = some hi ∧ Clears covered.val at_.val (at_.val + atom.slot.val) ws ∧
          clear_gaps inst covered at_ hi f = writes inst f ws
      else Std.U64.checked_add at_ atom.slot = none := by
    intro at_ _
    have sum := Std.U64.checked_add_bv_spec at_ atom.slot
    have top : Std.U64.max = 2 ^ 64 - 1 := by scalar_tac
    cases e : Std.U64.checked_add at_ atom.slot with
    | none =>
      rw [e] at sum
      have : Std.U64.max < at_.val + atom.slot.val := sum
      rw [ite_eq_right (by omega)]
    | some hi =>
      rw [e] at sum
      have v : hi.val = at_.val + atom.slot.val := sum.2.1
      have := hi.hmax
      change hi.val < 2 ^ 64 at this
      rw [ite_eq_left (by omega)]
      obtain ⟨ws,ok_,run⟩ := clear_gaps_exact inst f covered proper at_ hi
      rw [v] at ok_
      exact ⟨ws,hi,rfl,ok_,run⟩
  unfold clear_slot
  rw [hs,hc]
  simp only [bind_ok,ho,hf]
  cases atom.shared <;> cases begins <;> cases freed <;> simp only [bind_ok,ite_true,ite_false,Bool.false_eq_true,false_and,true_and,
    imp_self,forall_const,IsEmpty.forall_iff,and_false,and_true,reduceCtorEq] <;>
  · cases place with
    | none =>
      simp only [core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact (Straight.pass rfl _).trans rfl
    | some at_ =>
      have w := work at_ rfl
      simp only [core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,lift]
      split at w
      · rename_i fits
        obtain ⟨ws,hi,add,clears,run⟩ := w
        rw [ite_eq_left fits]
        refine ⟨ws,clears,?_⟩
        simp only [add,bind_ok,run]
        refine after _ fun d => ?_
        cases d <;> simp only [core.result.Result.map_err,
          clear_slot.closure.Insts.CoreOpsFunctionFnOnceTupleFailureShared2Str.call_once,reported,bind_tc_ok]
      · rename_i far
        rw [ite_eq_right far,w]
        simp only [core.option.Option.ok_or,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact (Straight.pass rfl _).trans rfl

#print axioms clear_gaps_exact
#print axioms clear_slot_exact

end ClearSlot
