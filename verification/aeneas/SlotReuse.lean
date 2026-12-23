import PeIncrGaps
import Straight
import ScanOn

/-! When a section that an edit rebuilt can stay in its old slot. -/
open Aeneas Aeneas.Std Result bald_pe_incr_gaps bald_pe_incr_model
namespace SlotReuse
set_option linter.unusedSimpArgs false

/-- A pinned definition that moves leaves a jump at its old address, so the slot must not cover that. -/
def Clear (pins : List (Std.U64 × Std.U64)) (start capacity : Nat) : Prop :=
  ∀ p ∈ pins, p.2.val = start + p.1.val ∨ ¬ (start ≤ p.2.val ∧ p.2.val < start + capacity)

/-- The slot has room, is aligned, displaces no pin and has its bytes in the file. An empty slot still has an address. -/
def Usable (r : reuse.Request) (s : SectionState) : Prop :=
  r.size.val ≤ s.capacity.val ∧ (r.rva.val + s.off.val) % r.align.val = 0 ∧
    Clear r.pins.val (r.rva.val + s.off.val) (max s.capacity.val 1) ∧ (r.bss = true ∨ s.off.val + r.size.val ≤ r.raw.val)

instance (pins : List (Std.U64 × Std.U64)) (start capacity : Nat) : Decidable (Clear pins start capacity) := by unfold Clear; infer_instance
instance (r : reuse.Request) (s : SectionState) : Decidable (Usable r s) := by unfold Usable; infer_instance

/-- `order` says if the section's place among those with a `$` suffix allows the address. It is asked last. -/
theorem reuse_exact {σ : Type} [Foreign σ] {T : Type} (inst : core.ops.function.FnOnce T Std.U64 Bool) (r : reuse.Request) (s : SectionState) (ask : T)
    (order : Std.U64 → Bool) (pure : ∀ x, inst.call_once ask x = ok (order x))
    (fits : r.rva.val + s.off.val + max s.capacity.val 1 ≤ Std.U64.max)
    (symbols : ∀ p ∈ r.pins.val, r.rva.val + s.off.val + p.1.val ≤ Std.U64.max) :
    ∃ start : Std.U64, start.val = r.rva.val + s.off.val ∧
      reuse.Request.can_reuse inst r s ask = ok (decide (Usable r s) && order start) := by
  obtain ⟨start,add,wrap,sv⟩ := Straight.plus64 r.rva s.off (by omega)
  refine ⟨start,sv,?_⟩
  have big : (core.cmp.impls.OrdU64.max s.capacity 1#u64).val = max s.capacity.val 1 := core.cmp.impls.OrdU64.max_val ..
  have clear : reuse.Request.clear r start (core.cmp.impls.OrdU64.max s.capacity 1#u64) =
      ok (decide (Clear r.pins.val start.val (max s.capacity.val 1))) := by
    generalize core.cmp.impls.OrdU64.max s.capacity 1#u64 = room at big ⊢
    obtain ⟨e,add,wrap,ev⟩ := Straight.plus64 start room (by omega)
    obtain ⟨j,run⟩ := ScanOn.all reuse.Request.clear.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool (start,room)
      (fun p => decide (p.2.val = start.val + p.1.val ∨ ¬ (start.val ≤ p.2.val ∧ p.2.val < start.val + max s.capacity.val 1))) r.pins (by
        rintro ⟨value,rva⟩ hp
        obtain ⟨m,madd,mwrap,mv⟩ := Straight.plus64 start value (by have := symbols _ hp; rw [sv]; exact this)
        dsimp only [reuse.Request.clear.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool]
        unfold reuse.Request.clear.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairU64U64Bool.call_mut
        simp only [madd,mwrap,add,wrap,lift,bind_ok,uncurry,ScanOn.within,UScalar.eq_equiv,ev,mv,big]
        by_cases x : rva.val = start.val + value.val <;> simp [x])
    unfold reuse.Request.clear
    simp only [core.slice.Slice.iter,run,bind_ok,uncurry]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,decide_eq_true_eq,Clear]
  have backed : reuse.Request.in_file r s.off = ok (decide (r.bss = true ∨ s.off.val + r.size.val ≤ r.raw.val)) := by
    unfold reuse.Request.in_file
    cases r.bss
    · have h := Std.U64.checked_add_bv_spec s.off r.size
      cases e : Std.U64.checked_add s.off r.size with
      | none =>
        rw [e] at h
        have := r.raw.hBounds
        have h : Std.U64.max < s.off.val + r.size.val := h
        have := r.raw.hBounds
        simp [e,lift,core.option.Option.is_some_and]
        have : r.raw.val ≤ Std.U64.max := by scalar_tac
        omega
      | some z =>
        rw [e] at h
        have zv : z.val = s.off.val + r.size.val := h.2.1
        simp [e,lift,core.option.Option.is_some_and,reuse.Request.in_file.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,← zv]
    · simp [reuse.Request.in_file]
  have even : core.num.U64.is_multiple_of start r.align = ok (decide ((r.rva.val + s.off.val) % r.align.val = 0)) := by
    rw [← sv]
    change ok (start.val % r.align.val == 0) = _
    rfl
  unfold reuse.Request.can_reuse
  simp only [add,wrap,lift,bind_ok,even,clear,backed,pure]
  have le : (r.size ≤ s.capacity) = (r.size.val ≤ s.capacity.val) := rfl
  rw [sv]
  unfold Usable
  by_cases a : r.size.val ≤ s.capacity.val
  · by_cases b : (r.rva.val + s.off.val) % r.align.val = 0
    · by_cases c : Clear r.pins.val (r.rva.val + s.off.val) (max s.capacity.val 1)
      · by_cases d : r.bss = true ∨ s.off.val + r.size.val ≤ r.raw.val <;> simp [le,a,b,c,d]
      · simp [le,a,b,c]
    · simp [le,a,b]
  · simp [le,a]

#print axioms reuse_exact
end SlotReuse
