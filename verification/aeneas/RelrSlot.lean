import RelrCaller

/-! One local TLS slot edit. The Rust code decides whether to finish,
reject the removal or pass a missing local update to the PLT. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Changes
open decode Edit Reader alloc.vec

def slotKind (m : Machine) (k : SlotKind) : Std.U32 :=
  match k with
  | .Pair => (layout m).1
  | .Offset => (layout m).2.1

def same (s : Std.U64) (k : Std.U32) (r : Rela) :=
  decide (r.offset = s ∧ r.kind = k ∧ r.sym = 0#u32)

theorem sameEq (s : Std.U64) (k : Std.U32) (r : Rela) :
    matches_slot r s k = ok (same s k r) := by
  unfold matches_slot
  split_ifs <;> simp [same, *]

private abbrev kept := edit_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelaBool
private abbrev found := edit_slot.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool

private theorem filterEq (s : Std.U64) (k : Std.U32) :
    relrPure kept (s,k) ∧ relrKey kept (s,k) = fun r => !same s k r := by
  have eq : relrKey kept (s,k) = fun r => !same s k r := by
    funext r
    simp [relrKey, edit_slot.closure, edit_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelaBool.call_mut, sameEq]
  refine ⟨?_,eq⟩
  unfold relrPure
  rw [eq]
  intro r
  simp [edit_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelaBool.call_mut, sameEq]

private theorem findEq (s : Std.U64) (k : Std.U32) :
    relrPure found (s,k) ∧ relrKey found (s,k) = same s k := by
  have eq : relrKey found (s,k) = same s k := by
    funext r
    simp [relrKey, edit_slot.closure_1, edit_slot.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut, sameEq]
  refine ⟨?_,eq⟩
  unfold relrPure
  rw [eq]
  intro r
  simp [edit_slot.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1RelaBool.call_mut, sameEq]

def localPlan (m : Machine) (o : Own) (rs xs : List Rela) : SlotEdit × List Rela :=
  let k := slotKind m o.kind
  let hit := same o.slot k
  match o.change with
  | .Created _ => (.Complete, xs ++ rs)
  | .Removed =>
    let left := xs.filter (fun r => !hit r)
    (if left.length = xs.length then .Missing else .Complete, left)
  | .Existing _ =>
    match rs with
    | [] => (.Complete, xs)
    | r :: _ =>
      let i := xs.findIdx hit
      if i < xs.length then
        (.Complete, xs.modify i (fun x => { x with addend := r.addend }))
      else (.Lazy k r.addend, xs)

noncomputable def localEdit (m : Machine) (o : Own) (rs xs : List Rela) :
    Result (SlotEdit × List Rela) := do
  if h : rs.length ≤ Std.Usize.max ∧ xs.length ≤ Std.Usize.max then
    let kinds ← told m
    let (edit, rows) ← edit_slot o kinds.1 kinds.2.2.1 (Vec.from rs h.1) (Vec.from xs h.2)
    ok (edit, rows.val)
  else fail .panic

private theorem kindsEq (m : Machine) :
    ∃ kinds, told m = ok kinds ∧ kinds.1 = (layout m).1 ∧ kinds.2.2.1 = (layout m).2.1 := by
  cases m <;> simp [told, layout, R_X86_64_DTPMOD64, R_X86_64_TPOFF64,
    R_AARCH64_TLSDESC, R_AARCH64_TLS_TPREL64, R_RISCV_TLS_DTPMOD64, R_RISCV_TLS_TPREL64]

private def isPair : SlotKind → Bool
  | .Pair => true
  | .Offset => false

private theorem pairEq (o : Own) : o.pair = ok (isPair o.kind) := by
  obtain ⟨_,kind,_⟩ := o
  cases kind <;> simp [Own.pair, SlotKind.Insts.CoreCmpPartialEqSlotKind.eq,
    Discriminant.read_discriminant, SlotKind.read_discriminant, isPair]

private theorem kindEq (m : Machine) (kind : SlotKind) :
    (if isPair kind then ok (layout m).1 else ok (layout m).2.1) = ok (slotKind m kind) := by
  cases kind <;> rfl

set_option maxHeartbeats 2000000 in
theorem localEditEq (m : Machine) (o : Own) (rs xs : List Rela)
    (fit : xs.length + rs.length ≤ Std.Usize.max) :
    localEdit m o rs xs = ok (localPlan m o rs xs) := by
  obtain ⟨kinds, run, moduleEq, offsetEq⟩ := kindsEq m
  obtain ⟨s,kind,c⟩ := o
  let k := slotKind m kind
  obtain ⟨pureK, keyK⟩ := filterEq s k
  obtain ⟨pureF, keyF⟩ := findEq s k
  unfold k at pureK keyK pureF keyF
  have bounds : rs.length ≤ Std.Usize.max ∧ xs.length ≤ Std.Usize.max := by omega
  simp only [localEdit, bounds, run, bind_ok, moduleEq, offsetEq, localPlan, edit_slot,
    Own.created, pairEq, kindEq]
  cases c with
  | Created =>
    simp [Vec.Insts.CoreIterTraitsCollectExtend.extend, fit]
  | Removed =>
    unfold kept at pureK keyK
    have eqv (x y : Std.Usize) : x = y ↔ x.val = y.val := ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    simp [Own.removed, Change.Insts.CoreCmpPartialEqChange.eq, Discriminant.read_discriminant,
        Change.read_discriminant, Vec.retain, pureK, keyK, eqv]
    split <;> simp_all
  | Existing a =>
    unfold found at pureF keyF
    cases rs with
    | nil => simp [Own.removed, Change.Insts.CoreCmpPartialEqChange.eq, Discriminant.read_discriminant,
        Change.read_discriminant, core.slice.Slice.first, Vec.deref]
    | cons r rest =>
      simp [Own.removed, Change.Insts.CoreCmpPartialEqChange.eq, Discriminant.read_discriminant,
        Change.read_discriminant, core.slice.Slice.first, Vec.deref, core.slice.Slice.iter,
        core.slice.iter.IteratorSliceIter.position_eq _ _ _ pureF, keyF]

      split
      · rename_i h
        have hit := List.findIdx_lt_length_of_exists h
        let n := Usize.ofNatCore (xs.findIdx (same s (slotKind m kind))) (by scalar_tac)
        have hn : n.val = xs.findIdx (same s (slotKind m kind)) := by simp [n]
        obtain ⟨⟨x,f⟩, step, val, set⟩ := returned
          (Vec.index_mut_usize_spec (Vec.from xs bounds.2) n (by simpa [hn] using hit))
        let _ : Inhabited Rela := ⟨x⟩
        unfold n at step set val
        simp [step, val, set, List.modify_eq_set, h]
      · simp_all

#print axioms localEditEq

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem lazyOffset (base : Std.U64) (i : Std.Usize) (room : i.val * 24 + 16 ≤ Std.Usize.max)
    (small : base.val + (i.val * 24 + 16) < 2^64) :
    lazy_offset base i ⦃ p => p.val = base.val + (i.val * 24 + 16) ⦄ := by
  unfold lazy_offset
  rw [RELA_SIZE]
  step*
  all_goals
    subst_vars
    simp [Std.Usize.wrapping_mul_val_eq, Std.Usize.wrapping_add_val_eq, Std.U64.wrapping_add_val_eq, UScalar.size_def]
    have fits : i.val * 24 + 16 < 2^UScalarTy.Usize.numBits := by scalar_tac
    change i.val * 24 + 16 < 2^System.Platform.numBits at fits
    rw [Nat.mod_eq_of_lt fits]
    exact Nat.mod_eq_of_lt small

end Relr.Extracted.Changes
