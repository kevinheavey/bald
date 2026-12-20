import BaldElfRelr.Funs

/-! First-match semantics of the two slice searches used to locate an ELF64 RELR table. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Reader
open decode

theorem search {T P : Type} (pred : core.ops.function.FnMut P T Bool)
    (p : P) (test : T → Bool) (pureTest : ∀ x, pred.call_mut p x = ok (test x, p))
    (s : Slice T) (i : Nat) (xs : List T) (eq : s.val.drop i = xs) :
    ∃ rest, core.slice.iter.IteratorSliceIter.find pred ⟨s, i⟩ p =
      ok (xs.find? test, rest) := by
  unfold core.slice.iter.IteratorSliceIter.find core.iter.traits.iterator.Iterator.find.default
  induction xs generalizing i with
  | nil =>
    have stop : s.val.length ≤ i := by simpa using eq
    refine ⟨⟨s, i⟩, ?_⟩
    rw [loop.eq_1]
    simp [core.slice.iter.IteratorSliceIter.next,
      Nat.not_lt.mpr stop]
  | cons x xs ih =>
    have lt : i < s.val.length := by
      have := congrArg List.length eq
      simp at this
      omega
    have get : s.val[i] = x := by
      have h : s.val[i]? = some x := by rw [← List.head?_drop, eq]; rfl
      simpa [lt] using h
    have step : core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ =
        ok (some x, ⟨s, i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next, lt]
      exact get
    have tail : s.val.drop (i+1) = xs := by rw [← List.drop_drop, eq]; rfl
    rw [loop.eq_1]
    cases h : test x with
    | true => exact ⟨⟨s, i+1⟩, by simp [step, pureTest, h]⟩
    | false =>
      obtain ⟨rest, recStep⟩ := ih (i+1) tail
      exact ⟨rest, by simpa [step, pureTest, h] using recStep⟩

def entry (d : decode.Dynamic) (tag : Std.U64) : Option (Std.U64 × Std.U64) :=
  (d.entries.val.find? fun e => decide (e.2.tag = tag)).map fun e => (e.1, e.2.value)

theorem dynamicGet (d : decode.Dynamic) (tag : Std.U64) : d.get tag = ok (entry d tag) := by
  obtain ⟨rest, h⟩ := search
    Dynamic.get.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU64DynBool
    tag (fun e => decide (e.2.tag = tag)) (by
      rintro ⟨a, e⟩
      simp [Dynamic.get.closure.Insts.CoreOpsFunctionFnMutTupleShared3Shared1PairU64DynBool.call_mut])
    (alloc.vec.Vec.deref d.entries) 0 d.entries.val (by simp [alloc.vec.Vec.deref])
  unfold Dynamic.get entry
  simp only [core.slice.Slice.iter, bind_ok, h]
  cases d.entries.val.find? (fun e => decide (e.2.tag = tag)) with
  | none => rfl
  | some x => cases x; simp [core.option.Option.map,
      Dynamic.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1PairU64DynPairU64U64.call_once]

def tagsFor (d : decode.Dynamic) : Option (Tags × Std.U64 × Std.U64) := do
  let (a, addr) ← entry d 36#u64
  let (b, size) ← entry d 35#u64
  some (⟨a, b⟩, addr, size)

theorem readTags (d : decode.Dynamic) : Tags.read d = ok (tagsFor d) := by
  have addr : IScalar.hcast .U64 bald_elf_types.DT_RELR = 36#u64 := by
    rw [bald_elf_types.DT_RELR]; rfl
  have size : IScalar.hcast .U64 bald_elf_types.DT_RELRSZ = 35#u64 := by
    rw [bald_elf_types.DT_RELRSZ]; rfl
  unfold Tags.read tagsFor
  simp only [addr, size, lift, bind_ok, dynamicGet]
  cases entry d 36#u64 <;> cases entry d 35#u64 <;>
    simp [core.option.Try.branch, core.option.FromResidual.from_residual] <;> rfl

def covers (addr : Std.U64) (s : Segment) : Bool :=
  if s.kind = 1#u32 then
    if s.vaddr ≤ addr then decide (addr < core.num.U64.saturating_add s.vaddr s.filesz)
    else false
  else false

private theorem testLoad (addr : Std.U64) (s : Segment) :
    Elf.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SegmentBool.call_mut
      addr s = ok (covers addr s, addr) := by
  unfold Elf.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SegmentBool.call_mut covers
  rw [bald_elf_types.PT_LOAD]
  split_ifs <;> simp [lift]

/-- An ELF reader must establish that file offsets in each loadable
segment fit in u64. The virtual end is saturated by Rust. -/
def FileOffsets (elf : Elf) : Prop :=
  ∀ s ∈ elf.segments.val, s.kind = 1#u32 → s.offset.val + s.filesz.val ≤ 2^64

def fileOffset (elf : Elf) (addr : Std.U64) : Option Nat :=
  (elf.segments.val.find? (covers addr)).map fun s => s.offset.val + (addr.val - s.vaddr.val)

/-- Only the first matching load matters. Its entire file extent may
overflow even when the selected byte is representable. -/
def OffsetRoom (segments : List Segment) (addr : Std.U64) : Prop :=
  ∀ s, segments.find? (covers addr) = some s →
    s.offset.val + (addr.val - s.vaddr.val) < 2^64

theorem roomOfBounds (ss : List Segment) (addr : Std.U64)
    (fits : ∀ s ∈ ss, s.kind = 1#u32 → s.offset.val + s.filesz.val ≤ 2^64) :
    OffsetRoom ss addr := by
  intro s found
  have ok := List.find?_some found
  unfold covers at ok
  split at ok <;> try contradiction
  rename_i load
  split at ok <;> try contradiction
  have bound := fits s (List.mem_of_find?_eq_some found) load
  have upper := of_decide_eq_true ok
  have lt : addr.val < s.vaddr.val + s.filesz.val := by
    change addr.val < (BitVec.ofNat 64 (min (UScalar.max .U64) (s.vaddr.val + s.filesz.val))).toNat at upper
    rw [BitVec.toNat_ofNat] at upper
    exact lt_of_lt_of_le upper ((Nat.mod_le _ _).trans (min_le_right _ _))
  have lo : s.vaddr.val ≤ addr.val := by scalar_tac
  omega

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem offsetOfAt (elf : Elf) (addr : Std.U64) (fits : OffsetRoom elf.segments.val addr) :
    elf.offset_of addr ⦃ r => r.map UScalar.val = fileOffset elf addr ⦄ := by
  obtain ⟨rest, h⟩ := search
    Elf.offset_of.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared2SegmentBool
    addr (covers addr) (testLoad addr)
    (alloc.vec.Vec.deref elf.segments) 0 elf.segments.val (by simp [alloc.vec.Vec.deref])
  unfold Elf.offset_of fileOffset
  simp only [core.slice.Slice.iter, bind_ok, h]
  cases found : elf.segments.val.find? (covers addr) with
  | none => simp [core.option.Option.map]
  | some s =>
    have ok := List.find?_some found
    unfold covers at ok
    split at ok <;> try contradiction
    rename_i _load
    split at ok <;> try contradiction
    have bound := fits s found
    have mapped :
        Elf.offset_of.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SegmentU64.call_once
          addr s ⦃ x => x.val = s.offset.val + (addr.val - s.vaddr.val) ⦄ := by
      unfold Elf.offset_of.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SegmentU64.call_once
      step*
      all_goals
        subst_vars
        have lo : s.vaddr.val ≤ addr.val := by scalar_tac
        have high : addr.val < 2^64 := UScalar.hmax addr
        try rw [Std.U64.wrapping_add_val_eq, Std.U64.wrapping_sub_val_eq,
          show UScalar.size .U64 = 2^64 by rw [UScalar.size_def]; rfl,
          show addr.val + (2^64 - s.vaddr.val) = addr.val - s.vaddr.val + 2^64 by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    apply WP.spec_bind mapped
    intro x hx
    simp [hx]

theorem offsetOf (elf : Elf) (addr : Std.U64) (fits : FileOffsets elf) :
    elf.offset_of addr ⦃ r => r.map UScalar.val = fileOffset elf addr ⦄ := by
  exact offsetOfAt elf addr (roomOfBounds _ addr fits)

def window (s : Slice Std.U8) (start size : Nat) : Option (Slice Std.U8) :=
  if h : start + size ≤ s.val.length then
    some (.from ((s.val.drop start).take size) (by
      have := s.property
      simp only [List.length_take, List.length_drop]
      omega))
  else none

theorem spanSpec (s : Slice Std.U8) (start size : Std.U64) :
    decode.span s start size ⦃ r => r = window s start.val size.val ⦄ := by
  have max := s.property
  unfold decode.span window
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec start)
  rintro r ⟨good, bad⟩
  by_cases off : start.val ≤ Std.Usize.max
  case neg =>
    rw [bad (by omega), dite_eq_right (by omega)]
    simp [core.result.Result.ok, core.option.Try.branch, core.option.FromResidual.from_residual]
  obtain ⟨o, rfl, ho⟩ := good off
  simp only [core.result.Result.ok, core.option.Try.branch, bind_ok]
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec size)
  rintro r ⟨okLen, badLen⟩
  by_cases len : size.val ≤ Std.Usize.max
  case neg =>
    rw [badLen (by omega), dite_eq_right (by omega)]
    simp [core.option.FromResidual.from_residual]
  obtain ⟨n, rfl, hn⟩ := okLen len
  simp only [bind_ok, lift]
  have endOk := Std.Usize.checked_add_bv_spec o n
  cases e : Std.Usize.checked_add o n with
  | none =>
    rw [e] at endOk
    change Std.Usize.max < o.val + n.val at endOk
    rw [dite_eq_right (by omega)]
    simp [core.option.FromResidual.from_residual]
  | some stop =>
    rw [e] at endOk
    simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get]
    have val : stop.val = o.val + n.val := endOk.2.1
    split_ifs
    · rw [WP.spec_ok, Option.some.injEq]
      apply Slice.ext
      simp [List.slice, val, ho, hn]
    · omega
    · omega
    · simp

#print axioms offsetOfAt
#print axioms dynamicGet
#print axioms spanSpec
end Relr.Extracted.Reader
