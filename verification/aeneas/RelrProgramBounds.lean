import RelrHeaders

/-! Rejection by the extracted program header reader. The first incomplete
entry short-circuits collection. No read beyond it can affect the result. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Reader
open decode core.iter.traits.iterator core.iter.range

private theorem pastEnd (s : Slice Std.U8) (pos width stop : Std.Usize)
    (short : s.val.length < pos.val + width.val)
    (add : Std.Usize.checked_add pos width = some stop) :
    core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨pos, stop⟩ = ok none := by
  have spec := Std.Usize.checked_add_bv_spec pos width
  rw [add] at spec
  have out : ¬stop.val ≤ s.val.length := by have := spec.2.1; omega
  simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get, out]

theorem short16 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 2) :
    u16_at s pos = ok none := by
  cases h : Std.Usize.checked_add pos 2#usize with
  | none => simp [u16_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some stop =>
    have get := pastEnd s _ _ _ short h
    simp [u16_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual, get]

private theorem short32 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 4) :
    u32_at s pos = ok none := by
  cases h : Std.Usize.checked_add pos 4#usize with
  | none => simp [u32_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some stop =>
    have get := pastEnd s _ _ _ short h
    simp [u32_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual, get]

theorem short64 (s : Slice Std.U8) (pos : Std.Usize) (short : s.val.length < pos.val + 8) :
    u64_at s pos = ok none := by
  cases h : Std.Usize.checked_add pos 8#usize with
  | none => simp [u64_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual]
  | some stop =>
    have get := pastEnd s _ _ _ short h
    simp [u64_at, lift, h, core.option.Try.branch, core.option.FromResidual.from_residual, get]

-- There is an eight-byte gap between vaddr and filesz. All other
-- additions are bounded by the end of the previous successful read.
set_option linter.unusedSimpArgs false in
theorem shortSegment (s : Slice Std.U8) (pos : Std.Usize)
    (small : s.val.length + 8 ≤ Std.Usize.max) (short : s.val.length < pos.val + 56) :
    Segment.read s pos = ok none := by
  by_cases h : pos.val + 4 ≤ s.val.length
  case neg =>
    simp [Segment.read, short32 s pos (by omega), core.option.Try.branch, core.option.FromResidual.from_residual]
  obtain ⟨_, rk, _⟩ := read32 s pos h
  simp only [Segment.read, rk, bind_ok, core.option.Try.branch, lift]
  obtain ⟨a4, b4⟩ := plusSize pos 4#usize (by simp; omega)
  simp only [show (4#usize).val = 4 by rfl] at b4
  by_cases fit4 : pos.val + 8 ≤ s.val.length
  case neg =>
    have miss := short32 s (pos.wrapping_add 4#usize) (by omega)
    simp [a4, miss, core.option.FromResidual.from_residual]
  obtain ⟨_, r4, _⟩ := read32 s (pos.wrapping_add 4#usize) (by omega)
  simp [a4, r4]
  obtain ⟨a8, b8⟩ := plusSize pos 8#usize (by simp; omega)
  simp only [show (8#usize).val = 8 by rfl] at b8
  by_cases fit8 : pos.val + 16 ≤ s.val.length
  case neg =>
    have miss := short64 s (pos.wrapping_add 8#usize) (by omega)
    simp [a8, miss, core.option.FromResidual.from_residual]
  obtain ⟨_, r8, _⟩ := read64 s (pos.wrapping_add 8#usize) (by omega)
  simp [a8, r8]
  obtain ⟨a16, b16⟩ := plusSize pos 16#usize (by simp; omega)
  simp only [show (16#usize).val = 16 by rfl] at b16
  by_cases fit16 : pos.val + 24 ≤ s.val.length
  case neg =>
    have miss := short64 s (pos.wrapping_add 16#usize) (by omega)
    simp [a16, miss, core.option.FromResidual.from_residual]
  obtain ⟨_, r16, _⟩ := read64 s (pos.wrapping_add 16#usize) (by omega)
  simp [a16, r16]
  obtain ⟨a32, b32⟩ := plusSize pos 32#usize (by simp; omega)
  simp only [show (32#usize).val = 32 by rfl] at b32
  by_cases fit32 : pos.val + 40 ≤ s.val.length
  case neg =>
    have miss := short64 s (pos.wrapping_add 32#usize) (by omega)
    simp [a32, miss, core.option.FromResidual.from_residual]
  obtain ⟨_, r32, _⟩ := read64 s (pos.wrapping_add 32#usize) (by omega)
  simp [a32, r32]
  obtain ⟨a40, b40⟩ := plusSize pos 40#usize (by simp; omega)
  simp only [show (40#usize).val = 40 by rfl] at b40
  by_cases fit40 : pos.val + 48 ≤ s.val.length
  case neg =>
    have miss := short64 s (pos.wrapping_add 40#usize) (by omega)
    simp [a40, miss, core.option.FromResidual.from_residual]
  obtain ⟨_, r40, _⟩ := read64 s (pos.wrapping_add 40#usize) (by omega)
  simp [a40, r40]
  obtain ⟨a48, b48⟩ := plusSize pos 48#usize (by simp; omega)
  simp only [show (48#usize).val = 48 by rfl] at b48
  have miss := short64 s (pos.wrapping_add 48#usize) (by omega)
  simp [a48, miss, core.option.FromResidual.from_residual]

#print axioms shortSegment

private abbrev mapSegment := headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment
private abbrev rangeIt := IteratorRange StepUsize

private theorem incomplete (s : Slice Std.U8) (base i : Std.Usize)
    (small : s.val.length + 8 ≤ Std.Usize.max) (short : s.val.length < base.val + i.val * 56 + 56) :
    headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment.call_mut (s, base) i =
      ok (none, (s, base)) := by
  simp only [headers.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionSegment.call_mut,
    SEGMENT_SIZE, lift, bind_ok]
  cases eq : Std.Usize.checked_mul i 56#usize with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]; rfl
  | some delta =>
    have mul := Std.Usize.checked_mul_bv_spec i 56#usize
    rw [eq] at mul
    have d : delta.val = i.val * 56 := by simpa using mul.2.1
    simp only [core.option.Try.branch, bind_ok]
    cases h : Std.Usize.checked_add base delta with
    | none => simp [h, core.option.FromResidual.from_residual]; rfl
    | some p =>
      have add := Std.Usize.checked_add_bv_spec base delta
      rw [h] at add
      have e : p.val = base.val + delta.val := add.2.1
      simp [h, shortSegment s p small (by omega)]
      rfl

private theorem stopOnShort (s : Slice Std.U8) (base n : Std.Usize)
    (small : s.val.length + 8 ≤ Std.Usize.max) (short : s.val.length < base.val + n.val * 56)
    (i : Std.Usize) (k : Nat) (acc : List Segment) (len : i.val + k = n.val) (lt : i.val < n.val) :
    core.option.collectVec (IteratorMap rangeIt mapSegment) ⟨⟨i, n⟩, (s, base)⟩ acc = ok none := by
  induction k generalizing i acc with
  | zero => omega
  | succ k ih =>
    obtain ⟨j, hj, step⟩ := nextIndex i n lt
    rw [core.option.collectVec.eq_1]
    by_cases fits : base.val + i.val * 56 + 56 ≤ s.val.length
    · rw [mappedIndex mapSegment (s, base) i n j _ step (headerEntry s base i fits), bind_ok]
      exact ih j _ (by omega) (by omega)
    · rw [mappedIndex mapSegment (s, base) i n j _ step (incomplete s base i small (by omega)), bind_ok]
      rfl

def ProgramOK (s : Slice Std.U8) : Prop :=
  phoff s ≤ Std.Usize.max ∧ (phnum s = 0 ∨ phoff s + phnum s * 56 ≤ s.val.length)

instance (s : Slice Std.U8) : Decidable (ProgramOK s) := by unfold ProgramOK; infer_instance

theorem programBounds (s : Slice Std.U8) (header : 64 ≤ s.val.length)
    (small : s.val.length + 8 ≤ Std.Usize.max) :
    headers s ⦃ out => out.map (·.val) = if ProgramOK s then some (programs s) else none ⦄ := by
  obtain ⟨base, rb, vb⟩ := read64 s 32#usize (by simp; omega)
  obtain ⟨count, rc, vc⟩ := read16 s 56#usize (by simp; omega)
  change base.val = phoff s at vb
  change count.val = phnum s at vc
  simp only [headers, rb, rc, bind_ok, core.option.Try.branch, lift]
  apply WP.spec_bind (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec base)
  rintro r ⟨good, bad⟩
  by_cases off : phoff s ≤ Std.Usize.max
  case neg =>
    rw [bad (by omega)]
    simp [core.result.Result.ok, core.option.FromResidual.from_residual, ProgramOK, off]
  obtain ⟨b, rfl, hb⟩ := good (by omega)
  let n := core.convert.num.FromUsizeU16.from count
  have hn : n.val = phnum s := by simp [n, vc]
  simp only [core.result.Result.ok, bind_ok, Iterator.map.default, Iterator.collect.default,
    core.option.FromIteratorOptionVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  by_cases fits : phnum s = 0 ∨ phoff s + phnum s * 56 ≤ s.val.length
  · obtain ⟨v, run, vals⟩ := gatherSome mapSegment (s, b) (fun i => segment s (b.val+i*56)) n
      (fun i hi => headerEntry s b i (by omega)) 0#usize n.val [] (by simp) (by simp)
    rw [run]
    simp [ProgramOK, off, fits, vals, programs, hn, hb, vb]
  · have run := stopOnShort s b n small (by omega) 0#usize n.val [] (by simp) (by simp; omega)
    rw [run]
    simp [core.option.FromResidual.from_residual, ProgramOK, off, fits]

#print axioms programBounds
end Relr.Extracted.Reader
