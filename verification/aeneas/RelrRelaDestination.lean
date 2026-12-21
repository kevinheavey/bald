import RelrRelaRead

/-! The in-place writer needs the tags and the reserved file offset.
The rebuild calls Image::rela_dyn_in and needs a PT_LOAD mapping.
Extraction projects its ordered packed copies to indexed row reads. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay alloc.vec
open core.iter.traits.iterator

private abbrev callback := Image.rela_dyn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRela

-- The index product is checked in one build and wraps in the other.
set_option linter.unusedSimpArgs false in
private theorem one (s : Bytes) (i : Std.Usize) (h : i.val < s.val.length / 24) :
    callback.call_mut s i = ok (some (readRow s (i.val * 24)), s) := by
  have mx := s.property
  obtain ⟨a, b⟩ := timesSize i 24#usize (by simp; omega)
  have fit : (i.wrapping_mul 24#usize).val + 24 ≤ s.val.length := by simp [b]; omega
  simp [callback, Image.rela_dyn.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionRela.call_mut,
    RELA_SIZE, a, lift, readAt, fit, b, show i.val * 24 + 24 ≤ s.val.length by omega]

def records (img : Image) : Option (Std.U64 × List Rela) := do
  let src ← expected img
  let data ← payload img.parsed.elf src.address.2 src.size.2
  some (src.address.2, readRows data 0 data.val.length)

/-- First matching tags, first load mapping, a checked span, then the
complete rows in order. A partial trailing row is ignored. -/
theorem relaDynEq (img : Image) (fits : FileOffsets img.parsed.elf) :
    img.rela_dyn ⦃ out => out.map (fun (addr, v) => (addr, v.val)) = records img ⦄ := by
  simp only [Image.rela_dyn, Image.Insts.CoreOpsDerefDerefParsedImage.deref,
    core.option.Option.as_ref, bind_ok, records, expected, Option.bind_eq_bind]
  cases img.parsed.dynamic with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some d =>
    simp only [core.option.Try.branch, bind_ok, lift, addrTag, sizeTag, dynamicGet, Option.bind_some]
    cases entry d 7#u64 with
    | none => simp [core.option.FromResidual.from_residual]
    | some a =>
      obtain ⟨_, addr⟩ := a
      cases entry d 8#u64 with
      | none => simp [core.option.FromResidual.from_residual]
      | some z =>
        obtain ⟨_, size⟩ := z
        simp [payload]
        obtain ⟨pos, run, eq⟩ := returned (offsetOf _ addr fits)
        simp only [run, bind_ok, ← eq]
        cases pos with
        | none => simp
        | some off =>
          obtain ⟨part, read, h⟩ := returned (spanSpec img.parsed.elf.data off size)
          simp only [bind_ok, Option.map_some, Option.bind_some, read, ← h]
          cases part with
          | none => simp
          | some s =>
            obtain ⟨n, div, count⟩ := UScalar.div_spec s.len (y := 24#usize) (by simp)
            have hn : n.val = s.val.length / 24 := by simpa using count
            obtain ⟨v, all, vals⟩ := gatherSome callback s (fun i => readRow s (i*24)) n
              (fun i hi => one s i (by omega)) 0#usize n.val [] (by simp) (by simp)
            simp only [bind_ok, RELA_SIZE, div, Iterator.map.default, Iterator.collect.default,
              core.option.FromIteratorOptionVec.from_iter, core.iter.traits.collect.IntoIterator.Blanket.into_iter]
            rw [all]
            simp [vals, hn, readRows, List.range_eq_range']

#print axioms relaDynEq

inductive Destination where
  | reject
  | packedOnly
  | rebuild (rows : List Rela)

def destination (img : Image) (new : List Rela) : Destination :=
  match records img with
  | none => if new.isEmpty then .packedOnly else .reject
  | some (_, rows) => .rebuild rows

def fallback (img : Image) (new : Slice Rela) : Result Destination := do
  let out ← decode.current img new
  match out with
  | .Err _ => ok .reject
  | .Ok none => ok .packedOnly
  | .Ok (some v) => ok (.rebuild v.val)

theorem fallbackEq (img : Image) (new : Slice Rela) (fits : FileOffsets img.parsed.elf) :
    fallback img new = ok (destination img new.val) := by
  obtain ⟨out, run, eq⟩ := returned (relaDynEq img fits)
  unfold fallback destination
  rw [← eq]
  cases out with
  | none =>
    simp [decode.current, run, core.slice.Slice.is_empty, Slice.length]
    split <;> simp_all
  | some pair =>
    obtain ⟨_, _⟩ := pair
    simp [decode.current, run]

#print axioms fallbackEq
end Relr.Extracted.Mixed
