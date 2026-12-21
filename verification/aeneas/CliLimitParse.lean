import CliLimitKey

/-! The eleven bytes of the key must be available as a Rust string
prefix. An incomplete or split code point cannot hide a match. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliSlot
namespace CliLimit
open bald_args_state
attribute [local implicit_reducible] Str
set_option maxHeartbeats 2200000

private theorem optionalMark (w s : Str) (tail : bytes s = (bytes w).tail) :
    ∃ suffix, (do
      let mark ← core.str.Str.strip_prefix core.str.pattern.PatternChar s '?'
      lift (core.option.Option.unwrap_or mark s)) = ok suffix ∧
      bytes suffix = body (bytes w) := by
  rw [stripByte s '?' 63#u8 (by decide +kernel), bind_ok, tail]
  by_cases q : (bytes w).tail.head? = some 63#u8
  · refine ⟨Str.dropBytes s 1, by simp [q, core.option.Option.unwrap_or, lift],?_⟩
    simp only [body, keyOffset, q, ↓reduceIte, Str.dropBytes, bytes, Slice.from_val]
    change (bytes s).drop 1 = (bytes w).drop 2
    rw [tail]
    cases bytes w <;> simp
  · simp at q
    exact ⟨s,by simp [q, core.option.Option.unwrap_or, lift],
      by simp [body,keyOffset,q,tail]⟩

private theorem edge (w s : Str) (valid : AsciiEdges w)
    (tail : bytes s = body (bytes w)) (yes : hasKey (body (bytes w))) :
    Str.boundary s 11 := by
  have sameDrop : s = Slice.drop w (keyOffset (bytes w)) := by
    rw [same,tail,body]
    simp [bytes]
  have validS : AsciiEdges s := sameDrop.symm ▸ CliDriver.Extracted.drop_edges valid _
  exact validS 10 58#u8 (by rw [← tail] at yes; exact colon _ yes) (by decide +kernel)

def operand (w : Str) : CoffLimit Str := ⟨w,start (bytes w)⟩

theorem parse (w : Str) (valid : AsciiEdges w) :
    CoffLimitSharedAStr.parse w = ok (if matchesKey (bytes w) then some (operand w) else none) := by
  have width : core.str.Str.len (toStr "errorlimit:") = ok 11#usize := by
    rw [core.str.Str.len,Result.ok.injEq,UScalar.eq_equiv]
    decide +kernel
  by_cases head : introduced (bytes w)
  · obtain ⟨s,read,tail⟩ := (introducer w).1 head
    obtain ⟨suffix,mark,rest⟩ := optionalMark w s tail
    have cut := removed w suffix head rest
    simp only [CoffLimitSharedAStr.parse, read, bind_ok, core.option.Try.branch, width]
    rw [← Aeneas.Std.bind_assoc, mark, bind_ok]
    by_cases room : Str.boundary suffix 11
    · simp only [core.str.Str.get, core.str.traits.SliceIndexRangeToUsizeStr, Str.rangeIndex,
        show (11#usize).val = 11 by rfl, room, ↓reduceIte, core.str.Str.split_at, bind_ok,
        eqFold, core.str.Str.len, cut, offset, core.bool.Bool.then_some,
        matchesKey,head,true_and,hasKey,operand]
      simp [bytes, Slice.from_val, rest]
    · have miss := mt (edge w suffix valid rest) room
      simp [core.str.Str.get, core.str.traits.SliceIndexRangeToUsizeStr, Str.rangeIndex,
        room, core.option.FromResidual.from_residual, matchesKey,miss]
  · have read := (introducer w).2 head
    simp [CoffLimitSharedAStr.parse, read, core.option.Try.branch, core.option.FromResidual.from_residual,
      matchesKey,head]

end CliLimit
