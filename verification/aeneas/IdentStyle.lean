import IdentLiteral
import CliText

/-! The style names are opaque tags. This proof is only about selecting
a tag or decoding a literal, before any output file exists. -/
open Aeneas Aeneas.Std Result ident
namespace Wasm.Identifier

abbrev Selection := core.result.Result (Option BuildId) StyleError

def HexResult (xs : Octets) : Selection → Prop
  | .Ok (some (.Hex v)) => Literal xs v.val
  | .Err (.InvalidHex s) => FirstBad xs s.val
  | _ => False

def Meaning (s : Str) (r : Selection) : Prop :=
  if s = toStr "none" then r = .Ok none
  else if s = toStr "fast" then r = .Ok (some .Fast)
  else if s = toStr "sha1" ∨ s = toStr "tree" then r = .Ok (some .Sha1)
  else if s = toStr "uuid" then r = .Ok (some .Uuid)
  else if [48#u8,120#u8] <+: CliText.bytes s then HexResult ((CliText.bytes s).drop 2) r
  else r = .Err (.Unknown s)

def raw (s : Str) : Slice Std.U8 := s

theorem asBytes (s : Str) : core.str.Str.as_bytes s = ok (raw s) := rfl

theorem rest (s : Slice Std.U8) (h : [48#u8,120#u8] <+: s.val) :
    ∃ t, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s {start := 2#usize} = ok t ∧
      t.val = s.val.drop 2 := by
  have len : 2 ≤ s.val.length := h.length_le
  have spec := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
    ⟨2#usize⟩ s len
  rw [Slice.index_SliceIndexRangeFromUsizeSliceInst]
  cases run : core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨2#usize⟩ s <;>
    simp_all

theorem style (s : Str) :
    ∃ r, BuildId.parse s = ok r ∧ Meaning s r := by
  have marker : CliText.bytes (toStr "0x") = [48#u8,120#u8] := by decide +kernel
  simp only [BuildId.parse,Meaning,core.str.traits.PartialEqStr.eq,bind_ok,decide_eq_true_eq,
    CliText.starts,marker,List.isPrefixOf_iff_prefix,ite_or]
  split
  · exact ⟨_,rfl,rfl⟩
  split
  · exact ⟨_,rfl,rfl⟩
  split
  · exact ⟨_,rfl,rfl⟩
  split
  · exact ⟨_,rfl,rfl⟩
  split
  · exact ⟨_,rfl,rfl⟩
  split
  · rename_i h
    obtain ⟨t,read,eq⟩ := rest (raw s) h
    obtain ⟨r,run,out⟩ := literal t
    change t.val = (CliText.bytes s).drop 2 at eq
    rw [← eq]
    simp only [asBytes,bind_ok,read,run]
    cases r with
    | Ok v =>
      obtain ⟨bs,lit,bytes⟩ := out
      refine ⟨.Ok (some (.Hex v)),?_,?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch]
      · simpa [HexResult,bytes] using lit
    | Err e =>
      refine ⟨.Err e,?_,?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      · cases e <;> exact out
  · exact ⟨_,rfl,rfl⟩

#print axioms style

end Wasm.Identifier
