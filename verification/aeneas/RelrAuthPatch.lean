import RelrAuthStore
import RelrAuthPayload

/-! Data carries its original word, whereas a GOT update reads back
the bytes already present at the mapped offset. Ineligible sites do
not write. The two calls share the production patch routine. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth

def changeAt (s : Slice Std.U8) (i : Nat) (w : Std.U64) (v : Std.I64) (big : Bool) :=
  if fits v then s.val.setSlice! i (wire big (combined w v)).val else s.val

theorem dataPatch (s : Slice Std.U8) (v : Std.I64) (w : Std.U64) (big : Bool)
    (room : 16 ≤ s.val.length) :
    auth.apply s (.Data (data v w)) 24#u64 big ⦃ r t =>
      r = .Ok (fits v) ∧ t.val = changeAt s 8 w v big ⦄ := by
  cases h : fits v
  · simp [auth.apply, patch, Site.address, dataPacks, h, core.bool.Bool.then_some, changeAt]
  simp only [auth.apply, patch, Site.address, dataPacks, h, core.bool.Bool.then_some,
    lift, bind_ok, ↓reduceIte]
  apply WP.spec_bind (wordStore s 8#u64 _ big room)
  rintro ⟨_,t⟩ ⟨rfl,eq⟩
  simp [uncurry, eq, changeAt, h, combined, data, core.result.Result.Insts.CoreOpsTry.branch]

private theorem fromImage (s : Slice Std.U8) (x : Block)
    (image : (s.val.drop 24).take 8 = x.val) :
    ∃ b, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
      s ⟨24#usize,32#usize⟩ = ok (some b) ∧
      core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 b = ok (.Ok x) := by
  have len := congrArg List.length image
  simp at len
  have room : 32 ≤ s.val.length := by omega
  refine ⟨Array.to_slice x, ?_, ?_⟩
  · simp [core.slice.Slice.get, core.slice.index.SliceIndexRangeUsizeSlice.get,
      List.slice, room, image, Array.to_slice]
  · simp [core.array.TryFromArrayCopySlice.try_from, Array.to_slice]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem gotPatch (s : Slice Std.U8) (u : Std.I64) (w : Std.U64) (big : Bool)
    (image : (s.val.drop 24).take 8 = (wire big w).val) :
    auth.apply s (.Got (got 4112#u64 u) true) 24#u64 big ⦃ r t =>
      r = .Ok (fits u) ∧ t.val = changeAt s 24 w u big ⦄ := by
  have len := congrArg List.length image
  simp at len
  obtain ⟨b, get, conv⟩ := fromImage s (wire big w) image
  have gotOk := gotPacks 4112#u64 u true rfl
  cases h : fits u
  · simp [auth.apply, patch, Site.address, gotOk, h, core.bool.Bool.then_some, changeAt]
  have cast : UScalar.cast .Usize 24#u64 = 24#usize := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt] <;> scalar_tac
  have wrap : Std.Usize.wrapping_add 24#usize 8#usize = 32#usize := by
    apply UScalar.eq_of_val_eq
    rw [Std.Usize.wrapping_add_val_eq, Nat.mod_eq_of_lt] <;> first | scalar_tac | rw [UScalar.size_def]; scalar_tac
  simp only [auth.apply, patch, Site.address, gotOk, h, core.bool.Bool.then_some,
    auth.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64Error,
    auth.apply.closure.Insts.CoreOpsFunctionFnOnceTupleU64ResultU64Error.call_once,
    lift, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, Bool.true_and, ↓reduceIte, cast]
  first
  | rw [wrap]
  | apply WP.spec_bind (Std.Usize.add_spec (x := 24#usize) (y := 8#usize) (by scalar_tac))
    intro b hb
    have : b = 32#usize := UScalar.eq_of_val_eq (by scalar_tac)
    subst b
  simp only [bind_ok, get, core.option.Option.ok_or_else, conv, ← apply_ite ok]
  have readBack := readWire big w
  unfold read at readBack
  rw [readBack]
  apply WP.spec_bind (wordStore s 24#u64 _ big (by simp; omega))
  rintro ⟨_,t⟩ ⟨rfl,eq⟩
  simp [uncurry, eq, changeAt, h, combined, got]

#print axioms dataPatch
#print axioms gotPatch
end Relr.Extracted.AuthSites
