import CliLimitParse

/-! Splitting a stored spelling excludes the colon and preserves the
entire value. Apply this to a borrowed argument or an owned copy. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliSlot
namespace CliLimit
open bald_args_state
attribute [local implicit_reducible] Str

def original (w : Str) : Str := Str.takeBytes w ((start (bytes w)).val - 1)
def value (w : Str) : Str := Str.dropBytes w (start (bytes w)).val

theorem parts {T : Type} (view : core.convert.AsRef T Str) (stored : T)
    {w : Str} (read : view.as_ref stored = ok w) (valid : AsciiEdges w) (hit : matchesKey (bytes w)) :
    CoffLimit.parts view ⟨stored,start (bytes w)⟩ = ok (original w,value w) := by
  have nonzero : (1#usize).val ≤ (start (bytes w)).val := by
    unfold start
    split <;> decide +kernel
  obtain ⟨k,sub,eq,_⟩ := CliTrie.returned (UScalar.sub_spec nonzero)
  change k.val = (start (bytes w)).val - 1 at eq
  obtain ⟨before,after⟩ := endpoints w valid hit
  simp only [CoffLimit.parts, read, bind_ok, sub, core.str.traits.Str.index,
    core.str.traits.SliceIndexRangeToUsizeStr, core.str.traits.SliceIndexRangeFromUsizeStr,
    Str.rangeIndex, core.str.Str.split_at, eq, before, after, ↓reduceIte]
  rfl

theorem borrowed (w : Str) (valid : AsciiEdges w) (hit : matchesKey (bytes w)) :
    CoffLimit.parts (core.convert.AsRefShared core.convert.AsRefStr) (operand w) =
      ok (original w,value w) :=
  parts _ w rfl valid hit

theorem partition (w : Str) (hit : matchesKey (bytes w)) :
    bytes w = bytes (original w) ++ 58#u8 :: bytes (value w) := by
  have hc := colon _ hit.2
  have position : (start (bytes w)).val = (keyOffset (bytes w)).val + 10 + 1 := by
    unfold start keyOffset
    split <;> rfl
  simp only [body,List.getElem?_drop] at hc
  simp only [original,value,bytes,position,Str.takeBytes,Str.dropBytes,Slice.from_val,
    Nat.add_sub_cancel]
  have combine := List.take_append_drop ((keyOffset (bytes w)).val + 10) (bytes w)
  rw [List.drop_eq_getElem?_toList_append, hc] at combine
  exact combine.symm

end CliLimit
