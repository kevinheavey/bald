import CliLimit.Funs
import CliValidateCoff
import CliPrefixRefines

/-! Match one slash or dash, an optional question mark and the
case-insensitive key `errorlimit:`. The original bytes on either side
of the colon are retained even for an invalid value. -/
open Aeneas Aeneas.Std Result CliText CliNumeric CliSlot
namespace CliLimit

attribute [local implicit_reducible] Str
set_option maxHeartbeats 1800000

def keyOffset (xs : Key) : Std.Usize :=
  if xs.tail.head? = some 63#u8 then 2#usize else 1#usize

def start (xs : Key) : Std.Usize :=
  if xs.tail.head? = some 63#u8 then 13#usize else 12#usize

def body (xs : Key) := xs.drop (keyOffset xs).val

def hasKey (xs : Key) := foldCase (xs.take 11) = foldCase (bytes (toStr "errorlimit:"))

def matchesKey (xs : Key) : Prop := introduced xs ∧ hasKey (body xs)

instance (xs : Key) : Decidable (matchesKey xs) := by
  unfold matchesKey introduced hasKey
  infer_instance

theorem colon (xs : Key) (h : hasKey xs) : xs[10]? = some 58#u8 := by
  have last : (foldCase (xs.take 11))[10]? = some 58 := h ▸ (by decide +kernel)
  simp only [foldCase, List.getElem?_map, List.getElem?_take, show 10 < 11 by decide, ↓reduceIte,
    Option.map_eq_some_iff] at last
  obtain ⟨b, hit, eq⟩ := last
  rw [hit, Option.some.injEq, UScalar.eq_equiv]
  change b.val = 58
  split at eq <;> omega

private theorem letter (xs : Key) (h : hasKey xs) :
    ∃ b, xs[9]? = some b ∧ b.val < 128 := by
  have last : (foldCase (xs.take 11))[9]? = some 116 := h ▸ (by decide +kernel)
  simp only [foldCase, List.getElem?_map, List.getElem?_take, show 9 < 11 by decide, ↓reduceIte,
    Option.map_eq_some_iff] at last
  obtain ⟨b, hit, eq⟩ := last
  exact ⟨b, hit, by split at eq <;> omega⟩

theorem endpoints (w : Str) (valid : AsciiEdges w) (hit : matchesKey (bytes w)) :
    Str.boundary w ((start (bytes w)).val - 1) ∧ Str.boundary w (start (bytes w)).val := by
  obtain ⟨b,hb,ascii⟩ := letter _ hit.2
  have hc := colon _ hit.2
  simp only [body,List.getElem?_drop] at hb hc
  have before := valid _ _ hb ascii
  have after := valid _ _ hc (by decide +kernel)
  unfold start
  unfold keyOffset at before after
  split <;> rename_i h <;> simp only [h, ↓reduceIte] at before after <;> exact ⟨before,after⟩

theorem offset (xs : Key) : keyOffset xs + 11#usize = ok (start xs) := by
  obtain ⟨z,add,val⟩ := CliTrie.returned (Usize.add_spec (x := keyOffset xs) (y := 11#usize)
    (by unfold keyOffset; split <;> scalar_tac))
  rw [add,Result.ok.injEq,UScalar.eq_equiv,val]
  unfold keyOffset start
  split <;> rfl

theorem removed (w s : Str) (head : introduced (bytes w)) (rest : bytes s = body (bytes w)) :
    Slice.len w - Slice.len s = ok (keyOffset (bytes w)) := by
  have enough : (keyOffset (bytes w)).val ≤ (bytes w).length := by
    unfold introduced at head
    unfold keyOffset
    cases hw : bytes w with
    | nil => simp [hw] at head
    | cons a bs =>
      cases bs with
      | nil => exact Nat.le_refl 1
      | cons b bs =>
        split
        · change 2 ≤ (a :: b :: bs).length
          simp
        · change 1 ≤ (a :: b :: bs).length
          simp
  have length : (Slice.len s).val = (Slice.len w).val - (keyOffset (bytes w)).val := by
    change (bytes s).length = (bytes w).length - _
    rw [rest, body, List.length_drop]
  obtain ⟨z,h,e,_⟩ := CliTrie.returned (UScalar.sub_spec (x := Slice.len w) (y := Slice.len s) (by omega))
  rw [h]
  change (keyOffset (bytes w)).val ≤ (Slice.len w).val at enough
  exact congrArg ok (UScalar.eq_of_val_eq (by omega))

end CliLimit
