import WasmFrames

/-! The one- and two-byte counts of the original bounded harness are a
special case of the decoder-based DATA rule. In the one-byte case the
next byte is arbitrary, even when it belongs to another section. -/
open Aeneas Aeneas.Std Result names
namespace Wasm.Room

def usedBytes (a : Std.U8) : Nat := if a.val < 128 then 1 else 2

def shortCount (a b : Std.U8) : Nat :=
  a.val % 128 + if a.val < 128 then 0 else 128 * b.val

theorem shortData (out : Out) (image : Bytes) (s : Section)
    (a b : Std.U8) (tail : List Std.U8)
    (front : image.val.drop s.payload.val = a :: b :: tail)
    (last : 128 ≤ a.val → b.val < 128)
    (lo : s.payload.val + usedBytes a ≤ s.end.val) (hi : s.end.val ≤ image.val.length)
    (small : s.end.val - (s.payload.val + usedBytes a) ≤ 4)
    (space : out.val.length + 15 ≤ Std.Usize.max) :
    push_padded true out image s ⦃ r =>
      ∃ c : Std.U32, c.val = shortCount a b ∧
        let rest := image.val.slice (s.payload.val + usedBytes a) s.end.val
        Written out s.id (bytes5 c ++ rest) r ∧
        digits 10 (bytes5 c ++ rest) = (5,some (shortCount a b)) ⦄ := by
  have first : digits 10 (image.val.drop s.payload.val) = (usedBytes a,some (shortCount a b)) := by
    rw [front,digits,usedBytes,shortCount]
    by_cases one : a.val < 128
    · simp [one,Nat.mod_eq_of_lt one]
    · simp only [ite_eq_right one,digits,last (by omega),ite_true,Option.map_some]
  have bound : shortCount a b ≤ Std.U32.max := by
    rw [shortCount,Std.U32.max_eq]
    split <;> scalar_tac
  exact paddedData out image s _ _ first bound lo hi (by rw [Std.U32.max_eq]; omega) (by omega)

#print axioms shortData
end Wasm.Room
