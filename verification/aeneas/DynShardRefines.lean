import LayoutBinMergeCore
import DynShardMir

open Aeneas Aeneas.Std Result bald_layout_bin_merge_core
namespace Relr.Dynamic.Shard.Extracted

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

theorem shard (n : Std.Usize) (h : Std.U64) (pos : 0 < n.val) :
    ∃ j : Std.Usize, shard_of n h = ok j ∧ j.val = Mir.shard n.val h.val := by
  let x : Std.U64 := ⟨h.bv.ushiftRight 32⟩
  have shift : h >>> 32#i32 = ok x := by rfl
  have eq : x.val = h.val >>> 32 := by
    change (h.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight]
    rfl
  have small : x.val < 2^32 := by
    have bound : h.val < 2^64 := h.bv.isLt
    rw [eq, Nat.shiftRight_eq_div_pow]
    omega
  obtain ⟨m, sub, hm, _⟩ := returned (Usize.sub_spec (x := n) (y := 1#usize) (by scalar_tac))
  refine ⟨UScalar.cast .Usize x &&& m, ?_, ?_⟩
  · simp only [shard_of, shift, lift, bind_ok, sub]
  · rw [UScalar.val_and, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac), hm, eq]
    simp [Mir.shard]

theorem word (out : Std.U64) (owned : Bool) (bound : out.val < 2^31) :
    ∃ w : Std.U32, dedup_result out owned = ok w ∧ w.val = Mir.word out.val owned := by
  have tag : DEDUP_OWNED = ok 2147483648#u32 := by unfold DEDUP_OWNED; rfl
  have fits : out < core.convert.num.FromU64U32.from 2147483648#u32 := by
    exact bound
  refine ⟨UScalar.cast .U32 out ||| (if owned then 2147483648#u32 else 0#u32), ?_, ?_⟩
  · simp only [dedup_result, tag, lift, bind_ok, massert, ite_eq_left fits]
    cases owned <;> simp
  · rw [UScalar.val_or, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by scalar_tac)]
    cases owned <;> rfl

#print axioms shard
#print axioms word
end Relr.Dynamic.Shard.Extracted
