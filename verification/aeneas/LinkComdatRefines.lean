import ResolveTypes
import LinkComdatMir

open Aeneas Aeneas.Std Result bald_resolve_types
namespace LinkComdat.Extracted

/-- When the shard agrees, the hash table callback must compare both the
confirmation hash and the widened signature length. -/
theorem comparator (shard : Nat) (e c : Std.U64) (m n : Std.U32) :
    same_name e (UScalar.cast .Usize m) c (UScalar.cast .Usize n) =
      ok (Mir.hit ⟨shard, e.val, m.val⟩ ⟨shard, c.val, n.val⟩) := by
  have eq {ty} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  simp [same_name, Mir.hit, eq, beq_iff_eq]
  split <;> simp_all
  exact Bool.eq_iff_iff.mpr (by simp)

#print axioms comparator

end LinkComdat.Extracted
