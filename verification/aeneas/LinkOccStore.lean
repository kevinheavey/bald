import LinkOccWord

/-! Observe the value passed to the translated relaxed store. A
published record preserves its symbol and length and reads the
observed word at the next phase. -/
open Aeneas Aeneas.Std Result OccData
open OccData.core.sync.atomic
namespace LinkReference.Occurrence
set_option maxHeartbeats 2900000

def watch (x : Occ) (f : Std.U64 → Result Unit) : Occ :=
  { x with identity_or_wrapped := { x.identity_or_wrapped with observe := f } }

def Stores (x : Occ) (id : Std.U32) (word : Std.U64) :=
  ∀ f, Occ.impl.set_local (watch x f) id = f word

theorem Stores.unique {x : Occ} {id : Std.U32} {a b : Std.U64}
    (left : Stores x id a) (right : Stores x id b) : a = b := by
  by_contra ne
  let test := fun w => if w = b then ok () else fail .panic
  have bad := (left test).symm.trans (right test)
  simp [test,ne] at bad

def Published (x : Occ) (id : Std.U32) (y : Occ) :=
  x.sym = y.sym ∧ x.name_len = y.name_len ∧ Stores x id y.identity_or_wrapped.value

theorem store_original (sym n id : Std.U32) (small : n.val < 2^31-1)
    (confirm : Std.U64) (k : Bool) :
    Published (record sym n confirm k) id (record sym n (both 0#u32 id) k) ∧
    Occ.impl.local (record sym n (both 0#u32 id) k) = ok id := by
  refine ⟨⟨rfl,rfl,?_⟩,number ..⟩
  intro f
  have fits : n.val < 2^31 := by omega
  have ne : n ≠ sentinel :=
    fun eq => (Nat.ne_of_lt small) (congrArg UScalar.val eq)
  simp only [Occ.impl.set_local,watch,record,length fits,ite_eq_right ne,bind_ok,
    core.option.Option.is_none,Option.isNone,ite_eq_right (by decide : ¬false = true),
    lift,shifted,AtomicU64Align8U64.impl.store,both]
  rfl

theorem store_side (sym index id : Std.U32) (k : Bool) :
    Published (record sym sentinel (UScalar.cast .U64 index) k) id
      (record sym sentinel (both index id) k) ∧
    Occ.impl.local (record sym sentinel (both index id) k) = ok id ∧
    Occ.impl.name (record sym sentinel (both index id) k) = ok (.Wrapped (UScalar.cast .Usize index)) := by
  have fits : sentinel.val < 2^31 := by decide
  refine ⟨⟨rfl,rfl,?_⟩,number ..,?_⟩
  · intro f
    simp only [Occ.impl.set_local,watch,record,length fits,ite_true,bind_ok,
      core.option.Option.is_none,Option.isNone,AtomicU64Align8U64.impl.load,lift,keep,shifted,
      AtomicU64Align8U64.impl.store,both]
  · simp only [Occ.impl.name,record,length fits,ite_true,bind_ok,
      AtomicU64Align8U64.impl.load,lift,(parts index id).2]

end LinkReference.Occurrence
