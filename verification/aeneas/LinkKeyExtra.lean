import LinkKeyBases

/-! The hash table tests the confirmation hash and the name length.
Only a vacant bucket takes a new number, after the keyed prefix. -/
open Aeneas Aeneas.Std Result KeyNumbers KeyNumbers.bald_resolve_names
namespace LinkReference.Keys
set_option maxHeartbeats 2500000

structure Stamp where
  confirm : Std.U64
  length : Std.U32
  deriving DecidableEq

def entry (s : Stamp) (n : Nat) : ShardEntry := ⟨s.confirm,s.length,narrow n⟩

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  change x.val < 2^System.Platform.numBits
  have bound : x.val < 2^32 := x.bv.isLt
  rcases System.Platform.numBits_eq with eq|eq <;> rw [eq] <;> omega

theorem wide_eq {x y : Std.U32} : UScalar.cast .Usize x = UScalar.cast .Usize y ↔ x = y := by
  refine ⟨fun eq => UScalar.eq_of_val_eq ?_,by rintro rfl; rfl⟩
  rw [← wide x,← wide y,eq]

def probes (e : ShardEntry) (q : Stamp) : Result Bool := do
  let hash ← ShardEntry.impl.table_hash e
  if hash = q.confirm then
    ShardEntry.impl.matches e q.confirm (UScalar.cast .Usize q.length)
  else ok false

theorem probes_ok (s q : Stamp) (index : Nat) :
    probes (entry s index) q = ok (decide (s = q)) := by
  cases s
  cases q
  simp [probes,entry,ShardEntry.impl.table_hash,ShardEntry.impl.matches,lift,wide_eq]
  split <;> simp_all

theorem fresh_ok (keyed : Std.U32) (n : Nat) (s : Stamp)
    (room : keyed.val + n + 1 < 2^32) :
    fresh_entry keyed (narrow n) s.confirm s.length =
      ok (entry s (keyed.val + n),narrow (n+1)) := by
  have index : keyed + narrow n = ok (narrow (keyed.val + n)) := by
    apply add
    rw [narrow_val (by omega),narrow_val (by omega)]
  have next : narrow n + 1#u32 = ok (narrow (n+1)) := by
    apply add
    rw [narrow_val (by omega),narrow_val (by omega)]
    rfl
  simp only [fresh_entry,bothLiftAdd index,bind_ok,bothLiftAdd next,ShardEntry.impl.new,entry]

end LinkReference.Keys
