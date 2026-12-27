import LinkOccLength

/-! Before local numbering, the original occurrence exposes precisely
its symbol, confirmation word and byte length. Wrapped occurrences
use the same key flag with a side-table index instead. -/
open Aeneas Aeneas.Std Result OccData
open OccData.core.sync.atomic
namespace LinkReference.Occurrence
set_option maxHeartbeats 2600000

def record (sym n : Std.U32) (word : Std.U64) (k : Bool) : Occ :=
  ⟨sym,tag n k,⟨word,fun _ => ok ()⟩⟩

variable {n : Std.U32}

theorem read_key (sym : Std.U32) (small : n.val < 2^31) (word : Std.U64) (k : Bool) :
    Occ.impl.keyed (record sym n word k) = ok k := by
  simp only [Occ.impl.keyed,record,keyed,bind_ok,lift,tagged small]

-- Only the checked translation tests the sentinel before construction.
attribute [local simp] wrapped massert in
theorem original (sym : Std.U32) (small : n.val < 2^31-1) (confirm : Std.U64) (k : Bool) :
    Occ.impl.original sym n confirm k = ok (record sym n confirm k) ∧
    Occ.impl.keyed (record sym n confirm k) = ok k ∧
    Occ.impl.name (record sym n confirm k) = ok (.Original (UScalar.cast .Usize n) confirm) := by
  have fits : n.val < 2^31 := by omega
  have lt : n.val < sentinel.val := small
  have ne : n ≠ sentinel := fun same => (Nat.ne_of_lt lt) (congrArg UScalar.val same)
  refine ⟨?_,read_key _ fits _ _,?_⟩
  · simp [Occ.impl.original,make fits,AtomicU64Align8U64.impl.new,record, *]
  · simp only [Occ.impl.name,record,length fits,ite_eq_right ne,bind_ok,AtomicU64Align8U64.impl.load]

-- This rejection requires the Rust debug assertion. With assertions disabled
-- even the sentinel length constructs a record, which decodes as wrapped.
theorem reserved (sym : Std.U32) (large : 2^31-1 ≤ n.val) (confirm : Std.U64) (k : Bool) :
    Occ.impl.original sym n confirm k = fail .assertionFailure := by
  have no : ¬n.val < sentinel.val := Nat.not_lt.mpr large
  simp [Occ.impl.original,wrapped,massert,no]

theorem side_table (sym index : Std.U32) (k : Bool) :
    let word := UScalar.cast .U64 index
    Occ.impl.wrapped sym index k = ok (record sym sentinel word k) ∧
    Occ.impl.keyed (record sym sentinel word k) = ok k ∧
    Occ.impl.name (record sym sentinel word k) = ok (.Wrapped (UScalar.cast .Usize index)) := by
  have fits : sentinel.val < 2^31 := by decide
  have round : UScalar.cast .U32 (UScalar.cast .U64 index) = index := by
    apply UScalar.eq_of_val_eq
    scalar_tac
  refine ⟨?_,read_key _ fits _ _,?_⟩
  · simp [Occ.impl.wrapped,wrapped,make fits,lift,AtomicU64Align8U64.impl.new,record]
  · simp only [Occ.impl.name,record,length fits,ite_true,bind_ok,
      AtomicU64Align8U64.impl.load,lift,round]

end LinkReference.Occurrence
