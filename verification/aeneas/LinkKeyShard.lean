import LinkKeyDistinct
import LinkKeyMapped

/-! A production resolution shard receives one word-aligned range of
archive keys (possibly empty) and the unkeyed names in encounter order.
Its two sources have disjoint intervals of local numbers. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

structure Shard where
  origin : Nat
  groups : Groups
  extras : List Stamp

inductive Name where
  | key (k : Std.U32)
  | extra (q : Stamp)
  deriving DecidableEq

namespace Shard

def keys (s : Shard) := pop (cells s.groups.val)
def names (s : Shard) := Extra.names s.extras
def size (s : Shard) := s.keys + s.names.length

def Occurs (s : Shard) : Name → Prop
  | .key k =>
    k.val < 2^31 ∧ Covers s.groups s.origin (UScalar.cast .Usize k) ∧
    (cells s.groups.val)[slot s.origin (UScalar.cast .Usize k)]? = some true
  | .extra q => q ∈ s.extras

def ordinal (s : Shard) : Name → Nat
  | .key k => dense 0 s.groups s.origin (UScalar.cast .Usize k)
  | .extra q => s.keys + s.names.idxOf q

def source (s : Shard) : Name → Source
  | .key k => .keyed k
  | .extra q => .mapped (Extra.assigned (narrow s.keys) s.names q)

variable {s : Shard} {x y : Name}

theorem bound (occ : s.Occurs x) : s.ordinal x < s.size := by
  cases x with
  | key k =>
    have bound := (dense_bound 0 occ.2.2).2
    rw [Nat.zero_add] at bound
    exact bound.trans_le (Nat.le_add_right ..)
  | extra q =>
    exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem (Extra.contains occ)) _

theorem injective (hx : s.Occurs x) (hy : s.Occurs y)
    (same : s.ordinal x = s.ordinal y) : x = y := by
  cases x <;> cases y
  · exact congrArg Name.key (wide_eq.mp (distinct hx.2.1 hx.2.2 hy.2.1 hy.2.2 same))
  · have low := (dense_bound 0 hx.2.2).2
    simp only [ordinal,keys] at same
    omega
  · have low := (dense_bound 0 hy.2.2).2
    simp only [ordinal,keys] at same
    omega
  · exact congrArg Name.extra (Extra.idx_unique (Extra.contains hx) (Extra.contains hy)
      (Nat.add_left_cancel same))

structure Installed (s : Shard) (base : Std.U32) (t : Table) : Prop where
  fit : base.val + s.size < 2^32
  view : ∃ part, Built s.groups base.val part ∧ Window t s.origin part

theorem native {base : Std.U32} {t : Table} (ready : s.Installed base t) (occ : s.Occurs x) :
    Numbered t ⟨base,s.source x⟩ (narrow (base.val + s.ordinal x)) := by
  cases x with
  | key k =>
    obtain ⟨part,fit,view⟩ := ready.view
    have num := from_cells (base := base) (initial := 0#u32) (by simpa using fit) view
      occ.1 occ.2.1 occ.2.2
    simpa [source,ordinal,dense] using num
  | extra q =>
    have fit := ready.fit
    rw [size,← Nat.add_assoc] at fit
    have key : (narrow s.keys).val = s.keys := narrow_val (by omega)
    have num := Extra.assigned_id t base (narrow s.keys) (Extra.contains occ) (by rw [key]; exact fit)
    rw [key,Nat.add_assoc] at num
    exact num

end Shard
end LinkReference.Keys
