import LinkKeyLookup

/-! A keyed occurrence temporarily carries a tagged name key.
An unkeyed one already has a shard-local number. The file slot
and the name index must publish the same global number. -/
open Aeneas Aeneas.Std Result KeyNumbers
open KeyNumbers.bald_resolve_names KeyNumbers.bald_resolve_shard_state KeyNumbers.bald_input_types
namespace LinkReference.Keys

theorem mark : bald_resolve_occ.KEYED = ok 0x80000000#u32 := by
  unfold bald_resolve_occ.KEYED
  rfl

theorem tagged (key : Std.U32) : encode_key key = ok (key ||| 0x80000000#u32) := by
  rw [encode_key,mark,bind_ok]

theorem untagged (key : Std.U32) (small : key.val < 2^31) :
    (key ||| 0x80000000#u32) &&& (~~~ 0x80000000#u32) = key := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and,UScalar.val_or]
  change (key.val ||| 2^31) &&& (2^31 - 1) = key.val
  rw [Nat.and_or_distrib_right,Nat.and_two_pow_sub_one_of_lt_two_pow small,
    show (2^31 : Nat) &&& (2^31 - 1) = 0 by decide,Nat.or_zero]

inductive Source where
  | keyed (key : Std.U32)
  | mapped (entry : ShardEntry)

structure Occurrence where
  base : Std.U32
  source : Source

def Numbered (t : Table) (o : Occurrence) (id : Std.U32) : Prop :=
  match o.source with
  | .keyed k => k.val < 2^31 ∧ o.base.val ≤ id.val ∧ Present t (UScalar.cast .Usize k) id
  | .mapped e => o.base.val + e.global_index.val = id.val

def rebase (n base : Std.U32) : Result Std.U32 := do
  let g ← ShardGlobalId.impl.from_u32 n
  let id ← ShardGlobalId.impl.rebase g base
  GlobalId.impl.get id

def publish (t : Table) (o : Occurrence) : Result Std.U32 := do
  let n ← match o.source with
    | .keyed k => do
        let encoded ← encode_key k
        bald_resolve_walk.region.keyed_local encoded o.base t.bases t.words
    | .mapped e => ok e.global_index
  rebase n o.base

def lookup (t : Table) (o : Occurrence) : Result (Option Std.U32) :=
  match o.source with
  | .keyed k => lookup_key t.bases t.words (UScalar.cast .Usize k)
  | .mapped e => do
      let row ← ShardEntry.impl.rebase e o.base
      let id ← ShardEntry.impl.global_index row
      ok (some id)

theorem add {x y id : Std.U32} (eq : x.val + y.val = id.val) : x + y = ok id := by
  obtain ⟨z,call,value⟩ := returned (UScalar.add_spec (x := x) (y := y) (by rw [eq]; scalar_tac))
  rwa [UScalar.eq_of_val_eq (value.trans eq)] at call

theorem rebased {base n id : Std.U32} (eq : base.val + n.val = id.val) :
    rebase n base = ok id := by
  simp [rebase,ShardGlobalId.impl.from_u32,ShardGlobalId.impl.rebase,
    GlobalId.impl.from_u32,GlobalId.impl.get,bothLiftAdd (add eq)]

theorem agreement {t : Table} {o : Occurrence} {id : Std.U32} (number : Numbered t o id) :
    publish t o = ok id ∧ lookup t o = ok (some id) := by
  obtain ⟨base,k | e⟩ := o
  · obtain ⟨small,le,present⟩ := number
    obtain ⟨hit,get⟩ := found present
    obtain ⟨n,sub,hn,_⟩ := returned (UScalar.sub_spec (x := id) (y := base) le)
    have sum : base.val + n.val = id.val := by rw [hn]; exact Nat.add_sub_of_le le
    refine ⟨?_,get⟩
    simp only [publish,tagged,bind_ok,bald_resolve_walk.region.keyed_local,
      mark,lift,untagged k small,hit,bothSub sub,rebased sum]
  · change base.val + e.global_index.val = id.val at number
    have other := add ((Nat.add_comm ..).trans number)
    simp [publish,rebased number,lookup,ShardEntry.impl.rebase,bothLiftAdd other,ShardEntry.impl.global_index]

theorem same_number {t : Table} {a b i j k : Std.U32}
    (ha : Numbered t ⟨a,.keyed k⟩ i) (hb : Numbered t ⟨b,.keyed k⟩ j) :
    i = j := by
  have left := (agreement ha).2
  have right := (agreement hb).2
  simp only [lookup] at left right
  simpa using left.symm.trans right

end LinkReference.Keys
