import LinkBatchCarry

/-! Only the keyed path reads a temporary file slot. The other
path loads the shard-local ID previously stored in the occurrence
by the unkeyed scan. Both paths recover the same local ordinal used
to index the shard's region of globals. -/
open Aeneas Aeneas.Std Result OccData KeyNumbers.bald_resolve_names
namespace LinkReference.Batch
set_option maxHeartbeats 3600000

def loadLocal (t : Keys.Table) (base : Std.U32) (slots : List (Option Std.U32)) (i : Nat)
    (o : Occ) : Result Std.U32 := do
  let keyed ← Occ.impl.keyed o
  if keyed then
    match slots[i]? with
    | some (some word) => KeyNumbers.bald_resolve_walk.region.keyed_local word base t.bases t.words
    | _ => fail .panic
  else Occ.impl.local o

def Assigned (s : Keys.Shard) (nm : Keys.Name) (o after : Occ) :=
  match s.source nm with
  | .keyed _ => after = o
  | .mapped e => ∃ id, ShardEntry.impl.global_index e = ok id ∧
      Occurrence.Published o id after ∧ Occ.impl.local after = ok id

variable {s : Keys.Shard} {t : Keys.Table} {base k len : Std.U32}
    {slots : List (Option Std.U32)} {i : Nat} {q : Keys.Label}

private theorem from_key (installed : s.Installed base t) (occ : s.Occurs (.key k))
    (slot : slots[i]? = some (some (k ||| 0x80000000#u32)))
    {o : Occ} (keyed : Occ.impl.keyed o = ok true) :
    ∃ v, loadLocal t base slots i o = ok v ∧ v.val = s.ordinal (.key k) := by
  let id := Keys.narrow (base.val + s.ordinal (.key k))
  obtain ⟨small,le,hit⟩ := Keys.Shard.native installed occ
  obtain ⟨found,_⟩ := Keys.found hit
  obtain ⟨v,sub,val,_⟩ := Keys.returned (UScalar.sub_spec (x := id) (y := base) le)
  have bound := Keys.Shard.bound occ
  have space := installed.fit
  refine ⟨v,?_,?_⟩
  · rw [loadLocal,keyed,bind_ok,ite_eq_left (rfl : true = true),slot]
    -- The key's global ID is at least the shard base, so the checked
    -- difference also determines the wrapping result of keyed_local.
    unfold id at sub
    simp only [KeyNumbers.bald_resolve_walk.region.keyed_local,Keys.mark,lift,bind_ok,
      Keys.untagged k small,found,Keys.bothSub sub]
  · rw [val,show id.val = base.val + s.ordinal (.key k) from Keys.narrow_val (by omega),
      Nat.add_sub_cancel_left]

private theorem from_entry (installed : s.Installed base t)
    {stamp : Keys.Stamp} (occ : s.Occurs (.extra stamp)) :
    let e := Keys.Extra.assigned (Keys.narrow s.keys) s.names stamp
    ShardEntry.impl.global_index e = ok e.global_index ∧ e.global_index.val = s.ordinal (.extra stamp) := by
  have small := Keys.Shard.bound occ
  have fit := installed.fit
  rw [Keys.Shard.ordinal] at small
  refine ⟨rfl,?_⟩
  simp only [Keys.Extra.assigned,Keys.entry,Keys.Shard.ordinal]
  rw [Keys.narrow_val (n := s.keys) (by omega),Keys.narrow_val (by omega)]

theorem assigned_local (installed : s.Installed base t) (occ : s.Occurs q.symbol)
    (slot : slots[i]? = some (carried q)) (pos : Std.U32) (small : len.val < 2^31-1)
    (confirm : Std.U64) :
    ∃ after v, Assigned s q.symbol (Occurrence.record pos len confirm (keyBit q)) after ∧
      after.sym = pos ∧ (∃ word, Occ.impl.name after = ok (.Original (UScalar.cast .Usize len) word)) ∧
      loadLocal t base slots i after = ok v ∧ v.val = s.ordinal q.symbol := by
  obtain ⟨shard,k | stamp⟩ := q
  · have nonzero : k ≠ 0#u32 := by
      have lo := occ.2.1.1
      rw [Keys.wide] at lo
      intro zero
      rw [zero] at lo
      exact Nat.not_lt_zero _ lo
    have bit : (k != 0#u32) = true := bne_iff_ne.mpr nonzero
    simp only [carried,Scatter.raw,keyBit,bit] at slot ⊢
    obtain ⟨_,keyed,rawName⟩ := Occurrence.original pos small confirm true
    obtain ⟨v,read,eq⟩ := from_key installed occ slot keyed
    exact ⟨_,v,rfl,rfl,⟨_,rawName⟩,read,eq⟩
  · let e := Keys.Extra.assigned (Keys.narrow s.keys) s.names stamp
    obtain ⟨get,value⟩ := from_entry installed occ
    obtain ⟨store,read⟩ := Occurrence.store_original pos len e.global_index small confirm false
    obtain ⟨_,flag,rawName⟩ := Occurrence.original pos small (Occurrence.both 0#u32 e.global_index) false
    refine ⟨_,e.global_index,⟨_,get,store,read⟩,rfl,⟨_,rawName⟩,?_,value⟩
    rw [loadLocal,flag,bind_ok,ite_eq_right (by decide : ¬false = true)]
    exact read

end LinkReference.Batch
