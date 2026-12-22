import LinkKeyCensus

/-! The shard worker checks the sum in host arithmetic against one
more than LOCAL_MASK. Replay that check on the very counts passed to
the prefix sum. The u32 total leaves enough room even on a 32-bit host. -/
open Aeneas Aeneas.Std Result KeyNumbers.bald_resolve_shard_state
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

theorem local_mask : LOCAL_MASK = ok 0x0fffffff#u32 := by
  unfold LOCAL_MASK SHARD_SHIFT
  have shift : 1#u32 <<< 28#u32 = ok 0x10000000#u32 := by rfl
  rw [shift,bind_ok]
  obtain ⟨m,sub,val,_⟩ := returned (UScalar.sub_spec
    (x := 0x10000000#u32) (y := 1#u32) (by decide))
  rw [sub]
  exact congrArg ok (UScalar.eq_of_val_eq val)

def localCheck (r : ShardCounts) : Result Bool := do
  let size ← UScalar.cast .Usize r.1 + UScalar.cast .Usize r.2.1
  let mask ← LOCAL_MASK
  let limit ← UScalar.cast .Usize mask + 1#usize
  ok (decide (size ≤ limit))

theorem local_check (r : ShardCounts) (fits : width r < 2^32) :
    localCheck r = ok (decide (width r ≤ 2^28)) := by
  have cast (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by scalar_tac
  obtain ⟨size,total,sz⟩ := returned (UScalar.add_spec (x := UScalar.cast .Usize r.1)
    (y := UScalar.cast .Usize r.2.1) (by rw [cast,cast]; unfold width at fits; scalar_tac))
  have bound : (UScalar.cast .Usize 0x0fffffff#u32).val < Std.Usize.max := by
    rw [cast]
    scalar_tac
  obtain ⟨limit,inc,val⟩ := following _ bound
  rw [cast,cast] at sz
  rw [cast] at val
  change limit.val = 2^28 at val
  rw [localCheck,total,bind_ok,local_mask,bind_ok,inc,bind_ok]
  change ok (decide (size.val ≤ limit.val)) = _
  rw [sz,val,width]

variable {ws : List Work} {r : ShardCounts} {i : Nat} {rs : List ShardCounts}

theorem prepared_counts (valid : ∀ w ∈ ws, w.Valid) (call : ws.mapM prepare = ok rs)
    (hit : rs[i]? = some r) :
    (ws.map Work.shard)[i]? = some r.2.2.shard ∧ Prepared r ∧ width r < 2^32 := by
  obtain ⟨xs,done,same,ready⟩ := all_prepared valid
  have eq := Result.ok_injective (done.symm.trans call)
  subst xs
  have source : (ws.map Work.shard)[i]? = some r.2.2.shard := by
    rw [← same,List.getElem?_map,hit]
    rfl
  have good := ready r (List.mem_of_getElem? hit)
  obtain ⟨w,mem,e⟩ := List.mem_map.mp (List.mem_of_getElem? source)
  exact ⟨source,good,by rw [good.width_eq,← e]; exact (valid w mem).fit⟩

end LinkReference.Keys
