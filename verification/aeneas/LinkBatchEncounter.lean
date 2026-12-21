import LinkBatchBuckets
import LinkBatchFileIds

/-! The unkeyed name stream used in each shard is precisely the one
read back from the selected files' scattered ranges. Both writers
use the resulting allocation. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

def unkeyedStamp (q : Keys.Label) : Option Keys.Stamp :=
  match q.symbol with
  | .key _ => none
  | .extra s => some s

def comparisons (d : NameData) (n : Std.Usize) (fs : Buckets) (i : Nat) :
    Result (List Keys.Stamp) := do
  let labels ← bucketLabels d n fs i
  ok (labels.filterMap unkeyedStamp)

theorem extras_of_bucket (qs : List Keys.Label) (i : Nat) :
    (Scatter.bucket Keys.Label.shard qs i).filterMap unkeyedStamp = Keys.extrasAt qs i := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨j,s⟩ := q
    unfold Scatter.bucket Keys.extrasAt at *
    by_cases same : j = i <;> cases s <;> simp [List.filterMap_cons,unkeyedStamp,same,ih]

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job} {fs : Buckets}
    {select : SelectorFn} {l : Layout} {out : ByteArray}

theorem SortedFiles.encounter (h : SortedFiles d r j fs) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) (data : NameTable d n ns r j) (i : Nat) (lt : i < 16) :
    ∃ w, (workers d n ns r j)[i]? = some w ∧ comparisons d n fs i = ok w.shard.extras := by
  have inside : i < ns.length := by rwa [data.shards]
  unfold workers
  rw [Keys.plan_at,List.getElem?_eq_getElem inside,Option.map_some]
  refine ⟨_,rfl,?_⟩
  rw [comparisons,h.labels ready host data.fresh lt,bind_ok,extras_of_bucket]
  rfl

theorem GatheredImage.ordered (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j) :
    ∃ fs total bs t, SortedFiles d r j fs ∧
      (∀ i < 16, ∃ w, (workers d n ns r j)[i]? = some w ∧ comparisons d n fs i = ok w.shard.extras) ∧
      Keys.FromRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
        (occurrenceLabels d n r j) ns emptyBases total bs t ∧
      Directory ((workers d n ns r j).map Keys.Work.shard) d n r j total bs t ∧
      total.val = (spellings r j).dedup.length ∧
      WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t := by
  obtain ⟨fs,sorted⟩ := sort_files d ready
  obtain ⟨total,bs,t,run,dir,count,writes⟩ := img.directory ready host data
  exact ⟨fs,total,bs,t,sorted,sorted.encounter ready host data,run,dir,count,writes⟩

end LinkReference.Batch
