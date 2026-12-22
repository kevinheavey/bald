import LinkReadyOriginal
import LinkReadyFinish

/-! Every local slot appears in the enumeration at its checked
base plus its index. Inverting that enumeration yields a selected
file row in this shard, even when no relocation uses the name. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3300000
set_option maxRecDepth 8192

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {i k : Nat} {s : Keys.Shard} {base : Std.U32}

theorem Directory.local_row (dir : Directory ss d n r j total bs t)
    (hit : ss[i]? = some s) (atB : bs.val[i]? = some base) (inside : k < s.size) :
    ∃ x ∈ Scatter.bucket (bucketOf d) (activeRows r j) i,
      (Keys.idFor ss (d.route n x.spelling.bytes)).val = base.val + k := by
  obtain ⟨b,read,start,installed⟩ := dir.alloc.loaded _ _ hit
  cases Option.some.inj (read.symm.trans atB)
  have room := installed.fit
  have atK := List.getElem?_eq_getElem (show k < s.items.length by rw [s.items_length]; exact inside)
  have label := Keys.item_at hit atK 0
  rw [Nat.zero_add,← start] at label
  have mem := List.mem_dedup.mp (dir.contents.mem_iff.mp (List.mem_of_getElem? label))
  obtain ⟨x,live,same⟩ := List.mem_map.mp mem
  have eq : bucketOf d x = i := congrArg Keys.Label.shard same
  refine ⟨x,List.mem_filter.mpr ⟨live,by simp [eq]⟩,?_⟩
  rw [same,Keys.idFor]
  obtain ⟨lt,pos⟩ := List.getElem?_eq_some_iff.mp label
  rw [← pos,dir.distinct.idxOf_getElem _ lt,Keys.narrow_val (by omega)]

theorem Directory.id_iff (dir : Directory ss d n r j total bs t)
    {x y : InputRow} (hx : x ∈ activeRows r j) (hy : y ∈ activeRows r j) :
    (Keys.idFor ss (d.route n x.spelling.bytes)).val =
      (Keys.idFor ss (d.route n y.spelling.bytes)).val ↔ x.spelling.bytes = y.spelling.bytes := by
  rw [← dir.alias_iff hx hy,(dir.row hx).1,(dir.row hy).1,Option.some.injEq]
  exact ⟨UScalar.eq_of_val_eq,congrArg UScalar.val⟩

end LinkReference.Batch
