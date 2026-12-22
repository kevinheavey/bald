import LinkKeyHome

/-! A declaration can use a shard precisely when its label was gathered.
There are no stray keys from dormant archive members, including in
ranges with many more keys than live rows. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Keys
set_option maxHeartbeats 3000000

variable {xs : List Std.U8} {qs : List Label} {ns : Widths} {n : Std.Usize} {rows : List Row}
    {is : List Nat} {k : Std.U32} {q : Label}

theorem planned :
    Admits ((plan xs qs ns).map Work.shard) q ↔
      ∃ count, ns[q.shard]? = some count ∧
        (makeWork xs qs q.shard (boundary ns q.shard) count).shard.Occurs q.symbol := by
  rw [Admits,List.getElem?_map,plan_at]
  cases h : ns[q.shard]? <;> simp

private theorem touched_key (read : gather n rows = ok qs)
    (pos : 0 < k.val) (mem : k.val-1 ∈ touched qs) :
    ∃ j, (⟨j,.key k⟩ : Label) ∈ qs := by
  obtain ⟨⟨j,sym⟩,inList,hit⟩ := List.mem_filterMap.mp mem
  have good := legal read _ inList
  cases sym with
  | extra => contradiction
  | key v =>
    have eq : v.val-1 = k.val-1 := Option.some.inj hit
    have valid : 0 < v.val := good.1
    have same : v = k := UScalar.eq_of_val_eq (by omega)
    exact ⟨j,same ▸ inList⟩

theorem coverage (read : gather n rows = ok qs)
    (order : is.Perm (touched qs)) (run : Marks is (List.replicate n.val 0#u8) xs)
    (homes : ∀ x ∈ qs, Home ns x) (q : Label) :
    Admits ((plan xs qs ns).map Work.shard) q ↔ q ∈ qs := by
  obtain ⟨i,sym⟩ := q
  rw [planned]
  cases sym with
  | extra stamp =>
    constructor
    · rintro ⟨_,_,hit⟩
      exact extra_at.mp hit
    · intro mem
      obtain ⟨c,home,_⟩ := homes _ mem
      exact ⟨c,home,extra_at.mpr mem⟩
  | key k =>
    constructor
    · rintro ⟨c,hit,h⟩
      obtain ⟨_,inside,touch⟩ := (keyed_at order run _ _ _ _).mp h
      obtain ⟨j,present⟩ := touched_key read (Nat.zero_le _ |>.trans_lt inside.1) touch
      have same : i = j := same_home ⟨c,hit,inside⟩ (homes _ present)
      exact same.symm ▸ present
    · intro mem
      obtain ⟨c,hit,home⟩ := homes _ mem
      exact ⟨c,hit,(keyed_at order run _ _ _ _).mpr
        ⟨(legal read _ mem).2.2,home,List.mem_filterMap.mpr ⟨_,mem,rfl⟩⟩⟩

end LinkReference.Keys
