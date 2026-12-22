import LinkReadyGlobal

/-! The keys and unkeyed stamps recovered from the initialized
bytes give precisely the inverse list in native ID order. No name
is duplicated and every selected spelling is present. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch.NameParts
set_option maxHeartbeats 3200000

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart}

theorem order (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) :
    ((joinedNames ps).map spellingOf).map (d.route n) = Keys.sequence 0 ss := by
  have length := (h.read dir).2
  have len : (Keys.sequence 0 ss).length = total.val := by rw [Keys.sequence_length,dir.alloc.count]
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : i < total.val
  · have narrow := Keys.narrow_val (lt.trans (show total.val < 2^32 from total.bv.isLt))
    obtain ⟨key,x,_,_,hit,_,route⟩ := h.inverse dir (id := Keys.narrow i) (by rwa [narrow])
    rw [narrow] at hit route
    rw [hit,route]; rfl
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
    rfl

theorem exact_names (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) :
    ((joinedNames ps).map spellingOf).Perm (spellings r j).dedup := by
  have distinct := dir.distinct
  rw [← h.order dir] at distinct
  have unique : ((joinedNames ps).map spellingOf).Nodup :=
    List.Pairwise.of_map (d.route n) (fun _ _ ne eq => ne (congrArg _ eq)) distinct
  rw [List.perm_ext_iff_of_nodup unique (List.nodup_dedup _)]
  intro bytes
  rw [List.mem_dedup]
  constructor
  · intro mem
    obtain ⟨key,hk,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp hk
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [(h.read dir).2] at lt
    have narrow := Keys.narrow_val (lt.trans (show total.val < 2^32 from total.bv.isLt))
    obtain ⟨word,x,active,_,atName,eq,_⟩ := h.inverse dir (id := Keys.narrow i) (by rwa [narrow])
    rw [narrow] at atName
    cases Option.some.inj (atName.symm.trans hit)
    exact List.mem_map.mpr ⟨x,active,eq.symm⟩
  · intro mem
    obtain ⟨x,live,rfl⟩ := List.mem_map.mp mem
    obtain ⟨key,slot,eq,_⟩ := h.row dir live
    exact List.mem_map.mpr ⟨key,List.mem_of_getElem? slot,eq⟩

end LinkReference.Batch.NameParts
