import LinkBatchDirectory

/-! A writer using a file from the selected list gets that file's
entire ID vector, including slots with no relocation. The global
table, publication buffers and output bytes come from one run. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3400000

variable {ss : List Keys.Shard} {d : NameData} {n : Std.Usize} {ns : Keys.Widths}
    {r : Request} {j : Job} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {select : SelectorFn} {l : Layout} {out : ByteArray}

theorem Directory.writer (dir : Directory ss d n r j total bs t)
    {file : Nat} {xs : List Keys.Occurrence} {ids : List Std.U32}
    (rows : Routes ss bs (labelsFor (d.route n) r file) xs)
    (writes : xs.mapM (Keys.publish t) = ok ids) :
    ids = fileIds ss (d.route n) r file := by
  obtain ⟨ys,call,_,len,atId⟩ := Keys.published (t := t) (xs := xs) (by
    intro x mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨q,_,route⟩ := rows.atSlot _ _ hit
    exact ⟨_,(dir.alloc.direct dir.distinct route).1⟩)
  have eq : ys = ids := by simpa using call.symm.trans writes
  subst ids
  apply List.ext_getElem?
  intro i
  rw [fileIds,List.getElem?_map]
  by_cases live : i < xs.length
  · have hit := List.getElem?_eq_getElem live
    obtain ⟨q,hq,route⟩ := rows.atSlot _ _ hit
    rw [hq,Option.map_some]
    exact atId _ _ _ hit (dir.alloc.direct dir.distinct route).1
  · rw [List.getElem?_eq_none (by rw [len]; omega),List.getElem?_eq_none
      (by rw [← rows.length]; omega),Option.map_none]

theorem GatheredImage.directory (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j) :
    ∃ total bs t, Keys.FromRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
      (occurrenceLabels d n r j) ns emptyBases total bs t ∧
      Directory ((workers d n ns r j).map Keys.Work.shard) d n r j total bs t ∧
      total.val = (spellings r j).dedup.length ∧
      WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t := by
  obtain ⟨total,bs,t,run,alloc,count,writes⟩ := img.writes
  have read := (scan_occurrences ready host data.fresh).2
  have order := List.Perm.refl (Keys.touched (occurrenceLabels d n r j))
  exact ⟨total,bs,t,run,⟨alloc,img.contents,
    Keys.coverage read order (Keys.joined_bytes read order) data.homes,data.toFaithful⟩,count,writes⟩

end LinkReference.Batch
