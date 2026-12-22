import LinkBatchPackedWorkers

/-! The resolution walk visits all occurrences, including the keyed
records skipped by the comparison walk. The actual ranges recover
precisely the active rows for the shard, in file and symbol order. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3300000

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {fs : List PackedFile} {i : Nat} {x : InputRow}

def readBucket (fs : List PackedFile) (i : Nat) :=
  Scatter.gatherFiles (fs.map PackedFile.entries) i

private theorem append_rows {α β : Type} {p : α → β → Prop} {xs ys : List α} {as_ bs : List β}
    (left : List.Forall₂ p xs as_) (right : List.Forall₂ p ys bs) :
    List.Forall₂ p (xs ++ ys) (as_ ++ bs) := by
  induction left with
  | nil => exact right
  | cons h _ ih => exact .cons h ih

private theorem all_rows {xss : List (List InputRow)}
    (files : List.Forall₂ (Packed d n r flags) xss fs) (lt : i < 16) :
    ∃ parts, (fs.map PackedFile.entries).mapM (fun f => f.range i) = ok parts ∧
      List.Forall₂ (Recorded d n r flags) (Scatter.bucket (bucketOf d) xss.flatten i)
        parts.flatten := by
  induction files with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons h _ ih =>
    obtain ⟨_,ys,_,rows,sorted⟩ := h
    obtain ⟨parts,read,tail⟩ := ih
    refine ⟨Scatter.bucket OccEntry.shard ys i :: parts,?_,?_⟩
    · rw [List.map_cons,List.mapM_cons,sorted.range lt,bind_tc_ok,read,bind_tc_ok]
      rfl
    · rw [List.flatten_cons,List.flatten_cons,Scatter.append]
      exact append_rows (recorded_bucket rows i) tail

theorem PackedFiles.bucket (h : PackedFiles d n r j flags fs) (lt : i < 16) :
    ∃ ys, readBucket fs i = ok ys ∧ List.Forall₂ (Recorded d n r flags)
      (Scatter.bucket (bucketOf d) (activeRows r j) i) ys := by
  obtain ⟨parts,read,rows⟩ := all_rows h lt
  refine ⟨parts.flatten,?_,?_⟩
  · rw [readBucket,Scatter.gatherFiles,read,bind_ok]
  · rw [activeRows,List.flatMap_def]
    exact rows

theorem PackedFiles.row (h : PackedFiles d n r j flags fs) (mem : x ∈ activeRows r j) :
    ∃ ys, readBucket fs (bucketOf d x) = ok ys ∧ ∃ a ∈ ys, Recorded d n r flags x a := by
  obtain ⟨ys,call,order⟩ := h.bucket (i := bucketOf d x) (Nat.mod_lt _ (by decide))
  have left : x ∈ Scatter.bucket (bucketOf d) (activeRows r j) (bucketOf d x) :=
    List.mem_filter.mpr ⟨mem,by simp⟩
  refine ⟨ys,call,?_⟩
  suffices ∀ xs zs, List.Forall₂ (Recorded d n r flags) xs zs → x ∈ xs →
      ∃ a ∈ zs, Recorded d n r flags x a from this _ _ order left
  intro xs zs rows atX
  induction rows with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp atX with same | tail
    · subst x
      exact ⟨_,List.mem_cons_self,head⟩
    · obtain ⟨a,hit,row⟩ := ih tail
      exact ⟨a,List.mem_cons_of_mem _ hit,row⟩

end LinkReference.Batch
