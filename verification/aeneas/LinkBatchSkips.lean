import LinkBatchMasked

/-! The worker can omit masked-out files before reading the shard
range. The complete stream still contains the original comparison
sequence in the same order, including repeated occurrences. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve LinkLayout
namespace LinkReference.Batch
set_option maxHeartbeats 3300000

def readExtras (d : NameData) (n : Std.Usize) (i : Nat) :
    Buckets → List Std.U16 → Result (List Keys.Stamp)
  | [], [] => ok []
  | f::fs, m::ms => do
    let here ← fromFile d n i f m
    let tail ← readExtras d n i fs ms
    ok (here ++ tail)
  | _, _ => fail .arrayOutOfBounds

variable {d : NameData} {n : Std.Usize} {ns : Keys.Widths} {r : Request} {j : Job} {fs : Buckets}
    {select : SelectorFn} {l : Layout} {out : ByteArray}

private theorem masked_files {xss : List (List InputRow)}
    (files : List.Forall₂ (Scatter.Sorted (bucketOf d)) xss fs)
    (size : ∀ x ∈ xss.flatten, x.index < 2^32) (fresh : ∀ x ∈ xss.flatten, d.Fresh n x) :
    ∃ ms, List.Forall₂ (Masked d n) xss ms ∧ ∀ i < 16,
      readExtras d n i fs ms = ok (Keys.extrasAt (routesFor d n xss.flatten) i) := by
  induction files with
  | nil => exact ⟨[],.nil,fun _ _ => rfl⟩
  | cons head rest ih =>
    rw [List.flatten_cons,List.forall_mem_append] at size fresh
    obtain ⟨m,h⟩ := make_mask size.1 fresh.1
    obtain ⟨ms,tail,calls⟩ := ih size.2 fresh.2
    refine ⟨m::ms,.cons h tail,?_⟩
    intro i lt
    rw [readExtras,h.file head size.1 fresh.1 lt,bind_ok,calls i lt,bind_ok]
    simp only [List.flatten_cons,routesFor,List.map_append,Keys.extrasAt,List.filterMap_append]

def MaskedReads (d : NameData) (n : Std.Usize) (ns : Keys.Widths) (r : Request) (j : Job) (fs : Buckets) :=
  ∃ ms, List.Forall₂ (Masked d n) ((LinkResolve.select j.source.input).map (rowsOf r)) ms ∧
    ∀ i < 16, ∃ w, (workers d n ns r j)[i]? = some w ∧ readExtras d n i fs ms = ok w.shard.extras

theorem SortedFiles.masked (h : SortedFiles d r j fs) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) (data : NameTable d n ns r j) :
    MaskedReads d n ns r j fs := by
  have size := (scan_active ready host).2
  have fresh := data.fresh
  rw [activeRows,List.flatMap_def] at size fresh
  obtain ⟨ms,masks,run⟩ := masked_files h.files size fresh
  refine ⟨ms,masks,?_⟩
  intro i lt
  obtain ⟨w,hit,get⟩ := h.encounter ready host data i lt
  rw [comparisons,h.labels ready host data.fresh lt,bind_ok,extras_of_bucket] at get
  refine ⟨w,hit,?_⟩
  rw [← get,occurrenceLabels,activeRows,List.flatMap_def]
  exact run i lt

theorem GatheredImage.masked (img : GatheredImage d n ns select r j l out)
    (ready : prepare r = .ok j) (host : Binding.InMemory r) (data : NameTable d n ns r j) :
    ∃ fs total bs t, SortedFiles d r j fs ∧ MaskedReads d n ns r j fs ∧
      Keys.FromRanges (Keys.joinedBytes n (occurrenceLabels d n r j))
        (occurrenceLabels d n r j) ns emptyBases total bs t ∧
      Directory ((workers d n ns r j).map Keys.Work.shard) d n r j total bs t ∧
      total.val = (spellings r j).dedup.length ∧
      WritesFrom (workers d n ns r j) (labelsFor (d.route n) r) select r j l out total bs t := by
  obtain ⟨fs,total,bs,t,sorted,_,run,dir,count,writes⟩ := img.ordered ready host data
  exact ⟨fs,total,bs,t,sorted,sorted.masked ready host data,run,dir,count,writes⟩

end LinkReference.Batch
