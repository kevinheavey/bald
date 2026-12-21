import LinkScatterRanges
import LinkBatchWidths

/-! The per-file occurrence arrays are built from the selected
objects. Walking the actual shard ranges recovers the same ordered
labels and unkeyed comparisons used by the global numberer. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.Batch
set_option maxHeartbeats 3200000

abbrev Buckets := List (Scatter.File InputRow)

def bucketOf (d : NameData) (x : InputRow) := Keys.shardIndex (d.hash x.spelling.bytes)

structure SortedFiles (d : NameData) (r : Request) (j : Job) (fs : Buckets) : Prop where
  files : List.Forall₂ (Scatter.Sorted (bucketOf d)) ((select j.source.input).map (rowsOf r)) fs
  read : ∀ i < 16, Scatter.gatherFiles fs i = ok (Scatter.bucket (bucketOf d) (activeRows r j) i)

def bucketLabels (d : NameData) (n : Std.Usize) (fs : Buckets) (i : Nat) :
    Result (List Keys.Label) := do
  let xs ← Scatter.gatherFiles fs i
  let rows ← xs.mapM d.readRow
  Keys.gather n rows

variable {d : NameData} {r : Request} {j : Job} {o : Object} {n : Std.Usize}
    {fs : Buckets} {i : Nat}

theorem suffix_fits (ready : prepare r = .ok j) (mem : o ∈ select j.source.input) :
    (rowsOf r o).length < 2^32 := by
  obtain ⟨ms,archive,source⟩ := input_declarations ready
  rcases source.member ((select_exact _ _).mp rfl) mem with cmd | ⟨idx,b,f,atFile,read,_,decl⟩
  · simp only [LinkOptions.extra,List.mem_singleton] at cmd
    subst o
    simp [rowsOf,LinkOptions.command]
  simp only [rowsOf,decl.fileSlot,indexRows,List.length_map,List.length_zipIdx,inputNames,
    archive,atFile,read,names,List.length_drop,Array.length_toList]
  by_cases empty : f.table = 0
  · have := (anonymous_table read empty).1
    omega
  have := (decl.partition empty).nonempty
  have := decl.count
  omega

theorem sort_files (d : NameData) (ready : prepare r = .ok j) :
    ∃ fs, SortedFiles d r j fs := by
  let xss := (select j.source.input).map (rowsOf r)
  have fit : ∀ xs ∈ xss, xs.length < 2^32 := by
    intro xs h
    obtain ⟨o,mem,rfl⟩ := List.mem_map.mp h
    exact suffix_fits ready mem
  have bound : Scatter.Bounded (bucketOf d) xss.flatten :=
    fun _ _ => Nat.mod_lt _ (by decide)
  obtain ⟨fs,rows,read⟩ := Scatter.by_file xss fit bound
  refine ⟨fs,rows,?_⟩
  simpa only [xss,activeRows,List.flatMap_def] using read

theorem labels_from_rows {xs : List InputRow} (size : ∀ x ∈ xs, x.index < 2^32)
    (fresh : ∀ x ∈ xs, d.Fresh n x)
    (read : Scatter.gatherFiles fs i = ok (Scatter.bucket (bucketOf d) xs i)) :
    bucketLabels d n fs i = ok (Scatter.bucket Keys.Label.shard
      (xs.map fun x => d.route n x.spelling.bytes) i) := by
  obtain ⟨rows,labels⟩ := one_per_row (d := d) (n := n) (Scatter.bucket (bucketOf d) xs i)
    (fun x m => size x (List.mem_filter.mp m).1) (fun x m => fresh x (List.mem_filter.mp m).1)
  rw [bucketLabels,read,bind_ok,rows,bind_ok,labels,Scatter.bucket,Scatter.bucket,List.filter_map]
  rfl

theorem SortedFiles.labels (h : SortedFiles d r j fs) (ready : prepare r = .ok j)
    (host : Binding.InMemory r) (fresh : ∀ x ∈ activeRows r j, d.Fresh n x) (lt : i < 16) :
    bucketLabels d n fs i = ok (Scatter.bucket Keys.Label.shard (occurrenceLabels d n r j) i) := by
  exact labels_from_rows (scan_active ready host).2 fresh (h.read i lt)

end LinkReference.Batch
