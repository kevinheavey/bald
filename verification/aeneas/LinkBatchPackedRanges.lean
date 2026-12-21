import LinkBatchPackedFile

/-! Build the unkeyed input of every shard worker entirely from
packed records. Read comparison data in file order, preserving
duplicates. Key numbering still borrows the shared marked bytes. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3300000

def readPacked (i : Nat) : List PackedFile → Result (List Keys.Stamp)
  | [] => ok []
  | f::fs => do
    let here ← f.read i
    let rest ← readPacked i fs
    ok (here ++ rest)

def PackedFiles (d : NameData) (n : Std.Usize) (r : Request) (j : Job)
    (flags : InputRow → Std.U32) (fs : List PackedFile) :=
  List.Forall₂ (Packed d n r flags) ((select j.source.input).map (rowsOf r)) fs

def packedDivide (xs : List Std.U8) (fs : List PackedFile) :
    Nat → Nat → Keys.Widths → Result (List Keys.Work)
  | _, _, [] => ok []
  | i, start, n::ns => do
    let stamps ← readPacked i fs
    let w := Keys.makeWork xs [] i start n
    let ws ← packedDivide xs fs (i+1) (start+n.val) ns
    ok ({ w with shard := { w.shard with extras := stamps } } :: ws)

def packedRanges (s : Slice Std.U8) (fs : List PackedFile) (ns : Keys.Widths) :
    Result (List Keys.ShardCounts) := do
  let gs ← KeyBitmap.key_words s
  let ws ← packedDivide s.val fs 0 0 ns
  let counts ← ws.mapM (Keys.prepareRange gs)
  counts.mapM Keys.guardCount

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {fs : List PackedFile} {i : Nat} {ns : Keys.Widths}

theorem packed_files (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (data : d.Faithful n r j) (checked : LengthsChecked d flags r j) :
    ∃ fs, PackedFiles d n r j flags fs := by
  suffices ∀ os ⊆ select j.source.input,
      ∃ fs, List.Forall₂ (Packed d n r flags) (os.map (rowsOf r)) fs from this _ (List.Subset.refl _)
  intro os sub
  induction os with
  | nil => exact ⟨[],.nil⟩
  | cons o os ih =>
    have mem := sub List.mem_cons_self
    obtain ⟨f,packed⟩ := pack_file ready host data checked
      (fun _ hit => List.mem_flatMap.mpr ⟨o,mem,hit⟩) (suffix_fits ready mem)
    obtain ⟨tail,rest⟩ := ih (fun _ hit => sub (List.mem_cons_of_mem _ hit))
    exact ⟨f::tail,.cons packed rest⟩

theorem PackedFiles.read (files : PackedFiles d n r j flags fs) (lt : i < 16) :
    readPacked i fs = ok (Keys.extrasAt (occurrenceLabels d n r j) i) := by
  suffices ∀ xs, List.Forall₂ (Packed d n r flags) xs fs →
      readPacked i fs = ok (Keys.extrasAt (routesFor d n xs.flatten) i) by
    rw [occurrenceLabels,activeRows,List.flatMap_def]
    exact this _ files
  intro xs rows
  clear files
  induction rows with
  | nil => rfl
  | cons h _ ih =>
    rw [readPacked,h.file lt,bind_ok,ih,bind_ok]
    simp only [List.flatten_cons,routesFor,List.map_append,Keys.extrasAt,List.filterMap_append]

theorem PackedFiles.divide (files : PackedFiles d n r j flags fs) (xs : List Std.U8)
    (start : Nat) (bound : i + ns.length ≤ 16) :
    packedDivide xs fs i start ns = ok (Keys.divide xs (occurrenceLabels d n r j) i start ns) := by
  induction ns generalizing i start with
  | nil => rfl
  | cons m ns ih =>
    rw [List.length_cons] at bound
    rw [packedDivide,files.read (by omega),bind_ok,ih _ (by omega),bind_ok,Keys.divide]
    rfl

theorem PackedFiles.ranges (files : PackedFiles d n r j flags fs)
    (s : Slice Std.U8) (len : ns.length = 16) :
    packedRanges s fs ns = Keys.guardedRanges s (occurrenceLabels d n r j) ns := by
  have div := files.divide s.val 0 (show 0 + ns.length ≤ 16 by omega)
  rw [packedRanges,div,Keys.guardedRanges,Keys.prepareAll,Keys.plan]
  simp only [Aeneas.Std.bind_assoc,bind_ok]

end LinkReference.Batch
