import LinkBatchMetadata

/-! The labels for numbering are obtained by scanning the files chosen
by archive selection. Multiple sections using the same slot require
only that one row and one occurrence lookup. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 2900000

def visits (d : NameData) (r : Request) (j : Job) := (activeRows r j).map d.row

def occurrenceLabels (d : NameData) (n : Std.Usize) (r : Request) (j : Job) :=
  (activeRows r j).map fun x => d.route n x.spelling.bytes

def scanOccurrences (d : NameData) (n : Std.Usize) (r : Request) (j : Job) :
    Result (List Keys.Label) := do
  let xs ← scanActive r j
  let rows ← xs.mapM d.readRow
  Keys.gather n rows

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job}

private theorem one_per_row (xs : List InputRow) (size : ∀ x ∈ xs, x.index < 2^32)
    (fresh : ∀ x ∈ xs, d.Fresh n x) :
    xs.mapM d.readRow = ok (xs.map d.row) ∧
    Keys.gather n (xs.map d.row) = ok (xs.map fun x => d.route n x.spelling.bytes) := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨bound,rest⟩ := List.forall_mem_cons.mp size
    obtain ⟨valid,tail⟩ := List.forall_mem_cons.mp fresh
    obtain ⟨rows,labels⟩ := ih rest tail
    obtain ⟨hit,visit,eq⟩ := NameData.resolves bound valid
    constructor
    · rw [List.mapM_cons,d.read_row x,bind_tc_ok,rows,bind_tc_ok]
      rfl
    · rw [Keys.gather,List.map_cons,List.mapM_cons,visit,bind_tc_ok,bind_tc_ok,← Keys.gather,labels,
        bind_tc_ok,eq]
      rfl

theorem scan_occurrences (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (fresh : ∀ x ∈ activeRows r j, d.Fresh n x) :
    scanOccurrences d n r j = ok (occurrenceLabels d n r j) ∧
    Keys.gather n (visits d r j) = ok (occurrenceLabels d n r j) := by
  obtain ⟨scan,size⟩ := scan_active ready host
  obtain ⟨rows,labels⟩ := one_per_row _ size fresh
  exact ⟨by rw [scanOccurrences,scan,bind_ok,rows,bind_ok]; exact labels,labels⟩

theorem collected_input (ready : prepare r = .ok j) (d : NameData) (n : Std.Usize)
    {x : Spelling} (mem : x ∈ inputs r j) : d.route n x.bytes ∈ occurrenceLabels d n r j := by
  obtain ⟨a,hit,rfl⟩ := used ready mem
  exact List.mem_map_of_mem hit

theorem completion (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (fresh : ∀ x ∈ activeRows r j, d.Fresh n x)
    {is : List Nat} (order : is.Perm (Keys.touched (occurrenceLabels d n r j))) {xs : List Std.U8} :
    Keys.Marks is (List.replicate n.val 0#u8) xs ↔ xs = Keys.barrier n (occurrenceLabels d n r j) :=
  Keys.frozen (scan_occurrences ready host fresh).2 order

end LinkReference.Batch
