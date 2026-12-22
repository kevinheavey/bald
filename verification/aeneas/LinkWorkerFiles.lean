import LinkWorkerWrite

/-! Every completion order produces the same arrays, including the
unchanged arrays of unselected members. Reading in compact file
order requires every word in a selected array to be initialized. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
namespace LinkReference.Batch
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192

def finished (d : NameData) (n : Std.Usize) (ss : List Keys.Shard) (r : Request) (j : Job) :
    FileArrays := fun file =>
  if file ∈ Defining.files j then (fileIds ss (d.route n) r file).map some else carries d n r file

def exposeWord : Option Std.U32 → Result Std.U32
  | none => fail .panic
  | some value => ok value

def exposeFile (m : FileArrays) (file : Nat) : Result (Slice Std.U32) := do
  let values ← (m file).mapM exposeWord
  Defining.asSlice values

def readSlots (m : FileArrays) (j : Job) : Result Defining.Vectors := do
  let order ← Defining.loadFiles j
  let rows ← order.mapM (exposeFile m)
  Defining.asSlice rows

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {bs : Keys.Bases} {t : Keys.Table} {total : Std.U32}
    {fs : List PackedFile} {ps : List NamePart} {schedule : List SlotWrite}

theorem NameParts.publish (parts : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) (ready : prepare r = .ok j)
    (order : schedule.Perm (slotWrites ps)) :
    Worker.run (writeSlot r t) schedule (carries d n r) = ok (finished d n ss r j) := by
  have unique := parts.work.nodup_iff.mpr (slot_once ready)
  obtain ⟨m,run,get⟩ := (parts.independent dir).execute unique order
  have eq : m = finished d n ss r j := by
    funext file
    apply List.ext_getElem?
    intro i
    have cell := get (file,i)
    simp only [slotWord,finalWord,parts.work.mem_iff,slot_iff] at cell
    rw [cell,finished]
    by_cases mem : file ∈ Defining.files j
    · by_cases inside : i < (inputNames r file).length
      · simp [mem,inside]
      · simp [mem,inside,carries,fileIds,labelsFor]
    · simp [mem]
  rw [run,eq]

theorem read_finished (d : NameData) (n : Std.Usize) (ss : List Keys.Shard)
    (r : Request) (j : Job) :
    readSlots (finished d n ss r j) j = Defining.vectors ss (d.route n) r j := by
  have expose (xs : List Std.U32) : (xs.map some).mapM exposeWord = ok xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,List.mapM_cons,exposeWord,bind_tc_ok,ih,bind_tc_ok]
      rfl
  have same (xs : List Nat) (sub : xs ⊆ Defining.files j) :
      xs.mapM (exposeFile (finished d n ss r j)) = xs.mapM (Defining.fileVector ss (d.route n) r) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨mem,rest⟩ := List.cons_subset.mp sub
      have file : exposeFile (finished d n ss r j) x = Defining.fileVector ss (d.route n) r x := by
        rw [exposeFile,finished,ite_eq_left mem,expose,bind_ok]
        rfl
      rw [List.mapM_cons,file,List.mapM_cons,ih rest]
  rw [readSlots,Defining.vectors,Defining.load_files,bind_ok,bind_ok,same _ (List.Subset.refl _)]

end LinkReference.Batch
