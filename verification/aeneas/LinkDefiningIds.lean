import LinkDefiningGlobals

/-! Convert published file-global vectors into Rust's nested slices.
The outer order is the same as the input file table. The inner
order starts at sh_info, so it omits the null symbol and locals. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open LinkReference.Batch Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3000000

abbrev Vectors := Slice (Slice Std.U32)

def fileVector (ss : List Keys.Shard) (route : Router) (r : Request) (file : Nat) :=
  asSlice (fileIds ss route r file)

def vectors (ss : List Keys.Shard) (route : Router) (r : Request) (j : Job) : Result Vectors := do
  let order ← loadFiles j
  let rows ← order.mapM (fileVector ss route r)
  asSlice rows

structure Indexed (ss : List Keys.Shard) (route : Router) (r : Request) (j : Job) (ids : Vectors) : Prop where
  run : vectors ss route r j = ok ids
  count : ids.val.length = (files j).length
  slot : ∀ (i file : Nat), (files j)[i]? = some file →
    ∃ row, ids.val[i]? = some row ∧ row.val = fileIds ss route r file

variable {r : Request} {j : Job} {file : Nat}

theorem vector_fits (ready : prepare r = .ok j) (mem : file ∈ files j)
    (ss : List Keys.Shard) (route : Router) :
    (fileIds ss route r file).length ≤ Std.Usize.max := by
  obtain ⟨o,live,slot⟩ := List.mem_filterMap.mp mem
  have enough := suffix_fits ready live
  simp only [rowsOf,slot,indexRows,List.length_map,List.length_zipIdx] at enough
  simp only [fileIds,labelsFor,List.length_map]
  exact fits_host enough

theorem indexed (ready : prepare r = .ok j) (fits : FitsFiles j)
    (ss : List Keys.Shard) (route : Router) : ∃ ids, Indexed ss route r j ids := by
  have valid (file) (mem : file ∈ files j) :
      fileVector ss route r file = ok (.from _ (vector_fits ready mem ss route)) := by
    rw [fileVector,asSlice,dite_eq_left (vector_fits ready mem ss route)]
  obtain ⟨rows,run,len,get⟩ := map_slots (xs := files j) (g := fileVector ss route r)
    (fun file mem => ⟨_,valid file mem⟩)
  have room := len.le.trans fits.2
  refine ⟨.from rows room,?_,by rw [Slice.from_val,len],?_⟩
  · rw [vectors,load_files,bind_ok,run,bind_ok,asSlice,dite_eq_left room]
  intro i file hit
  rw [Slice.from_val]
  exact ⟨_,get i file _ hit (valid file (List.mem_of_getElem? hit)),Slice.from_val ..⟩

abbrev NativeTable := Direct.bald_resolve_types.Resolution

def install (res : NativeTable) (gs : Slice Global) (ids : Vectors) : NativeTable :=
  { res with
    globals := ⟨gs⟩
    file_globals := ⟨ids⟩
    discarded_dynamic_sizes := ⟨[]⟩
    defsym_aliases := ⟨0,.nil,Nat.zero_le _⟩ }

theorem active_file {x : InputRow} (mem : x ∈ activeRows r j) : x.file ∈ files j := by
  obtain ⟨o,live,slot⟩ := List.mem_flatMap.mp mem
  unfold rowsOf at slot
  split at slot
  · contradiction
  · rename_i file yes
    obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp slot
    exact List.mem_filterMap.mpr ⟨o,live,yes⟩

end LinkReference.Defining
