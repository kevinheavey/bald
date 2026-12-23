import LlvmLtoTypes

/-! Repeated requests to stop after ThinLTO indexing: the last one that names a list, or clears it, decides. -/
open Aeneas Aeneas.Std Result
namespace bald_llvm_lto_types
set_option linter.unusedSimpArgs false

abbrev Name := List Std.U8

/-- The list that the requests leave. A bare request changes nothing and an empty name clears it. -/
def listed : List (Option Name) → Option Name := fun requests =>
  match (requests.filterMap id).getLast? with
  | some file => if file = [] then none else some file
  | none => none

theorem last_list_wins (requests : List (Option Name)) :
    ∃ mode, requests.foldlM index_only.IndexOnly.request index_only.State.Link = ok mode ∧
      index_only.IndexOnly.enabled mode = ok (!requests.isEmpty) ∧ index_only.IndexOnly.list mode = ok (listed requests) := by
  induction requests using List.reverseRecOn with
  | nil => exact ⟨_,rfl,by simp [index_only.IndexOnly.enabled],by simp [index_only.IndexOnly.list,listed]⟩
  | append_singleton requests r ih =>
    obtain ⟨mode,run,on,list⟩ := ih
    rw [List.foldlM_append,run]
    rcases r with _ | file
    · have same : listed (requests ++ [none]) = listed requests := by simp [listed]
      rw [same]
      by_cases none_ : requests = []
      · subst none_
        obtain rfl : index_only.State.Link = mode := by
          have run : (ok index_only.State.Link : Result index_only.State) = ok mode := run
          simpa using run
        refine ⟨index_only.State.Index,?_,?_,?_⟩ <;>
          simp [index_only.IndexOnly.request,index_only.IndexOnly.enabled,index_only.IndexOnly.list,listed]
      · have some_ : requests.isEmpty = false := by simpa using none_
        rw [some_] at on
        refine ⟨mode,?_,by simpa using on,list⟩
        have on : index_only.IndexOnly.enabled mode = ok true := on
        simp [index_only.IndexOnly.request,on]
    · have is : listed (requests ++ [some file]) = if file = [] then none else some file := by
        simp [listed,List.filterMap_append]
      rw [is]
      cases file with
      | nil =>
        refine ⟨index_only.State.Index,?_,?_,?_⟩ <;>
          simp [index_only.IndexOnly.request,index_only.IndexOnly.enabled,index_only.IndexOnly.list,std.path.Path.as_os_str,
            std.ffi.os_str.OsStr.is_empty]
      | cons b bs =>
        refine ⟨index_only.State.List (b :: bs),?_,?_,?_⟩ <;>
          simp [index_only.IndexOnly.request,index_only.IndexOnly.enabled,index_only.IndexOnly.list,std.path.Path.as_os_str,
            std.ffi.os_str.OsStr.is_empty,std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned,
            std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref]

#print axioms last_list_wins
end bald_llvm_lto_types
