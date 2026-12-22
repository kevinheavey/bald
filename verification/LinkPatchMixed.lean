import LinkPatchLaunch

/-! Preserve the choice made for each section through validation and
commit. A gap operation reserves the whole section, but copies only
the selected bytes and records each destination before the two whole
ranges. The original section is retained as a witness of the input
slice. Only its base and length are needed by the gap writer. -/
namespace LinkPatch.Mixed
open Relr Relr.Store Relr.Elf Selection Partition

structure Operation where
  copy : Copy
  gaps : Option (List Write)

def Operation.writes (op : Operation) := op.gaps.getD op.copy.writes

def Operation.dirty (op : Operation) :=
  let r := (op.copy.base,finish op.copy)
  (op.gaps.getD []).map (fun w => (w.offset,w.offset+w.bytes.length)) ++ [r,r]

def issue (old : File) (b : Body) : Option Operation :=
  match choose old b with
  | .unchanged => none
  | .window => some ⟨b.copy,none⟩
  | .gaps ws => some ⟨b.copy,some ws⟩

def program (old : File) (bs : List Body) := bs.filterMap (issue old)

def pureWindows (ops : List Operation) := ops.all (·.gaps.isNone)

def sections (ops : List Operation) := ops.map Operation.copy

def writes (ops : List Operation) := ops.flatMap Operation.writes

def dirty (ops : List Operation) := ops.flatMap Operation.dirty

theorem selected (old : File) (bs : List Body) :
    writes (program old bs) = requests old bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : choose old b <;>
      simp [writes,program,issue,h,Operation.writes,requests,Decision.Choice.writes] at ih ⊢ <;>
      exact ih

theorem sublist (old : File) (bs : List Body) :
    (sections (program old bs)).Sublist (bs.map Body.copy) := by
  induction bs with
  | nil => exact .slnil
  | cons b bs ih =>
    rw [List.map_cons]
    cases h : choose old b <;> simp only [sections,program,List.filterMap_cons,issue,h,List.map_cons]
    · exact ih.cons _
    · exact ih.cons_cons _
    · exact ih.cons_cons _

theorem pure (old : File) (bs : List Body) :
    pureWindows (program old bs) = Launch.onlyWindows old bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases h : choose old b <;> simp [pureWindows,program,Launch.onlyWindows,issue,h] at ih ⊢ <;>
      exact ih

theorem windows {old : File} {bs : List Body} (only : Launch.onlyWindows old bs) :
    sections (program old bs) = Launch.windows old bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [Launch.onlyWindows,List.all_cons,Bool.and_eq_true] at only
    have next := ih only.2
    cases h : choose old b <;>
      simp [Launch.windows,sections,program,issue,h] at next only ⊢ <;> exact next

theorem safe {old : ByteArray} {bs} (ok : Selection.ready old bs) :
    Parallel.prepare old.size (sections (program (bytes old) bs)) := by
  exact Launch.subset ok (sublist (bytes old) bs)

theorem bounded {old : File} {bs : List Body} (op : Operation) (mem : op ∈ program old bs) :
    ∀ ws, op.gaps = some ws → ws ≠ [] ∧ ws.length ≤ 8 ∧
      ws = LinkDelta.changed old op.copy.writes := by
  obtain ⟨b,_,eq⟩ := List.mem_filterMap.mp mem
  unfold issue at eq
  cases h : choose old b <;> rw [h] at eq <;> cases eq
  · intro _ bad
    cases bad
  · intro ws e
    cases e
    cases mode : b.policy <;> simp [choose,mode] at h
    · exact (Decision.limited h).2.2
    · split at h <;> contradiction

end LinkPatch.Mixed
