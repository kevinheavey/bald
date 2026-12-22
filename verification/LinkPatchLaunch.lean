import LinkPatchPredictBounds
import LinkPatchPartition

/-! Select the window operations that actually reach the in-place writer.
A section skipped by output comparison or fingerprint has no worker.
A gap operation requires the mixed, sequential path. -/
namespace LinkPatch.Launch
open Relr.Store Relr.Elf Selection Decision

def onlyWindows (old : File) (bs : List Body) :=
  bs.all (fun b => match choose old b with
    | .gaps _ => false
    | _ => true)

def windows (old : File) (bs : List Body) :=
  (bs.filter (fun b => choose old b == .window)).map Body.copy

variable {old : ByteArray} {bs : List Body}

theorem selected {f : File} (pure : onlyWindows f bs) :
    (windows f bs).flatMap Copy.writes = requests f bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [onlyWindows,List.all_cons,Bool.and_eq_true] at pure
    have tail := ih pure.2
    cases h : choose f b <;>
      simp [windows,requests,h,Choice.writes] at pure tail ⊢ <;> exact tail

theorem subset {ops : List Copy} (ready : Selection.ready old bs)
    (sub : ops.Sublist (bs.map Body.copy)) : Parallel.prepare old.size ops := by
  have tasks : (Parallel.tasks ops).Sublist (Parallel.tasks (bs.map Body.copy)) := sub.filter _
  simp only [Selection.ready,Parallel.prepare,Bool.and_eq_true,List.all_eq_true,
    LinkReference.Intervals.separated] at ready ⊢
  exact ⟨fun c m => ready.1.1 c (sub.subset m),ready.1.2.sublist (tasks.map _)⟩

theorem safe (ready : Selection.ready old bs) :
    Parallel.prepare old.size (windows (bytes old) bs) :=
  subset ready (List.Sublist.map _ (List.filter_sublist ..))

theorem submitted {before now hashed p} (made : Predict.predict old before now hashed = .ok p)
    (pure : onlyWindows (bytes old) p.edits) :
    let ops := windows (bytes old) p.edits
    Parallel.prepare old.size ops ∧ Relr.ByteStore.batch old (ops.flatMap Copy.writes) = some p.out ∧
    ∀ stride schedule, List.Perm schedule (splitAll stride (ops.flatMap Copy.writes)) →
      Relr.ByteStore.batch old schedule = some p.out := by
  obtain ⟨_,_,_,_,_,pass,valid,_⟩ := Predict.sound made
  simp only [preflight,Bool.and_eq_true] at pass
  simp only [selected pure]
  exact ⟨safe pass.1.1.1.1,valid.wrote,valid.schedule⟩

open Partition
open LinkObjects

private theorem partLen {a p xs} (read : Predict.inputPart a p = .ok xs) :
    xs.length = p.size := by
  obtain ⟨_,_,rest⟩ := bind_read read
  split at rest
  · obtain ⟨_,shape,done⟩ := bind_read rest
    cases done
    have h := LinkObjects.checked shape
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [Relr.Store.read_length]
    exact h.1.1.1.2
  · contradiction

theorem active {before now hashed p} (made : Predict.predict old before now hashed = .ok p)
    (c : Copy) (mem : c ∈ p.edits.map Body.copy) : c.input ≠ [] := by
  obtain ⟨b,inEdits,rfl⟩ := List.mem_map.mp mem
  obtain ⟨_,_,_,read,_⟩ := Predict.sound made
  obtain ⟨pair,_,part,selected,body⟩ :=
    (Predict.coverage read).2 b inEdits
  have pos : part.size ≠ 0 := by
    have hit := (List.mem_filter.mp (List.mem_mergeSort.mp selected)).2
    simp only [Bool.and_eq_true,bne_iff_ne] at hit
    exact hit.2
  obtain ⟨_,_,rest⟩ := bind_read body
  obtain ⟨_,new,rest⟩ := bind_read rest
  obtain ⟨_,_,done⟩ := bind_read rest
  cases done
  exact fun eq => pos ((partLen new).symm.trans (List.length_eq_zero_iff.mpr eq))

private theorem room {cs : List Copy} {n lo}
    (bounded : ∀ c ∈ cs, lo ≤ c.base ∧ finish c ≤ n ∧ c.input ≠ [])
    (start : lo ≤ n) (order : cs.Pairwise (fun x y => finish x ≤ y.base)) :
    lo + cs.length ≤ n := by
  induction cs generalizing lo with
  | nil => exact start
  | cons c cs ih =>
    obtain ⟨first,fit,ne⟩ := bounded c List.mem_cons_self
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp order
    have rest := ih (fun x m => ⟨earlier x m,(bounded x (List.mem_cons_of_mem c m)).2⟩) fit tail
    have := List.length_pos_iff.mpr ne
    unfold finish at *
    rw [List.length_cons]
    omega

theorem bound {before now hashed p} (made : Predict.predict old before now hashed = .ok p)
    {ops : List Copy} (sub : ops.Sublist (p.edits.map Body.copy)) : ops.length ≤ old.size := by
  obtain ⟨_,_,_,_,_,pass,_⟩ := Predict.sound made
  simp only [preflight,Bool.and_eq_true] at pass
  have prep : Parallel.prepare old.size ops := subset pass.1.1.1.1 sub
  obtain ⟨all,sep⟩ := Parallel.checked prep
  obtain ⟨perm,order⟩ := arranged ops
  have pairs := adjacent.mp ((sorted perm order).mpr sep)
  have equal : Parallel.tasks ops = ops :=
    List.filter_eq_self.mpr (fun c m => by simp [active made c (sub.subset m)])
  rw [equal] at perm
  rw [← perm.length_eq,← Nat.zero_add (arrange ops).length]
  exact room (fun c m => ⟨Nat.zero_le _,(all c (perm.mem_iff.mp m)).1,
    active made c (sub.subset (perm.mem_iff.mp m))⟩) (Nat.zero_le _) pairs

theorem count {before now hashed p} (made : Predict.predict old before now hashed = .ok p) :
    (windows (bytes old) p.edits).length ≤ old.size :=
  bound made (List.Sublist.map _ (List.filter_sublist ..))

end LinkPatch.Launch
