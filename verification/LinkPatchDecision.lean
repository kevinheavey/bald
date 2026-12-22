import LinkPatchSchedule

/-! The same-size, unrelaxed branch of bald-input-patch-compare.
All comparisons use the *preceding output*, never a previous input
or an output after a different operation has already run. -/
namespace LinkPatch.Decision
open Relr Relr.Store Relr.Elf

structure Source where
  copy : Copy
  executable : Bool

inductive Choice where
  | unchanged
  | window
  | gaps (ws : List Write)
  deriving DecidableEq

def Choice.writes (c : Copy) : Choice → List Write
  | .unchanged => []
  | .window => c.writes
  | .gaps ws => ws

/-- A ninth change discards the partial list. Even in that case
the writer must copy the final changed suffix. -/
def decideFor (f : File) (s : Source) : Choice :=
  let dirty := LinkDelta.changed f s.copy.writes
  if dirty.isEmpty then .unchanged
  else if !s.executable && s.copy.windows.length > 1 && dirty.length ≤ 8 then .gaps dirty
  else .window

def select (f : File) (sources : List Source) :=
  sources.flatMap fun s => (decideFor f s).writes s.copy

def full (sources : List Source) := (sources.map Source.copy).flatMap Copy.writes

theorem unchanged_iff (f : File) (s : Source) :
    decideFor f s = .unchanged ↔
      ∀ w ∈ s.copy.writes, read f w.offset w.bytes.length = w.bytes := by
  simp only [decideFor,List.isEmpty_iff]
  split
  · rename_i empty
    simpa [LinkDelta.changed] using empty
  · rename_i dirty
    split <;> simpa [LinkDelta.changed] using dirty

theorem limited {f : File} {s : Source} {ws}
    (ok : decideFor f s = .gaps ws) :
    !s.executable ∧ 1 < s.copy.windows.length ∧ ws ≠ [] ∧ ws.length ≤ 8 ∧
      ws = LinkDelta.changed f s.copy.writes := by
  unfold decideFor at ok
  simp only [List.isEmpty_iff,Bool.and_eq_true,decide_eq_true_eq] at ok
  split at ok
  · contradiction
  split at ok
  · rename_i dirty eligible
    cases ok
    exact ⟨eligible.1.1,eligible.1.2,dirty,eligible.2,rfl⟩
  · contradiction

private theorem one (f : File) (s : Source) :
    let ws := (decideFor f s).writes s.copy
    ws.Sublist s.copy.writes ∧ LinkDelta.changed f ws = LinkDelta.changed f s.copy.writes := by
  simp only [decideFor,List.isEmpty_iff]
  split
  · rename_i empty
    exact ⟨List.nil_sublist _,empty.symm⟩
  split
  · refine ⟨List.filter_sublist,?_⟩
    simp [Choice.writes,LinkDelta.changed,List.filter_filter]
  · exact ⟨.refl _,rfl⟩

theorem trimmed (f : File) (sources : List Source) :
    (select f sources).Sublist (full sources) ∧
      LinkDelta.changed f (select f sources) = LinkDelta.changed f (full sources) := by
  induction sources with
  | nil => exact ⟨.refl _,rfl⟩
  | cons s ss ih =>
    have first := one f s
    simp only [select,full,List.map_cons,List.flatMap_cons]
    refine ⟨first.1.append ih.1,?_⟩
    simp only [LinkDelta.changed,List.filter_append]
    exact congr (congrArg List.append first.2) ih.2

theorem exact_queue (f : File) (sources : List Source) {n}
    (ok : Parallel.prepare n (sources.map Source.copy)) :
    queue f (select f sources) = queue f (full sources) := by
  have apart : (full sources).Pairwise LinkDelta.Apart := (Parallel.isolation ok).1
  obtain ⟨sub,eq⟩ := trimmed f sources
  rw [← LinkDelta.selective f (apart.sublist sub),eq,LinkDelta.selective f apart]

/-- No hypothesis about the bytes in the holes. They remain old in
both files. Whether retaining them is correct for the new link is a
separate relocation obligation. -/
theorem exact (old : ByteArray) (sources : List Source)
    (ok : Parallel.prepare old.size (sources.map Source.copy)) :
    ∃ out, ByteStore.batch old (select (bytes old) sources) = some out ∧
      ByteStore.batch old (full sources) = some out ∧ out.size = old.size ∧
      bytes out = queue (bytes old) (full sources) := by
  have fit : LinkDelta.Fits old.size (full sources) := (Parallel.isolation ok).2
  obtain ⟨sub,_⟩ := trimmed (bytes old) sources
  obtain ⟨x,a⟩ := ByteStore.batchTotal old _ (fun w h => fit w (sub.subset h))
  obtain ⟨y,b⟩ := ByteStore.batchTotal old _ fit
  obtain ⟨sx,content⟩ := ByteStore.batchExact _ _ _ a
  obtain ⟨sy,all⟩ := ByteStore.batchExact _ _ _ b
  rw [exact_queue _ _ ok,← all] at content
  refine ⟨y,?_,b,sy,all⟩
  rw [a]
  apply congrArg some
  refine ByteArray.ext_getElem (sx.trans sy.symm) fun i hi hj => ?_
  have eq := congrFun content i
  exact UInt8.toNat_inj.mp (by simpa only [bytes,dite_eq_left hi,dite_eq_left hj] using! eq)

end LinkPatch.Decision
