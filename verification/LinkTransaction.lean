import LinkTransactionMir

/-!
Normal calls in the production output transaction. Events denote calls or
observed branch decisions. Filesystem effects of a successful call remain
explicit premises. In particular the two key writes are best effort.
-/
namespace LinkTransaction

private def reject : Trace := [.refused, .rollback, .abandon, .failure]
private def acceptCommit : Trace := [.accepted, .finish, .success]

/-- All paths that enter the backend case split, including both post-link
failures. A committed invocation never asks to roll back. -/
theorem runtime_exact :
    Mir.runtime = [[.backendError, .rollback, .abandon, .failure], [.earlyError]] ++
      [[Event.linked], [.linked, .dependencies]].flatMap (fun p =>
        [p ++ [.complete, .err] ++ reject,
         p ++ [.complete, .ok, .commit] ++ acceptCommit,
         p ++ [.complete, .ok, .commit] ++ reject]) := by
  decide

theorem complete_before_commit :
    (∀ c ∈ Mir.complete, .success ∈ c → .publish ∈ c ∧ .ok ∈ c ∧ .reports ∈ c) ∧
    (∀ c ∈ Mir.complete, .notify ∈ c → .ok ∈ c) ∧
    (∀ c ∈ Mir.complete, .err ∈ c → .failure ∈ c ∧ .notify ∉ c) ∧
    Mir.commit = [[.publish, .err, .retain, .failure], [.publish, .ok, .clear, .success]] := by
  decide

/-- Compose the dependency write error with the runtime via the returned
Result. Both ways of reaching completion give the same recovery suffix. -/
def dependencyFailures : List Trace :=
  (Mir.complete.filter (·.contains .dependencyError)).flatMap fun c =>
    (Mir.runtime.filter fun w => w.contains .complete &&
      w.contains (if c.getLast? == some .failure then .err else .ok)).map fun w =>
        c ++ w.dropWhile (· != .complete)

theorem dependency_failure :
    dependencyFailures = List.replicate 2
      [.validate, .reports, .dependency, .dependencyError, .failure,
       .complete, .err, .refused, .rollback, .abandon, .failure] := by
  decide

theorem publication :
    (∀ p ∈ Mir.publish, .saveRetractions ∈ p → p = [.install, .ok, .saveRetractions, .success]) ∧
    (∀ p ∈ Mir.publish, .err ∈ p → p = [.install, .err, .failure]) ∧
    (∀ w ∈ Mir.rename, .err ∈ w → w = [.item, .swap, .unstage, .err, .restage, .failure]) ∧
    (∀ w ∈ Mir.rename, .displaced ∈ w → w = [.item, .swap, .unstage, .ok, .displaced, .save]) ∧
    (∀ w ∈ Mir.rename, .takeRecords ∈ w → w = [.done, .takeRecords, .success]) ∧
    Mir.record = [[.record, .queueRetraction]] := by
  decide

/-- The traversal order is the same even on a reported rollback failure.
The per-item removal trace is for ordinary outputs, excluding kept reports. -/
theorem rollback_order :
    Mir.phases = [.failure, .success].map (fun status =>
      [.clear, .retractReverse, .removeReverse, .restoreReverse, status]) ∧
    Mir.retract = [[.retract]] ∧
    Mir.rollbackItem = [[.remove, .err, .report], [.remove, .ok]] ∧
    Mir.rollback = [[.rollback, .err, .report], [.rollback, .ok]] := by
  decide

/-- The guard proves which checks were made. It cannot exclude a race
between checking a path and making a system call on that path. -/
theorem rollback_guards :
    Mir.remove.filter (·.contains .removeOutput) =
      [[.visible, .identity, .same, .regular, .removeOutput]] ∧
    Mir.remove.filter (·.contains .staged) = [[.staged, .removeWorking]] ∧
    Mir.restore.filter (·.contains .restore) = [[.known, .same, .statFailed, .restore]] := by
  decide

/-- One ordinary final path, successful operations and no concurrent
writers. A staged working name is distinct from this path. With no saved
predecessor the restore loop has no iteration for this path. -/
def applyRollback {α : Type} (current : Option α) (saved : Option (α × Trace))
    (remove : Trace) : Option α :=
  let remaining := if remove.contains .removeOutput then none else current
  match saved with
  | none => remaining
  | some (old, restore) => if restore.contains .restore then some old else remaining

/-- Recovery distinguishes a saved predecessor from an inode reused in
place. The same visible removal step can yield either outcome. -/
theorem rollback_effect {α : Type} (old new : α) :
    (Mir.remove.filter (·.contains .staged)).map (applyRollback (some old) none) = [some old] ∧
    (Mir.remove.filter (·.contains .removeOutput)).map (applyRollback (some new) none) = [none] ∧
    ((Mir.restore.filter (·.contains .restore)).flatMap fun restore =>
      (Mir.remove.filter (·.contains .removeOutput)).map
        (applyRollback (some new) (some (old, restore)))) = [some old] := by
  rw [rollback_guards.1, rollback_guards.2.1, rollback_guards.2.2]
  exact ⟨rfl, rfl, rfl⟩

theorem null_protocol :
    Mir.nullCommit.filter (·.contains .failure) =
      [[.openCache, .prepareIfOpen, .touch, .err, .failure]] ∧
    (∀ w ∈ Mir.nullCommit, .publish ∈ w → .touch ∈ w ∧ .ok ∈ w ∧ .ready ∈ w) ∧
    (∀ w ∈ Mir.prepareNull, .changed ∈ w →
        w = [.repairs, .renameIfNeeded, .changed, .checksum, .test]) ∧
    Mir.publishNull.filter (·.contains .write) =
      [[.existing, .stat, .times, .write], [.restored, .identity, .writeMarker, .write]] := by
  decide

/-- Neither invalidation write overlaps even one byte of the cache's output
identity or its timestamps. Mir.keys extracts only 8-byte writes. -/
theorem distinct_writes :
    Mir.ranges = [(120, 80), (128, 16)] ∧
    (∀ key ∈ Mir.keys, ∀ field ∈ Mir.ranges, key.1 + 8 ≤ field.1) := by
  decide

/-- Compose a successful patch preparation with the identity publication
step. The only legal input to seal is a settled, prepared transaction. -/
def markerPaths : List Trace :=
  Mir.prepare.flatMap fun prep =>
    (Mir.patch.filter fun p => p.contains .prepareIfOpen &&
      p.contains (if prep.getLast? == some .ready then .ready else .failed)).flatMap fun patch =>
        if patch.contains .seal then
          (Mir.sealPatch.filter (·.contains .writeMarker)).flatMap fun s =>
            Mir.marker.map (fun m => prep ++ patch.drop 4 ++ s ++ m)
        else []

theorem marker_protocol :
    (∀ p ∈ Mir.patch, p.head? = some .mark) ∧
    (∀ p ∈ Mir.patch, .seal ∈ p →
        p = [.mark, .openCache, .prepareIfOpen, .ready, .settle, .seal]) ∧
    markerPaths = [[Event.hasRoot, .withdraw, .ok], [.noRoot]].map (fun p =>
      p ++ [.repairs, .fields, .renameIfNeeded, .checksum, .codeRoot, .goodFields, .ready,
            .settle, .seal, .identity, .present, .writeMarker, .crashPoint, .identity, .write]) := by
  decide

theorem abandonment :
    Mir.abandon = [[.check, .cold], [.check, .fast, .withdraw]] ∧
    Mir.disown = [[.absent], [.loaded, .openCache, .err],
      [.loaded, .openCache, .ok, .renameKey, .strictKey, .writeBoth, .collect]] ∧
    Mir.keys = [(112, 0), (32, 0)] := by
  decide

/-- Abstract effects at disjoint cache word starts. Failure to write one
word need not leave it intact, so its new value is arbitrary. -/
def disowned (cache : Nat → Nat) (written : Nat → Bool) (partialValue : Nat → Nat) : Nat → Nat :=
  Mir.keys.foldl (fun current write offset =>
    if offset = write.1 then
      if written offset then write.2 else partialValue offset
    else current offset) cache

theorem withdrawal (cache partialValue : Nat → Nat) (written : Nat → Bool) :
    (written 112 → disowned cache written partialValue 112 = 0) ∧
    (written 32 → disowned cache written partialValue 32 = 0) ∧
    (∀ i, i ≠ 112 → i ≠ 32 → disowned cache written partialValue i = cache i) := by
  unfold disowned
  rw [abandonment.2.2]
  refine ⟨fun h => ?_, fun h => ?_, fun i hn hs => ?_⟩
  · simp [h]
  · simp [h]
  · simp [hn, hs]

/-- Inline the rollback and key withdrawal calls on a dependency failure,
specializing to fast completion and an opened cache file. -/
def fastRecovery (w rollback : Trace) : List Trace :=
  (Mir.abandon.filter (·.contains .fast)).flatMap fun a =>
    (Mir.disown.filter (·.contains .ok)).map fun disown =>
      w.flatMap fun e => match e with
        | .rollback => rollback
        | .abandon => a ++ (if a.contains .withdraw then disown else [])
        | _ => [e]

/-- A reported rollback error still reaches both key write attempts, even
though restoring the output could itself have failed. -/
theorem late_fast_recovery :
    ∀ w ∈ dependencyFailures, ∀ rollback ∈ Mir.rollback,
      fastRecovery w rollback =
        [[.validate, .reports, .dependency, .dependencyError, .failure,
          .complete, .err, .refused] ++ rollback ++
         [.check, .fast, .withdraw, .loaded, .openCache, .ok,
          .renameKey, .strictKey, .writeBoth, .collect, .failure]] := by
  decide

end LinkTransaction
