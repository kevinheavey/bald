import LinkReferenceMixedGroup
import LinkResolveArchive

/-! A mixed group keeps every mandatory input in order. At the end
of each search its live and pending rows partition the original rows
with multiplicity, and the remaining archive pool is settled. -/
namespace LinkReference.Sequence.Mixed
open LinkResolve
set_option maxHeartbeats 800000

variable {mode : ArchiveMode} {live pool result : List Object}

private theorem residual (run : Trace mode live pool result) :
    ∃ used, result = live ++ used ∧
      let rest := used.foldl (fun xs o => xs.erase o) pool
      (result ++ rest).Perm (live ++ pool) ∧ Settled mode result rest := by
  induction run with
  | stop done => exact ⟨[],by simp,.refl _,done⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨used,eq,perm,done⟩ := ih
    refine ⟨o :: used,by simp [eq],perm.trans ?_,done⟩
    simpa using (List.perm_cons_erase pull.member).symm.append_left live

theorem search_trace (mode : ArchiveMode) (s : State) :
    let dst := search mode s
    Trace mode s.live s.pending dst.live ∧
    s.live.Sublist dst.live ∧ (dst.live ++ dst.pending).Perm (s.live ++ s.pending) ∧
    Settled mode dst.live dst.pending := by
  have run := (select_exact ⟨s.live,s.pending,mode⟩ _).mp rfl
  obtain ⟨used,eq,perm,done⟩ := residual run
  refine ⟨run,?_⟩
  change select ⟨s.live,s.pending,mode⟩ = s.live ++ used at eq
  simp only [search,eq,List.drop_left]
  rw [eq] at perm done
  exact ⟨List.sublist_append_left ..,perm,done⟩

/-- Order of mandatory objects and conservation of physical occurrences
are preserved when two consecutive input ranges are concatenated. -/
private def Adds (s d : State) (all required : List Object) :=
  (s.live ++ required).Sublist d.live ∧
  (d.live ++ d.pending).Perm (s.live ++ s.pending ++ all)

private theorem Adds.trans {s d t : State} {xs ys us vs : List Object}
    (a : Adds s d xs us) (b : Adds d t ys vs) : Adds s t (xs ++ ys) (us ++ vs) := by
  unfold Adds
  rw [← List.append_assoc,← List.append_assoc]
  exact ⟨(a.1.append_right _).trans b.1,b.2.trans (a.2.append_right _)⟩

private theorem after (mode : ArchiveMode) (s : State) :
    Adds s (search mode s) [] [] := by
  obtain ⟨_,sub,perm,_⟩ := search_trace mode s
  simpa [Adds] using And.intro sub perm

private theorem add_one (mode : ArchiveMode) (s : State) (o : Object) :
    Adds s (add mode s o) [o] [o] := by
  let more := {s with live := s.live ++ [o]}
  have step : Adds s more [o] [o] := by
    refine ⟨.refl _,?_⟩
    dsimp [more]
    rw [List.append_assoc,List.append_assoc]
    exact List.perm_append_comm.append_left _
  unfold add
  split
  · exact step
  · exact step.trans (after mode more)

private theorem add_all (mode : ArchiveMode) (s : State) (rows : List Object) :
    Adds s (rows.foldl (add mode) s) rows rows := by
  induction rows generalizing s with
  | nil => simp [Adds]
  | cons o os ih => exact (add_one mode s o).trans (ih _)

def Batch.mandatory (b : Batch) := if b.required then b.rows else []

private theorem visit_ok (mode : ArchiveMode) (s : State) (b : Batch) :
    Adds s (visit mode s b) b.rows b.mandatory := by
  unfold visit Batch.mandatory
  split
  · exact add_all mode s _
  split
  · let now := search mode ⟨s.live,b.rows⟩
    obtain ⟨_,sub,perm,_⟩ := search_trace mode ⟨s.live,b.rows⟩
    refine ⟨by simpa using sub,?_⟩
    have swap (xs ys zs : List Object) : (xs ++ (ys ++ zs)).Perm (xs ++ zs ++ ys) := by
      rw [List.append_assoc]
      exact List.perm_append_comm.append_left _
    apply (swap now.live s.pending now.pending).trans
    exact (perm.append_right _).trans (by simpa using (swap s.live s.pending b.rows).symm)
  · simpa [Adds] using after mode ⟨s.live,s.pending ++ b.rows⟩

private theorem visit_all (mode : ArchiveMode) (s : State) (bs : List Batch) :
    Adds s (bs.foldl (visit mode) s) (bs.flatMap Batch.rows) (bs.flatMap Batch.mandatory) := by
  induction bs generalizing s with
  | nil => simp [Adds]
  | cons b bs ih => exact (visit_ok mode s b).trans (ih _)

theorem finish_exact (mode : ArchiveMode) (initial : List Object) (bs : List Batch) :
    let d := finish mode initial bs
    (initial ++ bs.flatMap Batch.mandatory).Sublist d.live ∧
    (d.live ++ d.pending).Perm (initial ++ bs.flatMap Batch.rows) ∧
    Settled mode d.live d.pending := by
  have out := (visit_all mode ⟨initial,[]⟩ bs).trans (after mode _)
  simpa [finish,Adds] using
    And.intro out.1 (And.intro out.2 (search_trace mode (bs.foldl (visit mode) ⟨initial,[]⟩)).2.2.2)

end LinkReference.Sequence.Mixed
