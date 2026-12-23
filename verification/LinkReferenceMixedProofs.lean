import LinkReferenceMixedGroup
import LinkResolveArchive

/-! A mixed group keeps every mandatory input in order. At the end
of each search its live and pending rows partition the original rows
with multiplicity, and the remaining archive pool is settled. -/
namespace LinkReference.Sequence.Mixed
open LinkResolve
set_option maxHeartbeats 800000

variable {mode : ArchiveMode} {live pool result : List Object}

private theorem erased (used : List Object) {xs ys : List Object} (perm : xs.Perm ys) :
    (used.foldl (fun xs o => xs.erase o) xs).Perm (used.foldl (fun xs o => xs.erase o) ys) := by
  induction used generalizing xs ys with
  | nil => exact perm
  | cons o used ih => exact ih (perm.erase o)

private theorem residual (run : Trace mode live pool result) :
    ∃ used, result = live ++ used ∧
      let rest := used.foldl (fun xs o => xs.erase o) pool
      (result ++ rest).Perm (live ++ pool) ∧ Settled mode result rest := by
  induction run with
  | stop done => exact ⟨[],by simp,.refl _,done⟩
  | @step live pool o result pull _ ih =>
    obtain ⟨used,eq,perm,done⟩ := ih
    have same : ((o :: used).foldl (fun xs o => xs.erase o) pool).Perm
        (used.foldl (fun xs o => xs.erase o) (LinkResolve.remainder mode pool o)) :=
      erased used (remainder_perm mode pool o).symm
    refine ⟨o :: used,by simp [eq],(same.append_left result).trans (perm.trans ?_),?_⟩
    · simpa using (((remainder_perm mode pool o).cons o).trans
        (List.perm_cons_erase pull.member).symm).append_left live
    · exact fun d m hard x mem => done d m hard x (same.mem_iff.mp mem)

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

private theorem push (s : State) (o : Object) : Adds s {s with live := s.live ++ [o]} [o] [o] := by
  refine ⟨.refl _,?_⟩
  dsimp only
  rw [List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _

private theorem add_all (mode : ArchiveMode) (s : State) (rows : List Object) :
    Adds s (rows.foldl (add mode) s) rows rows := by
  induction rows generalizing s with
  | nil => simp [Adds]
  | cons o os ih => exact ((push s o).trans (after mode _)).trans (ih _)

private theorem visit_ok (mode : ArchiveMode) (s : State) (b : Batch) :
    Adds s (visit mode s b) b.rows b.mandatory := by
  unfold visit Batch.mandatory
  split
  · exact add_all mode s _
  · simpa [Adds] using after mode ⟨s.live,s.pending ++ b.rows⟩

private theorem visit_all (mode : ArchiveMode) (s : State) (bs : List Batch) :
    Adds s (bs.foldl (visit mode) s) (bs.flatMap Batch.rows) (bs.flatMap Batch.mandatory) := by
  induction bs generalizing s with
  | nil => simp [Adds]
  | cons b bs ih => exact (visit_ok mode s b).trans (ih _)

theorem rows_cons (t : Tree Batch) (ts : List (Tree Batch)) : rows (t :: ts) = rows [t] ++ rows ts := by
  simp [rows,Tree.leavesAll]

theorem mandatory_cons (t : Tree Batch) (ts : List (Tree Batch)) :
    mandatory (t :: ts) = mandatory [t] ++ mandatory ts := by
  simp [mandatory,Tree.leavesAll]

theorem group_rows (ts : List (Tree Batch)) : rows [.group ts] = rows ts := by
  simp [rows,Tree.leavesAll,Tree.leaves]

theorem group_mandatory (ts : List (Tree Batch)) : mandatory [.group ts] = mandatory ts := by
  simp [mandatory,Tree.leavesAll,Tree.leaves]

/-- A pass moves members from the group to the link. It admits each
mandatory object once, in order, however often the group is scanned. -/
private def Scans (live : List Object) (ts : List (Tree Batch)) (next : List Object)
    (us : List (Tree Batch)) :=
  (live ++ mandatory ts).Sublist next ∧ (next ++ rows us).Perm (live ++ rows ts) ∧ mandatory us = []

private theorem Scans.trans {l m n : List Object} {ts us vs : List (Tree Batch)}
    (a : Scans l ts m us) (b : Scans m us n vs) : Scans l ts n vs := by
  refine ⟨a.1.trans ?_,b.2.1.trans a.2.1,b.2.2⟩
  simpa [a.2.2] using b.1

private theorem once_ok (live : List Object) (b : Batch) :
    Scans live [.leaf b] (once live b).1 [.leaf (once live b).2] := by
  simp only [Scans,rows,mandatory,Tree.leavesAll,Tree.leaves,List.append_nil,List.flatMap_cons,
    List.flatMap_nil,once,Batch.mandatory]
  split
  · simp
  · rename_i h
    obtain ⟨_,sub,perm,_⟩ := search_trace .gnu ⟨live,b.rows⟩
    simpa [h] using And.intro sub perm

private theorem across_ok {f : List Object → Tree Batch → List Object × Tree Batch}
    (ok : ∀ live t, Scans live [t] (f live t).1 [(f live t).2]) (live : List Object)
    (ts : List (Tree Batch)) : Scans live ts (across f live ts).1 (across f live ts).2 := by
  induction ts generalizing live with
  | nil => simp [Scans,across,rows,mandatory,Tree.leavesAll]
  | cons t ts ih =>
    have a := ok live t
    have b := ih (f live t).1
    simp only [across]
    refine ⟨?_,?_,?_⟩
    · rw [mandatory_cons,← List.append_assoc]
      exact (a.1.append_right _).trans b.1
    · rw [rows_cons,rows_cons t ts,← List.append_assoc,← List.append_assoc]
      have swap (xs ys zs : List Object) : (xs ++ ys ++ zs).Perm (xs ++ zs ++ ys) := by
        rw [List.append_assoc,List.append_assoc]
        exact List.perm_append_comm.append_left _
      exact (swap ..).trans ((b.2.1.append_right _).trans ((swap ..).trans (a.2.1.append_right _)))
    · rw [mandatory_cons,a.2.2,b.2.2,List.nil_append]

private theorem leaves_map (f : Batch → Batch) (ts : List (Tree Batch)) :
    Tree.leavesAll (Tree.mapAll f ts) = (Tree.leavesAll ts).map f := by
  apply Tree.leavesAll.induct (α := Batch)
    (motive_1 := fun t => Tree.leaves (Tree.map f t) = (Tree.leaves t).map f)
    (motive_2 := fun ts => Tree.leavesAll (Tree.mapAll f ts) = (Tree.leavesAll ts).map f)
  all_goals intros
  all_goals simp_all [Tree.leaves,Tree.leavesAll,Tree.map,Tree.mapAll]

private theorem spend_ok (live : List Object) (bs : List Batch) :
    (live ++ bs.flatMap Batch.mandatory ++ (bs.map spend).flatMap Batch.rows).Perm
      (live ++ bs.flatMap Batch.rows) ∧ (bs.map spend).flatMap Batch.mandatory = [] := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have tail := (List.perm_append_left_iff live).mp (by simpa only [List.append_assoc] using ih.1)
    refine ⟨?_,by simpa [spend,Batch.mandatory] using
      ⟨by split <;> simp_all,by simpa [spend,Batch.mandatory] using ih.2⟩⟩
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left live
    by_cases h : b.required
    · simpa only [spend,Batch.mandatory,h,ite_true,List.nil_append,List.append_assoc] using tail.append_left b.rows
    · simp only [spend,Batch.mandatory,h,Bool.false_eq_true,ite_false,List.nil_append]
      refine List.Perm.trans ?_ (tail.append_left b.rows)
      rw [← List.append_assoc,← List.append_assoc]
      exact List.perm_append_comm.append_right _

private theorem pass_ok (n : Nat) (live : List Object) (t : Tree Batch) :
    Scans live [t] (pass n live t).1 [(pass n live t).2] := by
  induction n generalizing live t with
  | zero =>
    cases t with
    | leaf b => exact once_ok live b
    | group ts =>
      have h := spend_ok live (Tree.leavesAll ts)
      have e := leaves_map spend ts
      simp only [Scans,pass,group_rows,group_mandatory]
      refine ⟨.refl _,?_,?_⟩
      · simpa only [rows,mandatory,e] using h.1
      · simpa only [mandatory,e] using h.2
  | succ n ih =>
    cases t with
    | leaf b => exact once_ok live b
    | group ts =>
      have a := across_ok (fun l t => ih l t) live ts
      have wrap {l m : List Object} {xs ys : List (Tree Batch)} (h : Scans l xs m ys) :
          Scans l [.group xs] m [.group ys] := by
        simpa only [Scans,group_rows,group_mandatory] using h
      simp only [pass]
      split
      · exact wrap a
      · exact (wrap a).trans (ih _ _)

theorem finish_exact (mode : ArchiveMode) (initial : List Object) (bs : List (Tree Batch)) :
    let d := finish mode initial bs
    (initial ++ mandatory bs).Sublist d.live ∧
    (d.live ++ d.pending).Perm (initial ++ rows bs) ∧
    Settled mode d.live d.pending := by
  unfold finish
  split
  · have h := pass_ok (steps bs) initial (.group bs)
    simp only [Scans,group_rows bs,group_mandatory bs] at h
    obtain ⟨_,sub,perm,done⟩ := search_trace mode ⟨_,rows [(pass (steps bs) initial (.group bs)).2]⟩
    exact ⟨h.1.trans sub,perm.trans h.2.1,done⟩
  · have out := (visit_all mode ⟨initial,[]⟩ (Tree.leavesAll bs)).trans (after mode _)
    simp only [Adds,List.append_nil] at out
    exact ⟨out.1,out.2,(search_trace mode _).2.2.2⟩

end LinkReference.Sequence.Mixed
