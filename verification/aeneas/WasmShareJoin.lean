import WasmShareWorker

/-! All workers of the parallel walk together. Each mark was won by one call, and each job settles its batch. So in the end every mark is settled,
which is the invariant of the ordered walk with an empty queue. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
namespace WasmReach
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What one job, or the thread that starts them, leaves: its batch, what it won, and what it gave to other jobs. -/
structure Job where
  batch : List Ref
  wins : Node → Prop
  sent : Ref → Prop

/-- What `work_exact` says of a job that did not fail. -/
def Job.Done (objs : List Object) (res : Ref → Ref) (F : Node → Prop) (j : Job) : Prop :=
  (∀ r ∈ j.batch, Settled objs res F (.symbol r)) ∧ ∀ n, j.wins n → Settled objs res F n ∨ ∃ r, n = .symbol r ∧ j.sent r

/-- The marks of `m` as nodes. -/
def Marks.node (m : Marks) : Node → Prop
  | .symbol r => held m.symbols r
  | .code r => held m.code r
  | .data r => held m.data r
  | .global r => Marked.has m.globals r
  | .tag r => Marked.has m.tags r

omit [Calls σ] in
/-- **The parallel walk leaves what the ordered one would find.** `start` has the marks and `q` the queue before it, and `m` the marks that the
threads leave. If no job failed, every start of a job is a job, and every mark was there before or was won by a job, then nothing is left to follow. -/
theorem jobs_exact {objs : List Object} {res : Ref → Ref} {q : List Ref} {start m : Marks} {jobs : List Job} (inv : Inv objs res q start) (good : Sound m)
    (le : Le start m) (queued : ∀ r ∈ q, held m.symbols (res r)) (done : ∀ j ∈ jobs, j.Done objs res (Marks.node m))
    (given : ∀ j ∈ jobs, ∀ r, j.sent r → ∃ k ∈ jobs, r ∈ k.batch) (won : ∀ n, Marks.node m n → Marks.node start n ∨ ∃ j ∈ jobs, j.wins n) :
    Inv objs res [] m ∧ ∀ first, Home objs first start → Home objs first m := by
  have settled : ∀ n, Marks.node m n → Marks.node start n ∨ Settled objs res (Marks.node m) n := by
    intro n h
    rcases won n h with h | ⟨j, mem, h⟩
    · exact .inl h
    · rcases (done j mem).2 n h with h | ⟨r, rfl, out⟩
      · exact .inr h
      · obtain ⟨k, mem, h⟩ := given j mem r out
        exact .inr ((done k mem).1 r h)
  have up : ∀ r, Covered res q start r → Covered res [] m r := fun r h => .inr (h.elim (queued r) (le.symbols _))
  refine ⟨⟨good, fun r o s h ho hs own => ?_, fun r o c h ho hc n mem => ?_, fun r o c h ho hc n mem => ?_⟩, fun first home i h => ?_⟩
  · rcases settled (.symbol r) h with h | h
    · exact Defined.le le (inv.defined r o s h ho hs own)
    · exact h o s ho hs own
  · rcases settled (.code r) h with h | h
    · exact up _ (inv.code r o c h ho hc n mem)
    · exact .inr (h.2 o c ho hc n mem)
  · rcases settled (.data r) h with h | h
    · exact up _ (inv.data r o c h ho hc n mem)
    · exact .inr (h.2 o c ho hc n mem)
  · have old : ∀ {r : Ref}, Present start r.1 → first r.1 ∨ Touched objs m r.1 := fun h => (home _ h).imp id fun t => t.mono le.symbols
    obtain ⟨r, rfl, h | h | h | h⟩ := h
    · exact (settled (.code r) h).elim (fun h => old ⟨r, rfl, .inl h⟩) fun h => .inr h.1
    · exact (settled (.data r) h).elim (fun h => old ⟨r, rfl, .inr (.inl h)⟩) fun h => .inr h.1
    · exact (settled (.global r) h).elim (fun h => old ⟨r, rfl, .inr (.inr (.inl h))⟩) fun h => .inr h.1
    · exact (settled (.tag r) h).elim (fun h => old ⟨r, rfl, .inr (.inr (.inr h))⟩) .inr

/-! ## The jobs -/

open bald_wasm_reachability.worker

variable {W : Type} {inst : Shared W} {res : Ref → Ref} {marks won : W → Node → Prop} {sent : W → Ref → Prop} {objects : Slice Object}

/-- A job that starts with nothing won and does not fail is done. `F` has the marks in the end, when all threads have ended. -/
theorem job_exact (c : Contract inst res marks won sent) (numbered : ∀ o ∈ objects.val, Numbered o) {w w' : W} {batch : Queue}
    (there : ∀ r ∈ batch.val, marks w (.symbol r)) (fresh : ∀ n, ¬won w n) (run : work inst w objects batch = ok (true, w')) {F : Node → Prop}
    (last : ∀ n, marks w' n → F n) : Job.Done objects.val res F ⟨batch.val, won w', sent w'⟩ := by
  obtain ⟨settled, owed⟩ := work_exact c numbered there run
  refine ⟨fun r m => (settled r m).mono last, fun n h => ?_⟩
  rcases owed.all n h with h | h | ⟨r, e, h⟩
  · exact (fresh n h).elim
  · exact .inl (h.mono last)
  · exact .inr ⟨r, e, h.resolve_left (by simp)⟩

omit [Calls σ] in
/-- **The queue is marked** before the jobs start. That thread is done like a job, if what it returns is cut into batches. -/
theorem seed_exact (c : Contract inst res marks won sent) {w w' : W} {q : Slice Ref} {found : Queue} (fresh : ∀ n, ¬won w n) (quiet : ∀ r, ¬sent w r)
    (run : seed inst w objects q = ok (found, w')) {F : Node → Prop} (last : ∀ n, marks w' n → F n) :
    Job.Done objects.val res F ⟨[], won w', (· ∈ found.val)⟩ ∧ (∀ r ∈ q.val, F (.symbol (res r))) ∧ ∀ r ∈ found.val, marks w' (.symbol r) := by
  suffices Owed objects.val res marks won sent w w' found.val ∧ (∀ r, ¬sent w' r) ∧ ∀ r ∈ q.val, marks w' (.symbol (res r)) by
    obtain ⟨owed, silent, all⟩ := this
    refine ⟨⟨by simp, fun n h => ?_⟩, fun r m => last _ (all r m), owed.listed⟩
    rcases owed.all n h with h | h | ⟨r, e, h⟩
    · exact (fresh n h).elim
    · exact .inl (h.mono last)
    · exact .inr ⟨r, e, h.resolve_right (silent r)⟩
  unfold seed at run
  obtain ⟨it, hi, run⟩ := bound run
  cases ok_inj hi
  unfold seed_loop at run
  refine PartialLoop.returns (fun x : core.slice.iter.Iter Ref × W × Queue => x.1.slice.val = q.val ∧ Owed objects.val res marks won sent w x.2.1 x.2.2.val ∧
      (∀ r, ¬sent x.2.1 r) ∧ ∀ j r, j < x.1.i → q.val[j]? = some r → marks x.2.1 (.symbol (res r)))
    (fun y : Queue × W => Owed objects.val res marks won sent w y.2 y.1.val ∧ (∀ r, ¬sent y.2 r) ∧ ∀ r ∈ q.val, marks y.2 (.symbol (res r))) ?_
    ⟨rfl, .base (by simp), quiet, fun _ _ lt => (Nat.not_lt_zero _ lt).elim⟩ run
  rintro ⟨it, w1, q1⟩ x ⟨same, owed, silent, past⟩ step
  dsimp only at same owed silent past step
  unfold seed_loop.body at step
  obtain ⟨⟨o, it1⟩, hn, step⟩ := bound step
  obtain ⟨at_, next⟩ := next_slice hn
  rw [same] at at_
  cases o with
  | none =>
    cases ok_inj step
    refine ⟨owed, silent, fun r m => ?_⟩
    obtain ⟨j, hj⟩ := List.getElem?_of_mem m
    exact past j r (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).1 (List.getElem?_eq_none_iff.mp at_)) hj
  | some r =>
    cases next (by simp)
    simp only [uncurry] at step
    obtain ⟨⟨w2, q2⟩, he, step⟩ := bound step
    cases ok_inj step
    obtain ⟨owed, now, _, more, still⟩ := enqueue_ok c owed he
    refine ⟨same, owed, by rw [still]; exact silent, fun j r' lt hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp lt with lt | rfl
    · exact more _ (past j r' lt hj)
    · cases Option.some.inj (hj.symm.trans at_); exact now

#print axioms jobs_exact
#print axioms job_exact
#print axioms seed_exact
end WasmReach
