import DriverReplayTail

/-! Per-index FIFO constraints suffice for a barrier. Apply them to a split
section job interrupted by the program headers on the static queue. -/
namespace DriverJobPair
open DriverJobJoin LinkRoutes DriverReplayTail

/-- Include indices beyond the queue, whose histories must be empty. -/
theorem joined_iff (q : Queue) (es : List Event) :
    joined q es = true ↔ ∀ i, history i es = q[i]?.getD [] := by
  refine ⟨history_eq, ?_⟩
  induction es generalizing q with
  | nil =>
    intro h
    apply List.all_eq_true.mpr
    intro xs m
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp m
    have e := h i
    simp [history,hi,eq] at e
    simp [← e]
  | cons event es ih =>
    obtain ⟨j,a⟩ := event
    intro h
    have head := h j
    cases atJob : q[j]? with
    | none => simp [history,atJob] at head
    | some xs =>
      simp [history,atJob] at head
      subst xs
      have more : joined (q.set j (history j es)) es = true := by
        apply ih
        intro i
        by_cases eq : i = j
        · subst i
          obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atJob
          simp [bound]
        · simpa [history,List.getElem?_set,eq,Ne.symm eq] using h i
      simpa [joined,atJob,history] using more

private def block (i : Nat) (xs : List Action) : List Event := xs.map (i,·)

private theorem project (i j : Nat) (xs : List Action) :
    history i (block j xs) = if i = j then xs else [] := by
  by_cases h : i = j <;> induction xs <;> simp_all [history,block]

private theorem append (i : Nat) (xs ys : List Event) :
    history i (xs ++ ys) = history i xs ++ history i ys :=
  List.filterMap_append

/-- Header job 4 yields after the ELF header. Job 0 yields after k stores,
then resumes after the program headers. The empty dynamic job still returns. -/
def events (s : Static) (k : Nat) : List Event :=
  let sectionBytes := s.content.inputs ++ s.content.notes
  block 4 ((DriverWriters.stores [(0,s.elf)]).map some) ++
  block 0 ((sectionBytes.take k).map some) ++
  block 4 ((DriverWriters.stores [(64,s.phdr)]).map some ++ [none]) ++
  block 0 ((sectionBytes.drop k).map some ++ [none]) ++
  block 1 [none] ++
  block 2 ((DriverWriters.stores s.frames).map some ++ [none]) ++
  block 3 (s.tables.map some ++ [none])

theorem complete (s : Static) (k : Nat) :
    joined (jobs s.queue) (events s k) = true := by
  apply (joined_iff ..).mpr
  intro i
  simp only [events,append,project]
  match i with
  | 0 =>
    simp [jobs,Static.queue,← List.append_assoc]
  | 1 | 2 | 3 => simp [jobs,Static.queue]
  | 4 => simp [jobs,Static.queue,Static.headers,DriverWriters.stores]
  | i+5 => simp [jobs,Static.queue]

def schedule (s : Static) (k : Nat) :=
  DriverThreads.chunks (DriverWriterReplays.dispatch (events s k))

theorem mixed (s : Static) (k : Nat) : Mixed s.queue (stores (events s k)) :=
  DriverJobJoin.mixed (complete s k)

/-- The dispatcher is total on arbitrary queues. Its result on this particular
queue is the buffer whose table slices survive the join. -/
theorem replay (s : Static) (k : Nat) (h : s.Checked) {capacity touches initial}
    (map : DriverFreshZeros.mapped capacity s.plan.size touches = some initial) :
    Threads (schedule s k) ∧
    schedule s k s.plan.size s.queue = visible initial (events s k) ∧
    s.Result initial (events s k) := by
  have result := s.survives h map (complete s k)
  exact ⟨DriverThreads.chunk_threads _,result.scheduled,result⟩

#print axioms joined_iff
#print axioms complete
#print axioms mixed
#print axioms replay
end DriverJobPair
