import DriverJobJoin
import DriverFreshZeros

/-!
A successful atomic execution of the output jobs. In bald-output's
write_sections the content arm may run alongside dynamic and unwind work,
and the tail can progress independently. Indices here name logical jobs,
not OS threads. A skipped arm can be represented by an empty job with a
logical return. We model a linearization of byte stores, not the Rust
memory model, job extraction, or the reference linker's choice of bytes.
-/
namespace DriverAppliedJobs
open LinkRoutes DriverJobJoin DriverFreshZeros

/-- A live slot holds its unissued stores. Even a live empty slot has
one step left. A retired slot keeps its index. -/
abbrev Slots := List (Option Stores)

/-- An idle tick issues nothing. Otherwise the scheduler selects just an
index. The worker supplies the payload and updates the shared image before
the next tick. A nonexistent or retired worker cannot take a step. -/
def run (s : Slots) (b : ByteArray) : List (Option Nat) → Option (List Event × ByteArray)
  | [] => if s.all Option.isNone then some ([], b) else none
  | none :: ts => run s b ts
  | some i :: ts =>
    match s[i]? with
    | some (some (x :: xs)) =>
      (run (s.set i (some xs)) (store b x) ts).map fun (es,out) => ((i,some x) :: es,out)
    | some (some []) =>
      (run (s.set i none) b ts).map fun (es,out) => ((i,none) :: es,out)
    | _ => none

def applyJobs (ws : List Stores) := run (ws.map some)

private def tokens : Option Stores → List Action
  | none => []
  | some xs => xs.map some ++ [none]

private theorem empty (s : Slots) :
    (s.map tokens).all List.isEmpty = s.all Option.isNone := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    cases a with
    | none => exact ih
    | some xs => cases xs <;> rfl

private theorem sound {s : Slots} {b out : ByteArray} {ts : List (Option Nat)} {es : List Event}
    (h : run s b ts = some (es,out)) :
    joined (s.map tokens) es = true ∧ out = visible b es ∧ es.map Prod.fst = ts.filterMap id := by
  induction ts generalizing s b es with
  | nil =>
    rw [run] at h
    split at h
    · rename_i done
      cases h
      exact ⟨(empty s).trans done,rfl,rfl⟩
    · contradiction
  | cons tick ts ih =>
    cases tick with
    | none => exact ih h
    | some i =>
      rw [run] at h
      split at h
      · rename_i x xs atJob
        obtain ⟨⟨tail,file⟩,more,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨ok,image,ids⟩ := ih more
        rw [List.map_set] at ok
        exact ⟨by simpa [joined,atJob,tokens] using ok,image,congrArg (List.cons i) ids⟩
      · rename_i atJob
        obtain ⟨⟨tail,file⟩,more,eq⟩ := Option.map_eq_some_iff.mp h
        cases eq
        obtain ⟨ok,image,ids⟩ := ih more
        rw [List.map_set] at ok
        exact ⟨by simpa [joined,atJob,tokens] using ok,image,congrArg (List.cons i) ids⟩
      · contradiction

private theorem start (ws : List Stores) : (ws.map some).map tokens = jobs ws := by
  rw [List.map_map]
  rfl

variable {ws : List Stores} {b out : ByteArray} {ts : List (Option Nat)} {es : List Event}

theorem barrier (h : applyJobs ws b ts = some (es,out)) :
    joined (jobs ws) es = true ∧ out = visible b es ∧ es.map Prod.fst = ts.filterMap id := by
  rw [← start]
  exact sound h

theorem returns (h : applyJobs ws b ts = some (es,out)) {i : Nat} {w : Stores}
    (slot : ws[i]? = some w) : history i es = w.map some ++ [none] :=
  completion (barrier h).1 slot

/-- In particular even an omitted zero store, invisible in a fresh
image, prevents this job's observed history from being a successful run. -/
theorem missing {i : Nat} {w : Stores} (slot : ws[i]? = some w)
    (short : (history i es).length ≤ w.length) : applyJobs ws b ts ≠ some (es,out) := by
  intro h
  simp [returns h slot] at short
  omega

private theorem count_history (i : Nat) (es : List Event) :
    (es.map Prod.fst).count i = (history i es).length := by
  induction es with
  | nil => rfl
  | cons event es ih =>
    obtain ⟨j,a⟩ := event
    by_cases eq : i = j
    · subst j
      simp [history] at ih ⊢
      exact ih
    · simp [history,eq,Ne.symm eq] at ih ⊢
      exact ih

/-- No choice of reported log or file can make up for an underscheduled
worker, even when all other workers have already returned. -/
theorem insufficient {i : Nat} {w : Stores} (slot : ws[i]? = some w)
    (short : (ts.filterMap id).count i ≤ w.length) : applyJobs ws b ts = none := by
  cases h : applyJobs ws b ts with
  | none => rfl
  | some result =>
    obtain ⟨es,file⟩ := result
    rw [← (barrier h).2.2,count_history] at short
    exact (missing slot short h).elim

/-- Idle ticks can occur anywhere, including while jobs are partly done. -/
theorem erase_idle (s : Slots) (initial : ByteArray) (ticks : List (Option Nat)) :
    run s initial ((ticks.filterMap id).map some) = run s initial ticks := by
  induction ticks generalizing s initial with
  | nil => rfl
  | cons tick ticks ih =>
    cases tick with
    | none => exact ih s initial
    | some i =>
      change run s initial (some i :: (ticks.filterMap id).map some) = _
      rw [run,run]
      split <;> simp only [ih]

theorem interleaving (h : applyJobs ws b ts = some (es,out)) :
    Mixed ws (stores es) ∧ out = write b (stores es) ∧
    DriverThreads.trace ((indices es).map (·,1)) ws = stores es := by
  obtain ⟨ok,image,_⟩ := barrier h
  exact ⟨DriverJobJoin.mixed ok,image.trans (visible_eq ..),replay_indices ok⟩

/-- A family of successful schedules suffices, including when writers
overlap. The replay plan uses the observed store indices in order. -/
theorem threads (mix : Nat → List Stores → ByteArray)
    (runs : ∀ n ws, ∃ ts es, applyJobs ws (zeros n) ts = some (es,mix n ws)) :
    Threads mix := by
  apply (DriverThreads.threads_iff _).mpr
  intro n ws
  obtain ⟨ts,es,h⟩ := runs n ws
  obtain ⟨_,image,trace⟩ := interleaving h
  exact ⟨(indices es).map (·,1),by rw [DriverThreads.chunks,DriverThreads.run_eq,trace,image]⟩

theorem fresh {capacity n touches} (map : mapped capacity n touches = some b)
    (fits : Bounded n ws) (apart : Apart ws) (h : applyJobs ws b ts = some (es,out)) :
    Replay n ws b out := by
  obtain ⟨ok,image,_⟩ := barrier h
  rw [image,final_file ok b apart]
  exact DriverFreshZeros.replay map fits apart

def dispatch (es : List Event) := es.map fun e => some e.1

private theorem realize {s : Slots} (ok : joined (s.map tokens) es = true) (initial : ByteArray) :
    run s initial (dispatch es) = some (es,visible initial es) := by
  induction es generalizing s initial with
  | nil =>
    change (s.map tokens).all List.isEmpty = true at ok
    rw [empty] at ok
    simp [dispatch,run,ok,visible]
  | cons event es ih =>
    obtain ⟨i,a⟩ := event
    change run s initial (some i :: dispatch es) = _
    cases atJob : s[i]? with
    | none => simp [joined,atJob] at ok
    | some slot =>
      cases slot with
      | none => simp [joined,atJob,tokens] at ok
      | some xs =>
        cases xs with
        | nil =>
          simp [joined,atJob,tokens] at ok
          obtain ⟨rfl,more⟩ := ok
          have step := ih (s := s.set i none) (by rw [List.map_set]; exact more) initial
          simp [run,atJob,step,visible]
        | cons x xs =>
          simp [joined,atJob,tokens] at ok
          obtain ⟨rfl,more⟩ := ok
          have step := ih (s := s.set i (some xs)) (by rw [List.map_set]; exact more)
            (store initial x)
          simp [run,atJob,step,visible]

theorem realizable (initial : ByteArray) :
    joined (jobs ws) es = true ↔
      applyJobs ws initial (dispatch es) = some (es,visible initial es) := by
  rw [← start]
  exact ⟨fun h => realize h initial,fun h => (sound h).1⟩

theorem available (ws : List Stores) (initial : ByteArray) :
    ∃ ts es out, applyJobs ws initial ts = some (es,out) :=
  ⟨_,_,_,(realizable initial).mp (ordered_joined (jobs ws))⟩

/-- The job order alone determines both the log and the result.
Arbitrary idle gaps need no extra barrier events. -/
theorem exact_run :
    applyJobs ws b ts = some (es,out) ↔
      joined (jobs ws) es = true ∧ out = visible b es ∧ es.map Prod.fst = ts.filterMap id := by
  refine ⟨barrier,?_⟩
  rintro ⟨ok,rfl,ids⟩
  unfold applyJobs
  rw [← erase_idle,← ids,List.map_map]
  exact (realizable b).mp ok

/-- A single observed execution on a fresh mapping supplies a total
Threads witness at that call. No schedules for unrelated calls are needed. -/
theorem atCall {capacity n touches} (map : mapped capacity n touches = some b)
    (fits : Bounded n ws) (apart : Apart ws) (h : applyJobs ws b ts = some (es,out)) :
    let mix := DriverThreads.chunks ((indices es).map (·,1))
    Threads mix ∧ mix n ws = out ∧ Replay n ws b out := by
  have valid := fresh map fits apart h
  obtain ⟨_,image,trace⟩ := interleaving h
  refine ⟨DriverThreads.chunk_threads _,?_,valid⟩
  rw [DriverThreads.chunks,DriverThreads.run_eq,trace,image,valid.fresh]

/-- For the static call with an empty dynamic arm, recover the serial
stage order, including moving the notes past unwind. -/
theorem staticReplay {capacity n touches} {one : Content} {unwind tables headers : Stores}
    (map : mapped capacity n touches = some b)
    (fits : Bounded n [one.inputs,[],unwind,one.notes,tables,headers])
    (apart : Apart [one.inputs,[],unwind,one.notes,tables,headers])
    (h : applyJobs [one.inputs ++ one.notes,[],unwind,tables,headers] b ts = some (es,out)) :
    Replay n [one.inputs,[],unwind,one.notes,tables,headers] b out := by
  obtain ⟨ok,image,_⟩ := barrier h
  rw [image,static_file one unwind tables headers b ok apart]
  exact DriverFreshZeros.replay map fits apart

#print axioms barrier
#print axioms returns
#print axioms exact_run
#print axioms atCall
#print axioms missing
#print axioms insufficient
#print axioms erase_idle
#print axioms interleaving
#print axioms threads
#print axioms fresh
#print axioms realizable
#print axioms available
#print axioms staticReplay
end DriverAppliedJobs
