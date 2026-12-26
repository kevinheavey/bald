import LinkRoutes

/-! Stream 77. A writer keeps its position even when its queue empties.
A dispatch takes a prefix of one queue. After the last dispatch the driver
joins by draining the remaining queues in order. No separation of addresses
is required to realize a trace. -/
namespace DriverThreads
open LinkRoutes LinkSchedule

private theorem before (p : Stores) {xs ys zs : Stores} (h : Interleave xs ys zs) :
    Interleave (p ++ xs) ys (p ++ zs) := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact .left ih

private theorem ahead (p : Stores) {xs ys zs : Stores} (h : Interleave xs ys zs) :
    Interleave xs (p ++ ys) (p ++ zs) := by
  induction p with
  | nil => exact h
  | cons _ _ ih => exact .right ih

theorem drain (ws : List Stores) : Mixed ws ws.flatten := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih =>
    apply Mixed.cons ih
    simpa using before w (ahead ws.flatten .nil)

theorem write_drain (ws : List Stores) (b : ByteArray) :
    ws.foldl write b = write b ws.flatten := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, List.flatten_cons, write_append]

/-- Run each writer directly on the file left by the previous writer. -/
def serial (n : Nat) (ws : List Stores) := ws.foldl write (zeros n)

theorem serial_threads : Threads serial :=
  fun n ws => ⟨_, drain ws, write_drain ws (zeros n)⟩

/-- An unknown writer does nothing. An oversized request drains one writer. -/
def pull (count : Nat) : Nat → List Stores → Stores × List Stores
  | _, [] => ([], [])
  | 0, w :: ws => (w.take count, w.drop count :: ws)
  | i+1, w :: ws =>
    let (p, rest) := pull count i ws
    (p, w :: rest)

theorem pull_mixed (count i : Nat) (ws : List Stores) {all : Stores}
    (h : Mixed (pull count i ws).2 all) : Mixed ws ((pull count i ws).1 ++ all) := by
  induction i generalizing ws all with
  | zero =>
    cases ws with
    | nil => exact h
    | cons w ws =>
      change Mixed (w.drop count :: ws) all at h
      cases h with
      | cons tail step =>
        have whole := before (w.take count) step
        rw [List.take_append_drop] at whole
        exact .cons tail whole
  | succ i ih =>
    cases ws with
    | nil => exact h
    | cons w ws =>
      change Mixed (w :: (pull count i ws).2) all at h
      cases h with
      | cons tail step => exact .cons (ih ws tail) (ahead (pull count i ws).1 step)

/-- Each pair gives the zero-based writer index and the number of stores. -/
abbrev Plan := List (Nat × Nat)

def trace : Plan → List Stores → Stores
  | [], ws => ws.flatten
  | (i,k) :: more, ws =>
    let (p, rest) := pull k i ws
    p ++ trace more rest

def run : Plan → List Stores → ByteArray → ByteArray
  | [], ws, b => ws.foldl write b
  | (i,k) :: more, ws, b =>
    let (p, rest) := pull k i ws
    run more rest (write b p)

theorem trace_mixed (plan : Plan) (ws : List Stores) : Mixed ws (trace plan ws) := by
  induction plan generalizing ws with
  | nil => exact drain ws
  | cons job _ ih =>
    obtain ⟨i,k⟩ := job
    exact pull_mixed k i ws (ih _)

theorem run_eq (plan : Plan) (ws : List Stores) (b : ByteArray) :
    run plan ws b = write b (trace plan ws) := by
  induction plan generalizing ws b with
  | nil => exact write_drain ws b
  | cons job _ ih =>
    obtain ⟨i,k⟩ := job
    simp only [run, trace, write_append, ih]

def chunks (plan : Plan) (n : Nat) (ws : List Stores) := run plan ws (zeros n)

/-- Even the choice of schedule may depend on the file size and queues. -/
theorem scheduled (choose : Nat → List Stores → Plan) :
    Threads (fun n ws => chunks (choose n ws) n ws) :=
  fun n ws => ⟨_, trace_mixed _ ws, run_eq _ ws (zeros n)⟩

theorem chunk_threads (plan : Plan) : Threads (chunks plan) :=
  scheduled fun _ _ => plan

theorem agrees (plan : Plan) (n : Nat) {ws : List Stores} (free : Apart ws) :
    chunks plan n ws = serial n ws :=
  (run_eq plan ws (zeros n)).trans (threads (trace_mixed plan ws) free _)

end DriverThreads
