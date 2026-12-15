import DynGlibc

/-! One active GSCOPE reader and the waiter serialized by dl_stack_cache_lock.
The exchange and FUTEX_WAKE_PRIVATE are separate scheduling points. -/
namespace Relr.Dynamic.Futex

inductive Flag where
  | unused | used | waiting
  deriving DecidableEq, Repr

inductive Waiter where
  | scan | marked | asleep | check | done
  deriving DecidableEq, Repr

inductive Action where
  | mark | wait | spurious | check | exchange | wake
  deriving DecidableEq, Repr

structure State where
  flag : Flag
  owed : Bool
  waiter : Waiter
  deriving DecidableEq, Repr

def start : State := ⟨.used,false,.scan⟩

/-- wait compares and enqueues atomically. A return can be spurious.
A wake only removes an already queued task, never a future one. -/
def step (s : State) : Action → Option State
  | .mark => if s.waiter != .scan then none else
      if s.flag == .used then some {s with flag := .waiting, waiter := .marked}
      else some {s with waiter := .done}
  | .wait => if s.waiter != .marked then none else
      some {s with waiter := if s.flag == .waiting then .asleep else .check}
  | .spurious => if s.waiter == .asleep then some {s with waiter := .check} else none
  | .check => if s.waiter != .check then none else
      some {s with waiter := if s.flag == .waiting then .marked else .done}
  | .exchange => if s.flag == .unused then none else
      some ⟨.unused,s.flag == .waiting,s.waiter⟩
  | .wake => if s.owed then
      some ⟨s.flag,false,if s.waiter == .asleep then .check else s.waiter⟩ else none

def valid (s : State) : Bool := match s.flag with
  | .used => !s.owed && s.waiter == Waiter.scan
  | .waiting => !s.owed && s.waiter != Waiter.scan && s.waiter != Waiter.done
  | .unused => s.owed || s.waiter != Waiter.asleep

def run (s : State) (actions : List Action) := actions.foldlM step s

theorem stable {s t : State} {a : Action} (h : valid s) (act : step s a = some t) :
    valid t := by
  rcases s with ⟨f,d,w⟩
  cases f <;> cases d <;> cases w <;> simp [valid] at h
  all_goals cases a <;> simp [step] at act <;> subst t <;> decide

theorem invariant {s t : State} {xs : List Action} (h : valid s) (exec : run s xs = some t) :
    valid t := by
  induction xs generalizing s with
  | nil => cases exec; exact h
  | cons a xs ih =>
    cases e : step s a with
    | none => simp [run,List.foldlM,e] at exec
    | some u =>
      apply ih (stable h e)
      simpa [run,List.foldlM,e] using exec

/-- No premature return, no lost wakeup, and an explicit upper bound
on waiter steps after the reader finishes, without a fairness assumption. -/
theorem handshake {s : State} {xs : List Action} (exec : run start xs = some s) :
    (s.waiter = .done → s.flag = .unused) ∧
    (s.waiter = .asleep → s.flag = .waiting ∨ s.owed = true) ∧
    (s.flag = .unused → s.owed = false →
      ∃ ys : List Action, ys.length ≤ 2 ∧ run s ys = some ⟨.unused,false,.done⟩) := by
  have v := invariant (by decide : valid start) exec
  clear exec
  rcases s with ⟨f,d,w⟩
  cases f <;> cases d <;> cases w <;> simp [valid] at v ⊢
  all_goals first | exact ⟨[.mark],by decide⟩ | exact ⟨[.wait,.check],by decide⟩ |
    exact ⟨[.check],by decide⟩ | exact ⟨[],by decide⟩

def number : Flag → Nat
  | .unused => 0
  | .used => 1
  | .waiting => 2

/-- A release by the checked loader owes exactly the wake used by the
protocol. The waiter may execute between these two events. -/
theorem reader {b : ByteArray} (h : Glibc.Hooks) (ok : Glibc.check b) {s : Glibc.State}
    (pc : s.pc = 0x11270) (live : s.done = false) {q r : State}
    (matchFlag : s.flag = number q.flag) (ex : step q .exchange = some r) :
    ∃ u, Glibc.Steps b h s u ∧ u.flag = number r.flag ∧
      u.events = (if r.owed then
        [.system 202 ((s.tp+28)%Glibc.modulus) 129 1 0] else []) ++
        .exchange s.flag :: s.events := by
  have fits : s.flag < 2^32 := by rw [matchFlag]; cases q.flag <;> decide
  obtain ⟨u,steps,flag,_,_,_,events⟩ := Glibc.release (h := h) ok pc live fits
  refine ⟨u,steps,?_⟩
  rcases q with ⟨f,d,w⟩
  cases f <;> simp [step] at ex <;> subst r <;>
    simp [matchFlag,number,flag] at events ⊢ <;> exact events.2

end Relr.Dynamic.Futex
