import LinkRoutes

/-! The two fallible gates of the ordinary no-GC finish. The owner of the
translated calls keeps its own result types, including the resolution after
diagnosis. Only the projections seen by the table need to agree. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule

variable {T : Types} {c : Calls T} {fs : T.Files} {args : T.Args}
  {mix : Nat → List Stores → ByteArray}

theorem append {s t u : State T} {as bs : List (Atom Call)}
    (first : Does c mix fs args s as t) (rest : Does c mix fs args t bs u) :
    Does c mix fs args s (as ++ bs) u := by
  induction first with
  | nil => exact rest
  | returned step _ ih => exact .returned step (ih rest)
  | failed step _ ih => exact .failed step (ih rest)
  | foreign _ ih => exact .foreign (ih rest)

def serial (n : Nat) (ws : List Stores) := write (zeros n) ws.flatten

/-- dedup_comdats runs beside before finishing its own mask when no
file has groups. resolve_mid and classify_all then join before bind. -/
def forks : List (Atom Call) :=
  [.call .globals true,.call .comdat true,.call .winners true,.call .classify true]

structure Prepared (c : Calls T) (x : T.Settings) (us : List T.Object) where
  shards : T.Shards
  dropped : T.Dropped
  classes : T.Classes
  globals : c.globals x us = some shards
  comdat : c.comdat x us = some dropped
  classify : c.classify x us dropped = some classes
  off : c.collects x = false
  ordinary : c.overlaps x us (c.winners x us dropped shards) = false

namespace Prepared
variable {x : T.Settings} {us : List T.Object} (p : Prepared c x us)

def winners := c.winners x us p.dropped p.shards

def ready (s : State T) :=
  {s with
    shards := some p.shards, dropped := some p.dropped,
    winners := some p.winners, classes := some p.classes}

def kept (s : State T) (b : T.Binding) :=
  {p.ready s with binding := some b, live := some (c.kept p.dropped)}

variable {s : State T} {xs : T.Inputs} (cmd : s.command = some (x,xs))
  (objs : s.objects = some us)
include cmd objs

theorem prepare : Does c mix fs args s forks (p.ready s) := by
  let g := {s with
    shards := some p.shards}
  let d := {g with dropped := some p.dropped}
  let w := {d with winners := some p.winners}
  refine .returned (t := g) ?_ (.returned (t := d) ?_ (.returned (t := w) ?_ (.returned ?_ .nil)))
  · simp [act,cmd,objs,g,p.globals]
  · simp [act,cmd,objs,d,g,p.comdat]
  · simp [act,cmd,objs,w,d,g,winners]
  · simp [act,cmd,objs,ready,w,d,g,p.classify]

theorem collision (bad : c.bind x us p.dropped p.winners = none) :
    Does c mix fs args (p.ready s) [.call .bind false] (p.ready s) := by
  exact .failed (by simp [act,ready,cmd,objs,bad]) .nil

theorem keep {b} (ok : c.bind x us p.dropped p.winners = some b) :
    Does c mix fs args (p.ready s) [.call .bind true,.call .keepAll true] (p.kept s b) := by
  refine .returned (t := {p.ready s with binding := some b}) ?_ (.returned ?_ .nil)
  · simp [act,ready,cmd,objs,ok]
  · simp [act,kept,ready,cmd,p.off,guard]

theorem missing {b} (bad : c.undefined x us b (c.kept p.dropped) = none) :
    Does c mix fs args (p.kept s b) [.call .undefined false] (p.kept s b) := by
  exact .failed (by simp [act,kept,ready,cmd,objs,bad]) .nil

theorem checked {b} (ok : c.undefined x us b (c.kept p.dropped) = some ()) :
    Does c mix fs args (p.kept s b) [.call .undefined true]
      {p.kept s b with checked := some ()} := by
  exact .returned (by simp [act,kept,ready,cmd,objs,ok]) .nil

#print axioms prepare
#print axioms collision
#print axioms keep
#print axioms missing
#print axioms checked
end Prepared
end LinkReference.Equivalence.DriverProductionObserve
