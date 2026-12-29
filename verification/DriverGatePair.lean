import DriverFinishGate
import DriverBoundGate

/-! Normal returns on the direct WithoutGc arm, with before_gc and
script_layout absent. Keep the ResolutionOutput boundary inside the
caller. The bb267 replay instead carries the continuation through that
boundary to bytes. They must agree even when completing the link fails.

As in DriverBoundGate, diagnose includes preparation for the call. This
projection needs the native leaf observations, normal drops and the MIR
and foreign-call contracts. It does not establish those contracts. -/
namespace LinkReference.Equivalence.DriverGatePair
open LinkRoutes (Types Calls)
open DriverProductionObserve (Sites Prepared Gates)
open DriverFinishGate (Leaves Ready)
open DriverBoundGate (Returns graph failed replay)

variable {T : Types} {ε G P R D L O : Type}

/-- D retains the post-diagnostic state and captures (including discarded
and pre_core). Pack includes numeric assignments and the shared warning
call. O is the resolution output consumed by finish_link_expanded. -/
structure Work (T : Types) (ε P R D O : Type) where
  before : P → Except ε Unit
  options : P → T.Dropped → T.Shards → Except ε Unit
  preCore : P → T.Classes → Except ε Unit
  pack : D → O
  complete : O → Except ε ByteArray

variable (r : Sites T ε G P R D L) (j : Work T ε P R D O)

def leaves : Leaves T ε P R O where
  before := j.before
  options := j.options
  preCore := j.preCore
  tail pop _ _ := ⟨fun a => (r.diagnose pop a).map j.pack, j.complete⟩

def checkedSites := {r with checked := fun d => j.complete (j.pack d)}

/-- Keep the supplied native FnMut (including all post-resolve writes).
The bound projection uses the original diagnostic callback on that
return. The finish projection runs the caller independently of the
bound field. -/
def inner : Sites T ε G P R D L :=
  DriverBoundGate.install (checkedSites r j)

def joined := DriverFinishGate.project (inner r j) (leaves r j)

variable {r j} {pop : P} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {p : Prepared c x us}

/-- Fuse the two continuations for *any* normally returning diagnostic
path, including iterations through the hint loops. -/
theorem fuse {a : R} {w} (path : Returns (graph (failed (r.diagnose pop a))) 267 w)
    (j : Work T ε P R D O) (win : T.Winners) (pre : T.Classes) :
    let k := (leaves r j).tail pop win pre
    replay (r.diagnose pop a) (joined r j).checked w = some ((k.resume a).bind k.complete) := by
  rw [DriverBoundGate.sequence _ _ path]
  change some ((r.diagnose pop a).bind fun d => j.complete (j.pack d)) =
    some (((r.diagnose pop a).map j.pack).bind j.complete)
  cases r.diagnose pop a <;> rfl

theorem split (r : Sites T ε G P R D L) (j : Work T ε P R D O)
    (pop : P) (win : T.Winners) (pre : T.Classes) :
    DriverFinishGate.Split (inner r j) pop ((leaves r j).tail pop win pre) := by
  intro a _
  have path := DriverBoundGate.sample (failed (r.diagnose pop a))
  have eq := fuse path j win pre
  have replayed := DriverBoundGate.agrees (r := checkedSites r j) path
  exact Option.some.inj (replayed.symm.trans eq)

theorem ready (h : Ready r (leaves r j) pop p) :
    Ready (inner r j) (leaves r j) pop p :=
  ⟨h.before,h.comdat,h.globals,h.options,h.winners,h.classify,h.preCore⟩

/-- Only the table comparisons and kept mask remain after the fork
facts. Neither sequencing equation nor a continuation split is an input. -/
theorem gates (h : Ready r (leaves r j) pop p)
    (kept : ∀ a, r.bind pop = .ok a → r.kept a = c.kept p.dropped)
    (binding : c.bind x us p.dropped p.winners =
      (r.bind pop).toOption.map r.binding)
    (diagnose : ∀ a, r.bind pop = .ok a →
      c.undefined x us (r.binding a) (c.kept p.dropped) =
        (r.diagnose pop a).toOption.map (fun _ => ())) :
    Gates (joined r j) pop p :=
  DriverFinishGate.gates (ready h) (split r j pop _ _) kept binding
    (fun _ _ => DriverBoundGate.projection _ _) diagnose

/-- Discharge the remaining bound premise of DriverFinishGate.nativeGates
on its own sites, without replacing its continuation. This also covers
a resolver whose post-call writes change the diagnostic outcome. -/
theorem nativeBound (h : Ready r (leaves r j) pop p)
    (b : DriverFinishGate.Resolver T ε P R) :
    let n := DriverFinishGate.native (checkedSites r j) (leaves r j) b
    ∀ a, n.bind pop = .ok a → n.bound pop a = (n.diagnose pop a).bind n.checked := by
  intro n a ok
  have start : Ready (checkedSites r j) (leaves r j) pop p :=
    ⟨h.before,h.comdat,h.globals,h.options,h.winners,h.classify,h.preCore⟩
  let s := DriverFinishGate.sites (checkedSites r j) (leaves r j) b
  have left := DriverFinishGate.nativeSplit start b a ok
  have right := split s j pop p.winners p.classes a ok
  exact left.trans (right.symm.trans (DriverBoundGate.projection _ _))

#print axioms nativeBound
#print axioms fuse
#print axioms split
#print axioms gates
end LinkReference.Equivalence.DriverGatePair
