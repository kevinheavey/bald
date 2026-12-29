import DriverEmptyUnwind
import DriverEmptyUnwindFrame

/-! Interface to the direct GNU PC32 frame result. The reference scan
and the copy of the resulting IDs into the assigned writer layout are
separate obligations. Size alone does not determine the writer guard. -/
namespace LinkReference.Equivalence.DriverEmptyUnwind
open LinkRoutes DriverJobJoin DriverProductionObserve
open DriverProductionObserve.WriterShortcut

variable {T : Types} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {b : T.Binding} {k : T.Classes} {live : Nat → Nat → Bool}
  {D F S Par I E A : Type}

/-- Local frame and assignment projections. The continuation includes
the rest of prepare_tail. The copy law concerns arbitrary returned IDs,
including a section allocated because of an input reference. -/
structure FrameSite (plan : Layout c x us b k live) (m : Fields D F S) where
  checked : Bool
  size : UInt64
  referenced : Option Bool
  allocate : Unit → S
  finish : Ids S → Option T.Shape
  frame : c.frames x us b plan.shape c.first = (do
    let ids ← attach checked none false size
    let actual ← deliver ids referenced allocate
    finish actual)
  copy : ∀ ids shape, finish ids = some shape →
    c.assign x us b shape c.first = some plan.addresses → m.eh_sec = ids.1

variable {plan : Layout c x us b k live} {m : Fields D F S}

theorem FrameSite.guard (site : FrameSite plan m) (empty : site.size = 0)
    (miss : site.referenced = some false) : m.eh_sec = none := by
  have path := site.frame.symm.trans plan.hframes
  rw [empty,attached,miss] at path
  exact site.copy (none,none) plan.frames path plan.hassign

/-- The two post-diagnostic equalities are exactly Output.objects and
Output.binding. Jobs use the original objects and binding. No condition
on the dynamic job, the content result or the bytes after the borrow. -/
theorem direct {post : List T.Object} {binding : T.Binding}
    {plan : Layout c x post binding k live}
    (objects : post = us) (same : binding = b)
    (site : FrameSite plan m) (empty : site.size = 0) (miss : site.referenced = some false)
    (info : m.info = none) (ifunc : m.ifunc_sections = none) (interp : m.interp_phdr = none)
    (serial : Bool) (callbacks : CallsAt Par I E A) (par : Par) (z : ByteArray)
    (observe : Block → Option Stores)
    (call : c.unwind x post binding (c.sections plan.frames) plan.addresses =
      scheduled (execute m serial callbacks par z) observe)
    (w : Writers c x us b plan.frames plan.addresses) :
    w.three = [] ∧ ∀ es, joined (queue w) es = true → history 2 es = [none] := by
  subst post binding
  have join := ordered_joined (queue w)
  have eq := noFrames w join (issuedOfSchedule w join call) info ifunc interp (site.guard empty miss)
  refine ⟨eq,fun es ok => ?_⟩
  rw [completion ok (i := 2) (w := w.three) rfl,eq]
  rfl

#print axioms FrameSite.guard
#print axioms direct
end LinkReference.Equivalence.DriverEmptyUnwind
