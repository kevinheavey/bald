import LinkRoutesMir

/-! One layout round of the direct route, starting at the state after
the undefined check. Placement precedes the scan in this interleaving.
Both consume the same bin, and the writer gets the shape after frames. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule

def layoutTrace : List (Atom Call) :=
  [.bin,.references,.place,.scan,.shape,.frames,.assign,.settled].map
    (fun k : Call => .call k true)

variable {T : Types} {c : Calls T} {mix : Nat → List Stores → ByteArray}
  {fs : T.Files} {args : T.Args} {s : State T}

/-- Values shared by the two forks and the equations that produce them. -/
structure Layout (c : Calls T) (x : T.Settings) (us : List T.Object) (b : T.Binding)
    (k : T.Classes) (l : Nat → Nat → Bool) where
  bin : T.Bin
  refs : T.References
  placed : T.Placed
  slots : T.Slots
  shape : T.Shape
  frames : T.Shape
  addresses : T.Addresses
  hbin : c.bin x us k l = some bin
  href : c.references x us b c.first = some refs
  hplace : c.place x us b bin c.first = some placed
  hscan : c.scan x us b bin refs c.first = some slots
  hshape : c.shape x us b placed slots c.first = some shape
  hframes : c.frames x us b shape c.first = some frames
  hassign : c.assign x us b frames c.first = some addresses
  hnext : c.next x us b c.first addresses = none

/-- The final guard tests the assigned addresses at the initial hint.
No choice of a last round, driver replay or writer is needed. -/
theorem Layout.does {x xs us b k l} (layout : Layout c x us b k l)
    (cmd : s.command = some (x,xs)) (objs : s.objects = some us)
    (bound : s.binding = some b) (cls : s.classes = some k) (live : s.live = some l)
    (hint : s.hints = c.first) :
    Does c mix fs args s layoutTrace {s with
      bin := some layout.bin, references := some layout.refs, placed := some layout.placed,
      slots := some layout.slots, shape := some layout.shape, frames := some layout.frames,
      addresses := some layout.addresses, settled := some ()} := by
  obtain ⟨bin,refs,placed,slots,shape,frames,addresses,
    hbin,href,hplace,hscan,hshape,hframes,hassign,hnext⟩ := layout
  let bins := {s with bin := some bin}
  let referenced := {bins with references := some refs}
  let located := {referenced with placed := some placed}
  let scanned := {located with slots := some slots}
  let shaped := {scanned with shape := some shape}
  let framed := {shaped with frames := some frames}
  let assigned := {framed with addresses := some addresses}
  refine .returned (t := bins) ?_ (.returned (t := referenced) ?_
    (.returned (t := located) ?_ (.returned (t := scanned) ?_
    (.returned (t := shaped) ?_ (.returned (t := framed) ?_
    (.returned (t := assigned) ?_ (.returned ?_ .nil)))))))
  · simp [act,bins,cmd,objs,cls,live,hbin]
  · simp [act,referenced,bins,cmd,objs,bound,hint,href]
  · simp [act,located,referenced,bins,cmd,objs,bound,hint,hplace]
  · simp [act,scanned,located,referenced,bins,cmd,objs,bound,hint,hscan]
  · simp [act,shaped,scanned,located,referenced,bins,cmd,objs,bound,hint,hshape]
  · simp [act,framed,shaped,scanned,located,referenced,bins,cmd,objs,bound,hint,hframes]
  · simp [act,assigned,framed,shaped,scanned,located,referenced,bins,cmd,objs,bound,hint,hassign]
  · simp [act,assigned,framed,shaped,scanned,located,referenced,bins,cmd,objs,bound,hint,hnext]
    rfl

/-- Recover the same values in the sequential stages. Only the two
earlier equations used to rebuild the bin are needed. -/
theorem Layout.round {x us b k l d} (layout : Layout c x us b k l)
    (drop : c.comdat x us = some d) (classify : c.classify x us d = some k) :
    Stage.slots c ⟨x,us,b,l⟩ c.first = some layout.slots ∧
    Stage.frames c ⟨x,us,b,l⟩ c.first = some layout.frames ∧
    Stage.addresses c ⟨x,us,b,l⟩ c.first = some layout.addresses := by
  simp [Stage.slots,Stage.bin,Stage.placed,Stage.shape,Stage.frames,Stage.addresses,
    drop,classify,layout.hbin,layout.href,layout.hplace,layout.hscan,layout.hshape,
    layout.hframes,layout.hassign]

/-- Assignment succeeds and requests no retry. Hence the first round
is terminal independently of the fallback in Stage.last. -/
theorem Layout.last {x us b k l d} (layout : Layout c x us b k l)
    (drop : c.comdat x us = some d) (classify : c.classify x us d = some k) :
    Stage.last c ⟨x,us,b,l⟩ = c.first := by
  refine last_eq ⟨.first,?_⟩
  intro a assigned
  rw [Option.some.inj (assigned.symm.trans (layout.round drop classify).2.2)]
  exact layout.hnext

#print axioms Layout.does
#print axioms Layout.round
#print axioms Layout.last
end LinkReference.Equivalence.DriverProductionObserve
