import LinkRoutesMir

/-! The serial writer after the final layout round. The state supplies
the shape and addresses. The contents job writes notes immediately after
inputs, before the dynamic, unwind, table and header jobs. -/
namespace LinkReference.Equivalence.DriverProductionObserve
open LinkRoutes LinkSchedule

variable {T : Types} {c : Calls T} {mix : Nat → List Stores → ByteArray}
  {fs : T.Files} {args : T.Args} {s : State T}
  {x : T.Settings} {xs : T.Inputs} {us : List T.Object} {b : T.Binding}
  {f : T.Shape} {a : T.Addresses} {out : ByteArray}

def writeTrace (ok : Bool) : List (Atom Call) :=
  [.call .extent true,.call .contents true,.call .dynamic true,.call .unwind true,
    .call .tables true,.call .headers true,.call .identify ok]

/-- The six local computations on the same assigned layout. Identification
gets the serial image only after the last worker has returned. -/
structure Writers (c : Calls T) (x : T.Settings) (us : List T.Object) (b : T.Binding)
    (f : T.Shape) (a : T.Addresses) where
  size : Nat
  one : Content
  two : Stores
  three : Stores
  four : Stores
  five : Stores
  extent : c.extent x us b (c.sections f) a = some size
  contents : c.contents x us b (c.sections f) a = some one
  dynamic : c.dynamic x us b (c.sections f) a = some two
  unwind : c.unwind x us b (c.sections f) a = some three
  tables : c.tables x us b (c.sections f) a = some four
  headers : c.headers x us b (c.sections f) a = some five

namespace Writers
variable (w : Writers c x us b f a)

def image : ByteArray :=
  let first := write (zeros w.size) (w.one.inputs ++ w.one.notes)
  write (write (write (write first w.two) w.three) w.four) w.five

theorem serial :
    write (zeros w.size) [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five].flatten =
      w.image := by
  simp only [image,List.flatten_cons,List.flatten_nil,List.append_nil,write_append]

def buffered (s : State T) : State T :=
  {s with
    size := some w.size, contents := some w.one, dynamic := some w.two,
    unwind := some w.three, tables := some w.four, headers := some w.five}

variable (cmd : s.command = some (x,xs)) (objs : s.objects = some us)
  (bound : s.binding = some b) (frames : s.frames = some f)
  (addr : s.addresses = some a) (settled : s.settled = some ())
include cmd objs bound frames addr settled

private theorem withBuffers {ok : Bool} {t : State T}
    (last : Does c mix fs args (w.buffered s) [.call .identify ok] t) :
    Does c mix fs args s (writeTrace ok) t := by
  let u := {s with size := some w.size}
  let v := {u with contents := some w.one}
  let r := {v with dynamic := some w.two}
  let y := {r with unwind := some w.three}
  let z := {y with tables := some w.four}
  refine .returned (t := u) ?_ (.returned (t := v) ?_ (.returned (t := r) ?_
    (.returned (t := y) ?_ (.returned (t := z) ?_ (.returned ?_ last)))))
  · simp [act,u,cmd,objs,bound,frames,addr,settled,w.extent]
  · simp [act,v,u,cmd,objs,bound,frames,addr,w.contents]
  · simp [act,r,v,u,cmd,objs,bound,frames,addr,w.dynamic]
  · simp [act,y,r,v,u,cmd,objs,bound,frames,addr,w.unwind]
  · simp [act,z,y,r,v,u,cmd,objs,bound,frames,addr,w.tables]
  · simp [act,buffered,z,y,r,v,u,cmd,objs,bound,frames,addr,w.headers]

theorem does
    (identify : c.identify x (mix w.size [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five]) =
      some out) :
    ∃ t, Does c mix fs args s (writeTrace true) t ∧ t.out = some out := by
  refine ⟨{w.buffered s with out := some out},
    w.withBuffers cmd objs bound frames addr settled (.returned ?_ .nil),rfl⟩
  simp [act,buffered,cmd,identify]

/-- A failed identify leaves all buffers in place. This proves only Does.
The MIR writeFile path uses will for identify and requires success. -/
theorem identifyFailed
    (identify : c.identify x (mix w.size [w.one.inputs ++ w.one.notes,w.two,w.three,w.four,w.five]) =
      none) :
    Does c mix fs args s (writeTrace false) (w.buffered s) := by
  refine w.withBuffers cmd objs bound frames addr settled (.failed ?_ .nil)
  simp [act,buffered,cmd,identify]

#print axioms serial
#print axioms does
#print axioms identifyFailed
end Writers
end LinkReference.Equivalence.DriverProductionObserve
