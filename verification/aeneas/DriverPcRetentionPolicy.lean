import DriverPcRetentionFlags
import DriverPcRetentionMir
import DriverPcRetentionFed

/-! The scriptless GNU cut of SectionOptions and DynShape. A live dynamic
section or unwind table must designate an actual host with its ELF type
or name. This is a handoff invariant on the incoming shape, before the
retention decision. Neither a named bitmap nor a kept result is supplied. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence DriverPositiveExample DriverRouteEvidence.Witness
namespace DriverPcRetention
open DriverPcHosts DriverPcWritable LoadStage

/-- Indices from dyn_info.layout.dynamic_sec and eh_sec at the marking
tests, related to the ordinary host vector with no synthetic additions. -/
structure Shape (xs : Slice Step.Section) (dynamic frame : Option LoadBody.Id) : Prop where
  dynamicHost : ∀ id, dynamic = some id →
    ∃ s, xs.val[LoadBody.number id]? = some s ∧ s.sh_type = 6#u32
  frameHost : ∀ id, frame = some id →
    ∃ s, xs.val[LoadBody.number id]? = some s ∧ OutputNames.bytes s.name = LinkReserved.ascii ".eh_frame"

theorem plain (xs : Slice Step.Section) : Shape xs none none :=
  ⟨(fun _ e => nomatch e),(fun _ e => nomatch e)⟩

theorem absent {out rows dynamic frame} (run : Run PC.program out rows)
    (shape : Shape (vector out) dynamic frame) : dynamic = none ∧ frame = none := by
  constructor
  · cases e : dynamic with
    | none => rfl
    | some i =>
      obtain ⟨s,h,k⟩ := shape.dynamicHost i e
      rcases (members run s).mp (List.mem_of_getElem? h) with rfl|rfl|rfl <;>
        exact absurd k (by decide)
  · cases e : frame with
    | none => rfl
    | some i =>
      obtain ⟨s,h,k⟩ := shape.frameHost i e
      rcases (members run s).mp (List.mem_of_getElem? h) with rfl|rfl|rfl <;>
        exact absurd k (by decide +kernel)

/-- Both changes of the named bitmap after planning are skipped. -/
theorem unnamed {out rows dynamic frame} (run : Run PC.program out rows)
    (shape : Shape (vector out) dynamic frame) :
    Mir.plan j1.finish.emitRelocs = some [] ∧
    Mir.named j1.finish.emitRelocs dynamic.isSome frame.isSome = some [] := by
  obtain ⟨rfl,rfl⟩ := absent run shape
  rw [flags.1]
  exact ⟨rfl,rfl⟩

/-- The lazy feed query selects the first bitmap at the queried ID.
The GNU .bss path works for every such thunk, even one returning true. -/
abbrev Feed := LoadBody.Id → Unit → Bool

/-- Preserve the failure boundary of the projection. An unsupported
branch or absent output cannot supply a successful retention result. -/
def evaluate (ys : Slice Step.Section) (f : Nat → List Nat → (Unit → Bool) → Option Bool)
    (feed : Feed) (id : LoadBody.Id) : Result Bool :=
  match ys.val[LoadBody.number id]? with
  | none => fail .panic
  | some s =>
    match f (LoadBody.number id) (OutputNames.bytes s.name) (feed id) with
    | none => fail .panic
    | some b => ok b

def closure (ys : Slice Step.Section) (f : Nat → List Nat → (Unit → Bool) → Option Bool) :
    core.ops.function.Fn Feed LoadBody.Id Bool where
  FnMutInst := { FnOnceInst := ⟨evaluate ys f⟩
                 call_mut := fun feed id => do let b ← evaluate ys f feed id; ok (b,feed) }
  call := evaluate ys f

noncomputable def caller (dynamic frame : Option LoadBody.Id) :=
  Mir.caller j1.finish.emitRelocs dynamic.isSome frame.isSome
    PC.program.options.script.isSome PC.program.options.lazy

theorem decision {out rows dynamic frame} (run : Run PC.program out rows)
    (shape : Shape (vector out) dynamic frame) (i : Nat) (feed : Unit → Bool) :
    Mir.kept PC.program.options.script.isSome PC.program.options.lazy
      (LinkReserved.ascii ".bss") feed = some false ∧
    caller dynamic frame i (LinkReserved.ascii ".bss") feed = some false := by
  obtain ⟨rfl,rfl⟩ := absent run shape
  unfold caller
  rw [flags.1,flags.2.2.1,flags.2.2.2.1]
  exact ⟨rfl,rfl⟩

theorem call {ys : Slice Step.Section} {id : LoadBody.Id} {s : Step.Section}
    (here : ys.val[LoadBody.number id]? = some s)
    (title : OutputNames.bytes s.name = LinkReserved.ascii ".bss")
    (f : Nat → List Nat → (Unit → Bool) → Option Bool) (feed : Feed) {b : Bool}
    (test : f (LoadBody.number id) (LinkReserved.ascii ".bss") (feed id) = some b) :
    (closure ys f).call feed id = ok b := by
  change evaluate ys f feed id = _
  simp only [evaluate,here,title,test]

/-- Absent IDs (including a missing third host) fail the lookup.
This case cannot serve as an empty host with a negative keep decision. -/
theorem missing {ys : Slice Step.Section} {id : LoadBody.Id}
    (noneAt : ys.val[LoadBody.number id]? = none) (dynamic frame) (feed : Feed) :
    (closure ys (caller dynamic frame)).call feed id = fail .panic := by
  change evaluate ys _ _ _ = _
  simp only [evaluate,noneAt]

#print axioms missing
#print axioms plain
#print axioms absent
#print axioms unnamed
#print axioms decision
#print axioms call
end DriverPcRetention
