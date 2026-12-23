import LinkReferenceDynamicChainProofs

/-! Changes to data may leave the caller, the selected function and
even the low eight bits of the return value unchanged. Require a
nonempty data observation and retain the complete chain of events. -/
namespace LinkHistoryDynamic.Read
open LinkReference.Dynamic LinkReference.Dynamic.Compare
open Chain (Cpu Event)

variable {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} [Chain.Program src files] [Chain.Program dst others]
  {g : Loaded src files} {left : Loaded src files} {right : Loaded dst others}
  {es : List Event} {n : Nat} {e : Event}

/-- The events leading to a read can include transfers into other DSOs.
At *each* step the loader history of every object is arbitrary. -/
inductive Reaches (g : Loaded src files) (e : Event) : Cpu g → Prop where
  | now {c xs t} (atStep : ∀ h, Chain.step (Chain.live g h) c = .ok (.more xs t))
      (observed : e ∈ xs) : Reaches g e c
  | later {c xs t} (atStep : ∀ h, Chain.step (Chain.live g h) c = .ok (.more xs t))
      (tail : Reaches g e t) : Reaches g e c

def Seen (g : Loaded src files) (e : Event) :=
  ∃ c, (∀ h, Chain.start g (Chain.live g h) = .ok c) ∧ Reaches g e c

theorem seen (run : Chain.Exits g es n) (mem : e ∈ es) : Seen g e := by
  obtain ⟨c,start,steps⟩ := run
  refine ⟨c,start,?_⟩
  clear start
  induction steps with
  | halt => contradiction
  | next step _ ih =>
    rcases List.mem_append.mp mem with here | later
    · exact .now step here
    · exact .later step (ih later)

def isRead : Event → Bool
  | .load .. => true
  | _ => false

/-- Two programs that ran the same way, and loaded data on the way. -/
structure Observation (left : Loaded src files) (right : Loaded dst others) (status fuel : Nat)
    extends Chain.Twin left right status fuel where
  read : trace.any isRead

def check {status fuel : Nat} (t : Chain.Twin left right status fuel) : Except String (Observation left right status fuel) :=
  if read : t.trace.any isRead then return ⟨t,read⟩ else throw "expected an executed scalar read"

variable {fuel : Nat}

/-- Each call, load and store of the common trace happens in both programs, whatever functions either has bound at any step. -/
theorem each (t : Chain.Twin left right n fuel) (mem : e ∈ t.trace) : Seen left e ∧ Seen right e :=
  ⟨seen t.exits.2.1 mem,seen t.exits.2.2 mem⟩

theorem Observation.exits (h : Observation left right n fuel) :
    (∃ ref provider off width value, Event.load ref provider off width value ∈ h.trace) ∧
    h.trace.any Event.called ∧ Chain.Exits left h.trace n ∧ Chain.Exits right h.trace n := by
  refine ⟨?_,h.toTwin.exits⟩
  obtain ⟨event,mem,read⟩ := List.any_eq_true.mp h.read
  cases event with
  | load => exact ⟨_,_,_,_,_,mem⟩
  | _ => contradiction

theorem Observation.each (h : Observation left right n fuel) (mem : e ∈ h.trace) :
    Seen left e ∧ Seen right e := Read.each h.toTwin mem

end LinkHistoryDynamic.Read
