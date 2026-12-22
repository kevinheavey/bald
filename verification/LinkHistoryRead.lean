import LinkReferenceDynamicChainProofs
import LinkReferenceDynamicDataProofs

/-! Changes to data may leave the caller, the selected function and
even the low eight bits of the return value unchanged. Require a
nonempty data observation and retain the complete chain of events. -/
namespace LinkHistoryDynamic.Read
open LinkReference.Dynamic LinkReference.Dynamic.Compare
open Chain (Cpu Event)

variable {j : Job} {b : ByteArray} {libs : List InputFile}
  {g : Group j b} {es : List Event} {n : Nat} {e : Event}

/-- The events leading to a read can include transfers into other DSOs.
At *each* step the loader history of every object is arbitrary. -/
inductive Reaches (g : Group j b) (e : Event) : Cpu g → Prop where
  | now {c xs t} (atStep : ∀ h, Chain.step (Chain.live g h) c = .ok (.more xs t))
      (observed : e ∈ xs) : Reaches g e c
  | later {c xs t} (atStep : ∀ h, Chain.step (Chain.live g h) c = .ok (.more xs t))
      (tail : Reaches g e t) : Reaches g e c

def Seen (g : Group j b) (e : Event) :=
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

structure Observation (a : Scope.Agreement j b libs) (status : Nat) where
  trace : List Event
  called : trace.any Event.called
  read : trace.any isRead
  first : Chain.observe a.left = .ok (trace,status)
  second : Chain.observe a.right = .ok (trace,status)

def check (a : Scope.Agreement j b libs) (status : Nat) :
    Except String (Observation a status) := do
  match l : Chain.observe a.left, r : Chain.observe a.right with
  | .error e,_ | _,.error e => throw e
  | .ok (xs,m),.ok (ys,k) =>
    if call : xs.any Event.called then
      if read : xs.any isRead then
        if eq : xs = ys ∧ m = status ∧ k = status then
          return ⟨xs,call,read,eq.2.1 ▸ l,by rw [r,eq.1,eq.2.2]⟩
        throw "different scalar read, store, call, return or status"
      throw "expected an executed scalar read"
    throw "expected an executed imported call"

theorem Observation.exits {a : Scope.Agreement j b libs} (h : Observation a n) :
    (∃ ref provider off width value, Event.load ref provider off width value ∈ h.trace) ∧
    h.trace.any Event.called ∧ Chain.Exits a.left h.trace n ∧ Chain.Exits a.right h.trace n := by
  refine ⟨?_,Chain.sameExit ⟨a,h.trace,h.called,h.first,h.second⟩⟩
  obtain ⟨event,mem,read⟩ := List.any_eq_true.mp h.read
  cases event with
  | load => exact ⟨_,_,_,_,_,mem⟩
  | _ => contradiction

theorem Observation.each {a : Scope.Agreement j b libs} (h : Observation a n) (mem : e ∈ h.trace) :
    Seen a.left e ∧ Seen a.right e := by
  obtain ⟨_,_,l,r⟩ := h.exits
  exact ⟨seen l mem,seen r mem⟩

structure Scalars (a : Scope.Agreement j b libs) where
  data : List Nat
  used : data ≠ []
  first : observeData a.left = .ok data
  second : observeData a.right = .ok data

def scalars (a : Scope.Agreement j b libs) : Except String (Scalars a) := do
  match l : observeData a.left, r : observeData a.right with
  | .error e,_ | _,.error e => throw e
  | .ok xs,.ok ys =>
    if used : xs ≠ [] then
      if eq : xs = ys then return ⟨xs,used,l,eq.symm ▸ r⟩
      throw "different data payload"
    throw "empty data payload"

theorem Scalars.loaded {a : Scope.Agreement j b libs} (h : Scalars a) :
    Payload a.left h.data ∧ Payload a.right h.data :=
  ⟨payload h.first,payload h.second⟩

end LinkHistoryDynamic.Read
