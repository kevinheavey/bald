import DriverTypedHeader

/-! Replay the static finish projection with a single borrowed page call.
The callback is partial outside the observed arguments. Its return
includes the mutated vector, in the header consumer's representation. -/
namespace DriverHeaderTransport
open DriverTypedHeader DriverHeaderJoin

variable {A S I G M : Type}

noncomputable def borrow (before : List G) (arch : A) (call : Option (Nat × List G))
    (items : List (Value A S I G M)) (page : Nat) (single : Bool) (target : Value A S I G M) :
    Option (Nat × List (Value A S I G M)) := by
  classical
  exact if items = before.map .segment ∧ page = 4096 ∧ single = false ∧ target = .arch arch
    then call.map fun (n,gs) => (n,gs.map .segment)
    else none

def Joined (p : Source S I G M) (arch : A) (call : Option (Nat × List G))
    (x : Fields A S I G M) : Prop :=
  run moves records (inputs (prepare p) (.arch arch) (some 0))
    (borrow p.segments arch call) = some (encode x)

theorem joined_iff (p : Source S I G M) (arch : A) {call : Option (Nat × List G)}
    {last : List G} (pages : call = some (4096,last)) (x : Fields A S I G M) :
    Joined p arch call x ↔ x = result p arch (some 0) last := by
  apply projected
  simp [borrow,pages]

/-- The returned vector can be read back from the consumer even if it
differs from the original only by order or by one segment's alignment. -/
theorem segments (p : Source S I G M) (arch : A) {call : Option (Nat × List G)}
    {last : List G} (pages : call = some (4096,last)) {x : Fields A S I G M}
    (h : Joined p arch call x) : x.segments = last :=
  congrArg Fields.segments ((joined_iff p arch pages x).mp h)

#print axioms joined_iff
#print axioms segments
end DriverHeaderTransport
