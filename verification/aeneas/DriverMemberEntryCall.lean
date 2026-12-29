import DriverMemberEntryGroups

/-! Factor DriverDriveMember.Mir.execute at its four existing operations
so the group proof can use the emitted path without depending on a
particular output-apply extraction. For Mir.append use borrow, first
callback, branch and finish respectively. Their equations are beginAt,
head, x86 and returned. The unsupported continuation is unrestricted. -/
namespace LinkReference.Equivalence.DriverMemberEntry

abbrev Fields := Nat × Bool

structure Ops (ε A : Type) where
  borrow : Option Nat
  first : List A → Option (Option Fields)
  branch : Nat → Option Fields → Option Nat
  finish : Nat → Option (Except ε Unit)

variable {ε A G : Type} (ops : Ops ε A) (raw : G → List A) (fallback : G → Except ε G)

def execute (g : G) : Option (Except ε Unit × G) := do
  let pc ← ops.borrow
  let found ← ops.first (raw g)
  let dst ← ops.branch pc found
  let result ← ops.finish dst
  return (result,g)

def member (g : G) : Except ε G :=
  match execute ops raw g with
  | some (.ok (),g') => .ok g'
  | some (.error e,_) => .error e
  | none => fallback g

structure Path (fields : A → Fields) : Prop where
  start : ops.borrow = some 3
  head : ∀ a rest, ops.first (a::rest) = some (some (fields a))
  x86 : ∀ big, ops.branch 3 (some (62,big)) = some 32
  unit : ops.finish 32 = some (.ok ())

theorem returned {fields : A → Fields} (path : Path ops fields)
    {g : G} {a b : A} (rows : raw g = [a,b]) (machine : (fields a).1 = 62) :
    execute ops raw g = some (.ok (),g) ∧ member ops raw fallback g = .ok g := by
  have h : fields a = (62,(fields a).2) := by rw [← machine]
  have call : execute ops raw g = some (.ok (),g) := by
    unfold execute
    rw [rows,path.start,path.head,h]
    simp only [Option.bind_eq_bind,Option.bind_some,
      path.x86,path.unit,Option.pure_def]
  exact ⟨call,by rw [member,call]⟩

#print axioms returned
end LinkReference.Equivalence.DriverMemberEntry
