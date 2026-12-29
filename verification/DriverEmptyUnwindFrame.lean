/-! The returning path of bald-layout-unwind::attach_eh_frame with no
recount. DriverEmptyUnwindCheck compares these blocks to rustc MIR.
The outer Option is coverage. In particular bb12 is outside this path. -/
namespace LinkReference.Equivalence.DriverEmptyUnwind

inductive Op where
  | settle | header | clear | size | emptyHeader | pair | ret

def code (last : Nat) : Nat → Option (Op × Nat × Nat)
  | 0 => some (.settle,1,0)
  | 1 => some (.header,8,2)
  | 8 => some (.clear,9,0)
  | 9 => some (.size,12,10)
  | 10 => some (.emptyHeader,11,12)
  | 11 => some (.pair,last,0)
  | i => if i = last then some (.ret,0,0) else none

abbrev Ids (S : Type) := Option S × Option S

variable {S : Type}

private def walk (last : Nat) (count : Option Nat) (hdr : Bool) (size : UInt64) :
    Nat → Nat → Option Bool → Option (Ids S) → Option (Ids S)
  | 0, _, _, _ => none
  | fuel+1, pc, flag, result => do
    let (op,z,o) ← code last pc
    let next := walk last count hdr size fuel
    match op with
    | .settle =>
      guard count.isNone
      next z flag result
    | .header => next (if hdr then o else z) flag result
    | .clear => next z (some false) result
    | .size => next (if size == 0 then o else z) flag result
    | .emptyHeader => next (if ← flag then o else z) flag result
    | .pair => next z flag (some (none,none))
    | .ret => result

def attach (checked : Bool) (count : Option Nat) (hdr : Bool) (size : UInt64) : Option (Ids S) :=
  walk (if checked then 37 else 36) count hdr size 7 0 none none

/-- prepare_tail can still allocate a section for a referenced label.
A failed reference scan cannot stand for a negative answer. -/
def deliver (ids : Ids S) (referenced : Option Bool) (allocate : Unit → S) : Option (Ids S) := do
  if ids.1.isNone then
    if ← referenced then return (some (allocate ()),ids.2)
  return ids

theorem attached (checked : Bool) :
    attach (S := S) checked none false 0 = some (none,none) := by cases checked <;> rfl

#print axioms attached
end LinkReference.Equivalence.DriverEmptyUnwind
