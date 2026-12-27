import Std

/-! Projected by verification/driver_pc_retention.py. The arguments at the
prepare cut are emit_relocs, dynamic and EH presence at the marking guards,
script presence and lld. The identified section and its index must correspond.
The fed thunk stands for the selected bit of fed_sections, with missing bits
false. None marks paths not taken in this projection. -/
namespace DriverPcRetention.Mir

def plan (emitRelocs : Bool) : Option (List Bool) := do
  guard (!(emitRelocs))
  pure []

def named (emitRelocs hasDynamic hasEh : Bool) : Option (List Bool) := do
  let marks ← plan emitRelocs
  guard (!(hasDynamic))
  guard (!(hasEh))
  pure marks

def enters (orderedSizes : List Nat) : Bool :=
  !(orderedSizes.all (fun n => n != 0))

def kept (hasScript keepInputs : Bool) (name : List Nat) (fed : Unit → Bool) : Option Bool := do
  guard (!hasScript)
  guard (!(keepInputs))
  pure ((name == [46, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121] ||
    name == [46, 102, 105, 110, 105, 95, 97, 114, 114, 97, 121] ||
    name == [46, 112, 114, 101, 105, 110, 105, 116, 95, 97, 114, 114, 97, 121] ||
    name == [46, 99, 116, 111, 114, 115] ||
    name == [46, 100, 116, 111, 114, 115] ||
    name == [46, 106, 99, 114] ||
    name == [46, 105, 110, 105, 116] ||
    name == [46, 102, 105, 110, 105] ||
    name == [46, 101, 104, 95, 102, 114, 97, 109, 101]) && fed ())

def callback (hasScript keepInputs : Bool) (marks : List Bool) (index : Nat)
    (name : List Nat) (fed : Unit → Bool) : Option Bool :=
  if (marks[index]?).getD false then some true
  else kept hasScript keepInputs name fed

def caller (emitRelocs hasDynamic hasEh hasScript lld : Bool)
    (index : Nat) (name : List Nat) (fed : Unit → Bool) : Option Bool := do
  let marks ← named emitRelocs hasDynamic hasEh
  callback hasScript lld marks index name fed

end DriverPcRetention.Mir
