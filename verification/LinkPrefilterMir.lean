-- Filtering and movement contract checked against Aeneas.
namespace LinkPrefilter.Mir

structure Pin where
  address : Nat
  room : Nat
  shared : Bool

def publish (pin alias : Option Pin) (goes afresh : Bool) (placed : Nat) :
    Nat × Option (Nat × Nat) :=
  let retired := (pin.filter (fun _ => goes)).map fun p =>
    (p.address, if p.shared then 0 else p.room)
  let kept := (pin.orElse fun _ => alias).filter fun _ => !goes && !afresh
  ((kept.map Pin.address).getD placed, retired)

def record (name : Nat) (entry : Nat × Option (Nat × Nat)) : List Nat :=
  if entry.2.isSome && true then [name] else []

def named (empty hit placed : Bool) : Bool :=
  if empty then true else if hit then true else placed

def keep (own : Bool) (members : List Bool) : Bool :=
  if members.isEmpty then own
  else members.foldl (fun seen b => seen || b) false

def pending (moved movable : List Nat) :=
  moved.filter fun n => !movable.contains n

def request (moved movable : List Nat) : Option (List Nat) :=
  let names := pending moved movable
  if names.isEmpty then none else some names

end LinkPrefilter.Mir
