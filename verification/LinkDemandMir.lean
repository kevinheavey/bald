-- Normal x86-64 SIZE guards in patch and apply. A missing lookup,
-- including an ambiguous name, cannot certify an unchanged size.
namespace LinkDemand.Mir

def eligible (binding visibility sectionId : Nat) :=
  sectionId != 0 && (binding != 0 || visibility != 0)

-- For each exact name, the first hit fills a vacant entry. A second
-- hit changes it to an occupied but ambiguous entry permanently.
def insert (seen : Option (Option Nat)) (size : Nat) : Option (Option Nat) :=
  some (if seen.isSome then none else some size)

def previous (hits : List Nat) := (hits.foldl insert none).join

def resized (previous : Option Nat) (size : Nat) : Bool :=
  match previous with
  | none => true
  | some old => decide (old ≠ size)

def pending {α : Type} (key size : α → Nat) (previous : Nat → Option Nat)
    (rows : List α) (seen : List Nat) :=
  ((rows.filter fun r => !seen.contains (key r)).filter fun r =>
    resized (previous (key r)) (size r)).map key

def sizeByte : Nat := 103

def readFlag (b : Nat) := b != 0

def writeFlag (flag : Bool) : Nat := if flag then 1 else 0

def mark (seen x86 : Bool) (kind : Nat) : Bool :=
  seen || (x86 && (kind == 32 || kind == 33))

def table (x86 previous : Bool) (kinds : List Nat) :=
  previous || kinds.foldl (fun seen k => mark seen x86 k) false

def firstSize (flag x86 : Bool) (kind : Nat) : Bool :=
  !flag && x86 && (kind == 32 || kind == 33)

end LinkDemand.Mir
