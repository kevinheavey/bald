import LinkObjects
import LinkPlanIndex

/-! Recover unlabeled addresses from already placed callers. These are
placement candidates only. The validator still checks the entire image. -/
namespace LinkObjects.Hints
open LinkPlan LinkResolve LinkLayout Relr.Elf Relr.Mapping

abbrev Addresses := List (Nat × Nat)

/-- Read the relocated value at its virtual address. Undo the place,
addend and target-symbol offset modulo 2^64. SIZE fields supply no
address. The absolute byte and halfword encodings alone cannot
distinguish a negative operand from an unsigned one. -/
def recover (b : ByteArray) (ps : List Segment) (a : Site) (base symbol : Nat) : Option Nat := do
  if a.kind.isSize || a.kind.form.mixed || a.kind == .literal then return ← none
  let pos := base + a.offset
  let w := a.kind.form.width
  let off ← mapRange ps b.size pos w
  let field : Field := ⟨a.kind,off,pos,0,a.addend⟩
  let value := a.kind.form.extend (number b off w) + field.base
  return ((value - a.addend - symbol) % modulus).toNat

def followFrom (resolve : Resolve) (addr : Nat → Option Nat) (b : ByteArray) (ps : List Segment)
    (a : Site) : Option (Nat × Nat) := do
  let k ← a.key
  let d ← resolve k
  if (addr d.sectionId).isSome then return ← none
  let base ← addr a.owner
  let value ← recover b ps a base d.value
  return (d.sectionId,value)

def follow (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses) :=
  followFrom (lookup j.source.input) (fun k => known.lookup k) b ps

def inferred (j : Job) (b : ByteArray) (ps : List Segment) (known : Addresses) :=
  ((sites j.source (oracle j.source.input)).filterMap (follow j b ps known)).eraseDups

def propagate (j : Job) (b : ByteArray) (ps : List Segment) : Nat → Addresses → Addresses
  | 0, known => known
  | n+1, known =>
    let extra := inferred j b ps known
    if extra.isEmpty then known else propagate j b ps n (extra ++ known)

/-! Stripped images may expose just one more caller per round. Share the
live sites and symbol resolution across rounds and index each set of
known addresses once. Keep the first entry even for conflicting hints.
The independent image checks still decide whether the placement works. -/
def addresses (xs : Addresses) : Std.HashMap Nat Nat :=
  xs.foldr (fun x t => t.insert x.1 x.2) {}

theorem addresses_lookup (xs : Addresses) :
    (fun k => (addresses xs)[k]?) = (fun k => xs.lookup k) := by
  funext k
  induction xs with
  | nil => simp [addresses]
  | cons x xs ih =>
    rcases x with ⟨id,addr⟩
    simp only [addresses,List.foldr_cons,Std.HashMap.getElem?_insert,List.lookup_cons] at *
    by_cases h : k = id
    · simp [h]
    · simp [beq_eq_false_iff_ne.mpr h,Ne.symm h,ih]

def rounds (next : Addresses → Addresses) : Nat → Addresses → Addresses
  | 0, xs => xs
  | n+1, xs =>
    let extra := next xs
    if extra.isEmpty then xs else rounds next n (extra ++ xs)

private def indexed (j : Job) (b : ByteArray) (ps : List Segment) :=
  let live := sites j.source (oracleTable j.source.input).find
  let r := (winners j.source.input).find
  rounds fun xs =>
    let t := addresses xs
    (live.filterMap (followFrom r (fun k => t[k]?) b ps)).eraseDups

@[csimp] theorem propagate_indexed : propagate = indexed := by
  funext j b ps n xs
  simp only [indexed,addresses_lookup,oracleTable,winners]
  change propagate j b ps n xs = rounds (inferred j b ps) n xs
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp only [propagate,rounds,ih]

end LinkObjects.Hints
