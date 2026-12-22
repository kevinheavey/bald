import LinkReferenceDynamicExceptionAbi

/-! GNU and LLVM exception action records using two one-byte signed LEBs.
A cleanup has filter zero. Distinct call sites may enter the same
chain at different indices, including through a shared cleanup. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf

structure Actions where
  count : Nat
  types : Nat
  negative : Bool
  deriving DecidableEq

def filterAt (b : ByteArray) (start i : Nat) := bytes b (start+2*i)
def linkAt (b : ByteArray) (start i : Nat) := bytes b (start+2*i+1)

/-- A negative SLEB points back from the second byte to the first
byte of an earlier pair. In particular -1 would be a self-loop. -/
def backward (i link : Nat) :=
  64 ≤ link ∧ link < 127 ∧ link%2 = 1 ∧ 127 ≤ 2*i+link

instance (i link) : Decidable (backward i link) := by
  unfold backward
  infer_instance

def Actions.filterOK (a : Actions) (v : Nat) :=
  v ≤ a.types ∨ (a.negative = true ∧ v = 127)

instance (a v) : Decidable (Actions.filterOK a v) := by
  unfold Actions.filterOK
  infer_instance

def Actions.Valid (a : Actions) (rust : Bool) (b : ByteArray) (start last : Nat) (roots : List Nat) :=
  (0 < a.types ∨ a.negative = true) ∧ a.types < 64 ∧ start+2*a.count+4*a.types ≤ last ∧
    last ≤ start+2*a.count+4*a.types+3 ∧
    (∀ r ∈ roots, r%2 = 1 ∧ r < 2*a.count) ∧
    (∀ i ∈ List.range a.count, a.filterOK (filterAt b start i) ∧
      (linkAt b start i = 0 ∨ backward i (linkAt b start i))) ∧
    (∀ k ∈ List.range' 1 a.types, ∃ i ∈ List.range a.count, filterAt b start i = k) ∧
    number b (start+2*a.count) (last-start-2*a.count) = 0 ∧
    (a.negative = true → rust = true ∧ last < b.size ∧ bytes b last = 0) ∧
    (rust = true → a.types ≤ 1)

instance (a rust b start last roots) : Decidable (Actions.Valid a rust b start last roots) := by
  unfold Actions.Valid
  infer_instance

/-- The type array and its alignment padding contain zeros before
relocation. The last nonzero action byte, or the last referenced
cleanup pair, delimits the action records. Include dormant actions
duplicated by GCC when it partitions a function into hot and cold code. -/
def actions (b : ByteArray) (start last : Nat) (roots : List Nat) (rust := false) :
    ResultOf Actions := do
  need (start < last && last ≤ b.size) "invalid action extent"
  need (roots.all (· < last-start)) "out-of-range call-site action"
  let mut count := (roots.foldl max 0 + 1)/2
  let mut types := 0
  let mut negative := false
  for i in [:(last-start)/2] do
    let k := filterAt b start i
    if k != 0 || linkAt b start i != 0 then
      count := max count (i+1)
      if rust && k == 127 then negative := true
      else types := max types k
  let a := Actions.mk count types negative
  need (decide (a.Valid rust b start last roots))
    (if rust then "invalid Rust action table" else "invalid C++ action table")
  return a

/-- A zero indirection is a catch-all. It must end each chain that
contains it, irrespective of the order chosen for the type indices. -/
def Actions.terminal (a : Actions) (b : ByteArray) (start k : Nat) :=
  (List.range a.count).all fun i => filterAt b start i != k || linkAt b start i == 0

end LinkReference.Dynamic.Exceptions
