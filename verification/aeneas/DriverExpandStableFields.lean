import DriverMemberEntry

/-! Projection of bald_input::expand_inputs_mode for eager One(Object)
groups. This is the after=None, GNU, ungrouped File arm. Registry::new
has neither literal argv nor script plans. There are no format events,
deferred scripts or DSO indices. Debug completion must preserve the
observed objects. Leave shifted ranks and large dedup passes outside
this partial evaluator. -/
namespace LinkReference.Equivalence.DriverExpandStable
open DriverProductionRoot (Raw Inputs)
open DriverUnifiedScope (InputKind)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Cursor where
  previous : Option Nat := none
  shift : Nat := 0
  next : Nat := 0
  positions : List UInt32 := []
  deriving DecidableEq

/-- Renumber::place with last_rank() = 0 and zero bias. RawGroup::place
writes the output length before pushing exactly one unit. -/
def place (c : Cursor) (rank : Nat) : Option Cursor := do
  let shift := if c.previous = some rank then c.shift else max c.shift (c.next - rank)
  guard (rank + shift + 2 < 2^32 ∧ c.positions.length < 2^32 ∧ shift = 0)
  return ⟨some rank,shift,rank + shift + 2,c.positions ++ [c.positions.length.toUInt32]⟩

variable {A : Type}

def total (rows : Inputs A) :=
  rows.foldl (fun n row => min (2^64 - 1) (n + row.bytes.size)) 0

structure Fields (A Script : Type) where
  units : Inputs A
  positions : List UInt32
  objectBytes : UInt64
  scripts : List Script

variable {Script : Type}

/-- The rank scan starts at zero and advances by RANK_STEP on each
ungrouped operand. repeated_members_positioned returns zero below 256 MiB,
even if two payloads are equal. -/
def finish (rows : Inputs A) : Option (Fields A Script) := do
  let bytes := total rows
  let ranks := (List.range rows.length).map fun i => (i+1)*1024
  let c ← ranks.foldlM place {}
  guard (bytes < 256 * 2^20)
  return ⟨rows,c.positions,bytes.toUInt64,[]⟩

theorem two (a b : Raw A) (small : a.bytes.size + b.bytes.size < 256 * 2^20) :
    finish [a,b] = some (⟨[a,b],[0,1],(a.bytes.size + b.bytes.size).toUInt64,[]⟩ :
      Fields A Script) := by
  have sum : total [a,b] = a.bytes.size + b.bytes.size := by
    simp only [total,List.foldl_cons,List.foldl_nil,Nat.zero_add]
    omega
  unfold finish
  rw [sum]
  have ranks : ((List.range [a,b].length).map fun i => (i+1)*1024).foldlM place {} =
      some ⟨some 2048,0,2050,[0,1]⟩ := by
    change ([1024,2048] : List Nat).foldlM place {} = _
    decide +kernel
  simp only [ranks]
  simp [guard,small]

theorem sized (k : InputKind) :
    (DriverScopeDisk.first k).size + LinkShared.second.size < 256 * 2^20 := by
  cases k <;> decide +kernel

#print axioms two
#print axioms sized
end LinkReference.Equivalence.DriverExpandStable
