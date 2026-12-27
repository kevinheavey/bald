import Control_bald_resolve_shards

/-! Normal MIR of a single resolve_phase1 validation iteration.
Follow Some(file), not the exhaustion edge. Stop at each error arm or
the back edge. The three choices are *values* of tests, never PCs. -/
namespace LinkReference.Occurrence.Guard
open Aeneas.Control Control_bald_resolve_shards
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def flag (b : Bool) : Choice := .arm (if b then "true" else "false")

def iteration (fits mismatch lengths : Bool) : View Nat where
  entry := 16
  iteration := true
  stop := fun pc => [251,223,239].contains pc
  emit := fun pc _ => [pc]
  onEdge := fun pc c =>
    let take := match pc with
      | 17 => Choice.arm "core::option::Option::Some"
      | 215 => .arm (if fits then "core::ops::control_flow::ControlFlow::Continue"
                    else "core::ops::control_flow::ControlFlow::Break")
      | 222 => flag mismatch
      | 237 => flag lengths
      | _ => .jump
    if c = take then some [] else none

private def path (fits mismatch lengths : Bool) : List Nat :=
  [16,17,211,212,213,214,215] ++
  if fits then [216,217,218,219,220,221,222] ++
    if mismatch then [223] else [234,235,236,237,if lengths then 238 else 239]
  else [251]

theorem paths (fits mismatch lengths : Bool) (word : List Nat) :
    Returns fn_phase (iteration fits mismatch lengths) word ↔ word = path fits mismatch lengths := by
  have cert : traces fn_phase (iteration fits mismatch lengths) 24 =
      some [path fits mismatch lengths] := by
    cases fits <;> cases mismatch <;> cases lengths <;> decide +kernel
  rw [traces_exact cert,List.mem_singleton]

theorem back_edge (fits mismatch lengths : Bool) :
    (∃ w, Returns fn_phase (iteration fits mismatch lengths) w ∧ 238 ∈ w) ↔
      fits = true ∧ mismatch = false ∧ lengths = true := by
  simp only [paths,exists_eq_left]
  cases fits <;> cases mismatch <;> cases lengths <;> decide

/-- The false arm goes through formatting to the Err assignment,
without updating the count. -/
def rejected : View Nat where
  entry := 239
  stop := fun pc => pc == 244
  emit := fun pc _ => [pc]

theorem rejection (word : List Nat) :
    Returns fn_phase rejected word ↔ word = [239,240,241,242,243,244] := by
  have cert : traces fn_phase rejected 10 = some [[239,240,241,242,243,244]] := by decide +kernel
  rw [traces_exact cert,List.mem_singleton]

/-- The caller enters the arena closure with the object from the enumerated
pair. In the arena, follow empty wrap_rename up to the FileRows aggregate,
before the serial / large scatter decision. -/
def collect : View Nat where
  emit := fun pc _ => [pc]

def noWrap : View Nat where
  emit := fun pc _ => [pc]
  stop := fun pc => pc == 7
  onEdge := fun pc c => if pc == 6 && c != flag true then none else some []

theorem construction (word : List Nat) :
    (Returns fn_collect collect word ↔ word = [0,1,2,3,4,5]) ∧
    (Returns fn_arena noWrap word ↔ word = [0,1,2,3,4,5,6,7]) := by
  have outer : traces fn_collect collect 10 = some [[0,1,2,3,4,5]] := by decide +kernel
  have inner : traces fn_arena noWrap 10 = some [[0,1,2,3,4,5,6,7]] := by decide +kernel
  rw [traces_exact outer,traces_exact inner,List.mem_singleton,List.mem_singleton]
  exact ⟨Iff.rfl,Iff.rfl⟩

#print axioms back_edge
#print axioms rejection
#print axioms construction
end LinkReference.Occurrence.Guard
