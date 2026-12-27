import DriverRefusalWork
import DriverRefusalReturnsControls

/-! Use the actual ID builders and candidate selector. A different
in-range ID can still be unique and miss the live name. A second
strong undefined row is a different diagnostic workload. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverRefusalWork.Controls
open DriverProductionRefusal DriverRefusalReturns
open bald_undefined_diagnose DriverPositiveDiag UndefinedCandidatesCases
open DriverRefusalJoined.Controls
open private trial from DriverRefusalJoinedControls
attribute [local instance] instCallsUnit_driverRefusalJoinedControls
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
open bald_resolve_shard_state

local instance : bald_resolve_shard_state.Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit

private def row (rank : Std.U8) : bald_resolve_shard_state.bald_resolve_types.Global (σ := Unit) :=
  ⟨(),0#u32,.WeakUndef,rank,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def build (second : Bool) : Result ShardLists := do
  let a ← undefined_globals (σ := Unit) (Slice.from [row 3#u8,row 0#u8] (by scalar_tac)) 0#u32
  let b ← undefined_globals (σ := Unit)
    (Slice.from [row (if second then 0#u8 else 3#u8)] (by scalar_tac)) 2#u32
  let shard := fun ids => (⟨[],alloc.vec.Vec.new _,false,alloc.vec.Vec.new _,ids,alloc.vec.Vec.new _,()⟩ :
    ShardOut (σ := Unit))
  ShardLists.gather (σ := Unit) (Slice.from [shard a,shard b] (by scalar_tac))
end

private def job (ids : alloc.vec.Vec Std.U32) (second : Bool) : Job Unit :=
  let j := trial false false
  let defn := global 3#u8 0#u32
  let a := global 0#u8 3#u32
  let b := if second then global 0#u8 4#u32 else defn
  let gs := alloc.vec.Vec.from [defn,a,b,defn,defn,defn] (by scalar_tac)
  { j with res := { j.res with globals := gs, undefined := ids, undefined_tail := gs.len } }

private def listed (second : Bool) : Option (List Nat) :=
  match (do
    let lists ← build second
    let candidates ← choose (job lists.undefined second)
    ok (candidates.val.map fun (c : MaskItem) => (show Std.U32 from c.1).val)).match with
  | .ok xs => some xs
  | _ => none

#guard listed false == some [1]
#guard listed true == some [1,2]

private def live (n : Std.U32) := job (alloc.vec.Vec.from [n] (by scalar_tac)) false
private def extra := job (alloc.vec.Vec.from [1#u32,2#u32] (by scalar_tac)) true

theorem accepted : Work (live 1#u32) ∧ indices (live 1#u32) = [1] := by
  have old := DriverRefusalReturns.Controls.accepted false
  refine ⟨⟨old.valid,?_,old.ordinary⟩,?_⟩
  · change [1].Nodup; decide
  · rfl

theorem changed : Work (live 2#u32) ∧
    DriverDiagnosticRoom.checkedPrefix (live 2#u32).res = false := by
  refine ⟨⟨?_,?_,(DriverRefusalReturns.Controls.accepted false).ordinary⟩,?_⟩
  · intro id h
    obtain rfl := List.mem_singleton.mp (show id ∈ [2#u32] from h)
    change 2 < 6; decide
  · change [2].Nodup; decide
  · decide +kernel

theorem additional : (indices extra).Nodup ∧ ¬ Work extra := by
  refine ⟨by change [1,2].Nodup; decide,?_⟩
  intro w
  have onlyFirst := (w.ordinary 1 (global 0#u8 3#u32) rfl
    (fun q => (by decide : (3#u32 : Std.U32) ≠ 0#u32) (q rfl rfl))).2.2
  exact (by decide : (2 : Nat) ≠ 1) (onlyFirst 2 (global 0#u8 4#u32) rfl
    (fun q => (by decide : (4#u32 : Std.U32) ≠ 0#u32) (q rfl rfl)))

private def refused (n : Std.U32) : Option Bool :=
  match observe (some (live n)) with
  | .returned (.error _) => some true
  | .returned (.ok _) => some false
  | _ => none

#guard refused 1#u32 == some true
#guard refused 2#u32 == some false
#print axioms accepted
#print axioms changed
#print axioms additional
end LinkReference.Equivalence.DriverRefusalWork.Controls
