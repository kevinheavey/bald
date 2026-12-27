import DriverIndexedClash
import DriverClashJoinControls
import DriverBindOriginsControls

/-! Run the serial split and the actual storage-backed table on two
occurrences of one object, using the same symbol index in both files.
Keep the continuation successful and vary just the published high word. -/
open Aeneas Aeneas.Std Result SymbolStepCases
namespace LinkReference.Equivalence.DriverIndexedClash.Controls
open DriverClashJoin DriverProductionDuplicate DriverClashesBridge
open DriverMergeErrorExtract
open private DriverBindOrigins.Controls.object from DriverBindOriginsControls

private def obj : bald_resolve_walk.bald_input_types.ObjectFile (σ := Unit) :=
  let o := DriverBindOrigins.Controls.object false 1#u16
  { o with «name» := toStr "x.o"
           symbols := list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,
             { symbol 16#u8 with st_value := 7#u64 }]
           gsym_meta := list [⟨1#u32,0#u32,0#u64,0#u64⟩] }

private def inputs : bald_resolve_walk.Inputs (σ := Unit) :=
  ⟨list [obj,obj],list [none,none],⟨false,false⟩⟩

private def storage (second : Std.U32) : bald_resolve_walk.region.Names (σ := Unit) :=
  let ends := Std.Array.make 17#usize (0#u32 :: List.replicate 16 1#u32) (by simp)
  let row (k : Std.U32) : Slice bald_resolve_walk.bald_resolve_occ.Occ :=
    list [⟨1#u32,1#u32,(⟨BitVec.ofNat 64 (k.val * 2^32)⟩,id)⟩] (by simp)
  let slot (k : Std.U32) := (list [(0#u32,fun _ : Std.U32 => k)] (by simp),1#usize)
  ⟨inputs.files,list [(row 0#u32,ends),(row second,ends)] (by simp),list [],list [],list [],list [slot 0#u32,slot second] (by simp)⟩

private def receiver :=
  let v := DriverReportExtractSample.object false 1#u16 0#u32
  DriverReportExtractSample.sink v v

private def setup (second : Std.U32) : Setup Unit Unit Unit where
  inputs := inputs
  storage := storage second
  exclude := false
  frame q := {
    state := ⟨⟨list [],list [],0#usize⟩,if h : q.2.1.2.length ≤ 100 then list q.2.1.2 h else list [],
      ⟨alloc.vec.Vec.from [0#u64] (by scalar_tac),0#usize⟩⟩
    sections := list []
    notes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩
    receiver := { receiver with shard := DriverBindNumbering.index q.1 }
    names := fun _ => Sample.x
    rest := ShardListsCases.shard false [] [] (by simp) }

/-- A spare second key keeps the altered local ID in bounds in the
fault-injection runs below. -/
private def twoKeys : Slice DriverBindRegions.Row :=
  list ((0#u32,2#u32,[⟨12#u64,1#u32,0#u32⟩,⟨13#u64,1#u32,1#u32⟩]) ::
    List.replicate 15 (0#u32,0#u32,[])) (by simp)

private def check (ns : Slice DriverBindRegions.Row) (second : Std.U32) (early : Option (List bald_resolve_shard_state.bald_args_diagnostics.ResolveError)) :
    Option (Nat × List Bool × List Bool × Option Nat) := do
  let p := setup second
  let t ← DriverBindRegions.resolveMid ns [] false (fun n => some (List.replicate n (none : Cell Unit)))
  let v ← got (bald_par.each (fun q => ((p.worker ns q).job inputs).call) (items ns t).val)
  let suffix := fun l k j : Nat => if (l,k,j) = (9,0,0) then " here" else "stale"
  let rows := Drain.shard_out none false 9 suffix v
  let sort : Permute _ := fun es => ⟨es,.refl _⟩
  let value := projectedBind (fun _ => sort) (fun _ => []) (fun _ => rows)
    DriverFinishBridge.errors (fun _ => early) (fun _ => some 8) ()
  let original := v.flatMap DriverFinishBridge.errors
  let messages := (rows.flatMap DriverFinishBridge.errors).map fun e =>
    original.map (·.message ++ " here") == [e.message]
  return (v.length,original.map isDuplicate,messages,value)

#guard check twoKeys 0#u32 (some []) == some (16,[true],[true],none)
#guard check twoKeys 1#u32 (some []) == some (16,[],[],some 8)
#guard check twoKeys 1#u32 none == some (16,[],[],none)

/-- Exercise the numbering cut as well. There is exactly one key
in this fixture. Read its count, entry and both stores from the
actual sixteen calls before running the indexed workers. -/
private def numbered (mask : Std.U16) := do
  let ends := Std.Array.make 17#usize (0#u32 :: List.replicate 16 1#u32) (by simp)
  let os : Slice bald_resolve_shards.bald_resolve_occ.Occ :=
    list [⟨1#u32,1#u32,(12#u64,id)⟩]
  let scan : DriverNumberedOrigins.Scan Unit _ :=
    ⟨(), inputs.files,
      ⟨list [(os,ends),(os,ends)] (by simp),list [alloc.vec.Vec.new _,alloc.vec.Vec.new _],
       list [1#u16,mask] (by simp)⟩,
      Std.Array.make 16#usize (List.replicate 16 1#usize) (by simp),fun _ => false⟩
  let rs ← scan.run
  let ((_,n,t),w) ← rs[0]?
  let key ← DriverBindNumbering.lookup t (12#u64,1#u32)
  let a ← w.got (0,0)
  let b ← w.got (1,0)
  guard (a = 0 ∧ b = key ∧ a = b ∧ n.val = 1)
  let rows : List DriverBindRegions.Row := rs.map fun (r : DriverBindNumbering.Row Unit) =>
    (r.1.1,r.1.2.1,if r.1.2.1.val = 0 then [] else [⟨12#u64,1#u32,LinkReference.Keys.narrow key⟩])
  if h : rows.length = 16 then
    check (list rows (by omega)) (LinkReference.Keys.narrow b) (some [])
  else none

#guard numbered 1#u16 == some (16,[true],[true],none)
#guard numbered 0#u16 == none

theorem matched : Production.view receiver.inputs = Walk.view inputs := rfl

#print axioms matched
end LinkReference.Equivalence.DriverIndexedClash.Controls
