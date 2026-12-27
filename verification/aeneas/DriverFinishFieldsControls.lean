import DriverFinishFields
import DriverDiagnosedBinderControls
import AssignedNamesCases

/-! Two files with global suffix index 1. Use the existing PC32 walk
and the catalog's always-miss name dictionary for the three GNU bounds.
This exercises the projection, not a witness to all sixteen jobs. -/
namespace LinkReference.Equivalence.DriverFinishFields.Controls
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagnosedBinder DriverProductionRefusal DriverDiagClosed.Controls
open private file from DriverDiagClosedControls
open DriverDiagnoseJoin.Controls DriverBinderResult.Controls
open private before from DriverDiagnoseJoinControls
open private syms one from DriverBinderResultControls
open SymbolStepCases (list)
open bald_resolve_shard_state (ShardLists)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

local instance : bald_resolve_shard_state.Foreign Unit := ⟨Unit,Unit,Unit⟩

private def pilot := before

private def old : Entry Unit Unit :=
  { mid := one false, symbols := syms, fields := fun _ _ _ => fail .panic
    eh := false, pred := ⟨fun _ _ => fail .panic⟩, keep := fun _ => fail .panic
    capture := fun _ => fail .panic, args := pilot.args, diagnostics := pilot.diagnostics }

private def callbacks : bald_resolve_assign.order.Others (σ := Unit) ShardLists where
  target_bounds s sh gs ids := ok (sh,gs,s,ids)
  before_numbers s a sh gs v := ok (a,sh,gs,s,v)
  before_forced s a sh gs v := ok (a,sh,gs,s,v)
  after_forced s a sh gs v := ok (a,sh,gs,s,v)
  bind s sh gs v := ok (sh,gs,s,v)
  «alias» s sh gs v _ := ok (sh,gs,s,v)

private def handoff (s : ShardLists) : Rest where
  files := pilot.res.file_globals
  undefined := s.undefined
  history := alloc.vec.Vec.new _
  candidates := s.tls_candidates
  dynamicCandidates := alloc.vec.Vec.new _
  defined := alloc.vec.Vec.new _
  renamed := alloc.vec.Vec.new _
  aliases := alloc.vec.Vec.new _
  aliasIds := alloc.vec.Vec.new _
  strong := alloc.vec.Vec.new _
  absolute := alloc.vec.Vec.new _
  originals := ⟨[]⟩
  provides := .Resolved
  locals := ⟨[]⟩

private abbrev Row := bald_resolve_shard_state.bald_resolve_types.Global (σ := Unit)

private def setup (g : Row) : Inputs Unit Unit Unit ShardLists where
  copy := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  arena := ()
  keyed := none
  tables := [list [g] (by simp)]
  fits := by simp [SymbolStepCases.list]; scalar_tac
  keys := ()
  plan := ⟨true,Slice.new _,Slice.new _⟩
  start := fun _ _ s => s
  read := handoff

private def run (substitute : Bool) : Option Bool := do
  let files := list [file true false false,file false true false]
  let table := { SymbolStepCases.table with number := fun s _ _ => ok (⟨1#usize,0#u32,false⟩,s) }
  let .ok (some g,_,notes,[]) := (bald_resolve_walk.walk_shard table SymbolStepCases.reports
      ⟨files,list [none,none],⟨false,false⟩⟩ none (list [])
      ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩ []).match | none
  let .Section p := g.def | none
  let row : Row := ⟨(),g.strong,.Section ⟨p.file,p.sym⟩,g.rank,g.undef_type,g.visibility,
    g.tls,.None,g.version_alias,g.variant_cc,g.unique⟩
  let mid : DriverBinderResult.Mid Unit := alloc.vec.Vec.from
    [⟨[()],alloc.vec.Vec.new _,notes.saw_common,alloc.vec.Vec.new _,alloc.vec.Vec.new _,
      alloc.vec.Vec.new _,()⟩] (by scalar_tac)
  let j ← (install (setup row) callbacks { old with mid }).read
  let b := if substitute then { j.res with file_globals := alloc.vec.Vec.new _ } else j.res
  let [u,x,y,z] := b.globals.val | none
  let .Section owner := u.def | none
  let .LinkerDefined := x.def | none
  let .LinkerDefined := y.def | none
  let .LinkerDefined := z.def | none
  return owner.file.val == 1 && owner.sym.val == 1 && u.rank.val == 3 && u.strong.val == 3 &&
    b.file_globals.val.map (·.val) == [[0#u32],[0#u32]] && b.shards.maps.val.map (fun xs => xs.length) == [1] &&
    b.undefined_tail.val == 4 && b.undefined.val.isEmpty && !b.has_common && !b.mixed_tls

#guard old.read.isNone
#guard run false == some true
#guard run true == some false

/-- Substitute the globals for the file map without touching any other field. -/
private def wrongMap :=
  let t := Control_bald_resolve_run.data_fn_finish
  t.withRow 160 (((t.row? 160).getD []).map fun w =>
    if w.place == "_419" then { w with value := .use (.move "_118" .other) } else w)

private def row : Row :=
  ⟨(),3#u32,.Section ⟨1#u32,1#u32⟩,3#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

private def refused := { callbacks with bind := fun _ _ _ _ => fail .panic }

#guard (install (setup row) callbacks old).read.isSome
#guard (install (setup row) refused old).read.isNone

private def empty : ShardLists :=
  ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

private def operandsOnly : Settled Unit ShardLists :=
  ⟨(),collected (setup row) old.mid,(setup row).globals,alloc.vec.Vec.new _,empty⟩

#guard (decode wrongMap).isSome
#guard ((decode wrongMap).bind (execute (setup row) operandsOnly empty)).isNone

theorem nonempty :
    let r := result (setup row) operandsOnly empty
    (decode Control_bald_resolve_run.data_fn_finish).bind
      (execute (setup row) operandsOnly empty) = some r ∧
    r.globals.val[0]?.map (·.def) = some (.Section ⟨1#u32,1#u32⟩) ∧
    r.file_globals.val.map (·.val) = [[0#u32],[0#u32]] ∧
    r ≠ { r with file_globals := alloc.vec.Vec.new _ } := by
  refine ⟨normalReturn _ _ _,rfl,rfl,?_⟩
  intro same
  have bad := congrArg (fun r => r.file_globals.val.length) same
  exact absurd (show 2 = 0 from bad) (by decide)

#print axioms nonempty
end LinkReference.Equivalence.DriverFinishFields.Controls
