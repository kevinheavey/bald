import DriverTablesJoin

/-! An order-sensitive gather beside an order-insensitive dedup. Expose
the classifier arguments and winner inputs in the returned values. -/
namespace LinkReference.Equivalence.DriverTablesJoin.Controls
open DriverShardPrep (Gathering Scatter)
open DriverComdatPrep (Projection Discards untouched)
open DriverProductionGuards (Inspect)

private abbrev shape : LinkRoutes.Types :=
  ⟨Unit,Unit,Unit,Unit,Unit,Nat,Discards,List Scatter,Unit,Discards × List Scatter,
    Unit,Unit,List Nat × Discards,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

private def shard (i : Nat) : Scatter :=
  ⟨fun s => if s = 0 then 0 else 1,fun _ => some (i+1)⟩

private def gather : Gathering shape Scatter where
  header _ := ⟨2,1,8,[1]⟩
  worker _ iu := if iu.1 = iu.2 then some (shard iu.1) else none
  join _ ws := ws
  output := id
  rows ws s := ws.map fun w => w.slice s
  ordered _ _ _ _ := rfl

private def mask : Projection shape Unit where
  header _ := ⟨0,0,false⟩
  branches _ := ⟨fun _ => .error (),fun _ ms => ms,fun _ bs => (bs,none,false),fun _ _ _ => []⟩
  pack := id
  masks := Discards.masks
  copy _ _ _ := rfl

variable (base : LinkRoutes.Calls shape) (inspect : Inspect shape)

private def testCalls (base : LinkRoutes.Calls shape) (inspect : Inspect shape) :=
  joined gather mask {base with
    classify := fun _ us d => some (us,d)
    winners := fun _ _ d z => (d,z)} (fun _ => false) inspect

theorem compatible :
    ∃ p : DriverProductionObserve.Prepared (testCalls base inspect) () [0,1],
      p.classes = ([0,1],p.dropped) ∧ p.winners = (untouched 2,p.shards) ∧
      gather.rows p.shards 0 = [[some 1],[some 2]] ∧
      (testCalls base inspect).kept p.dropped 1 1 = true :=
  ⟨⟨[shard 0,shard 1],untouched 2,([0,1],untouched 2),rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩

theorem reversed :
    (testCalls base inspect).comdat () [1,0] = some (untouched 2) ∧
    ¬ Nonempty (DriverProductionObserve.Prepared (testCalls base inspect) () [1,0]) := by
  refine ⟨rfl,?_⟩
  rintro ⟨p⟩
  have fail : (none : Option (List Scatter)) = some p.shards := p.globals
  cases fail

theorem stale (p : DriverProductionObserve.Prepared (testCalls base inspect) () [0,1]) :
    p.classes ≠ ([0,1],untouched 1) ∧ p.classes ≠ ([1,0],untouched 2) := by
  obtain ⟨good,cls,win,_⟩ := compatible base inspect
  cases unique p good
  rw [cls]
  have d : p.dropped = untouched 2 := congrArg Prod.fst win
  rw [d]
  decide

example : excluded { (default : SystemLink.ObjectFile) with
    sections := #[default,{(default : SystemLink.Contribution) with flags := 0x80000000}] } = true := by decide

example : rows .repeated (fun _ => 3) 3 = [[some 1],[some 1]] := rfl

example : let route := fun n : String => if n = "g" then 2 else 3
    rows .renamed route 2 = [[some 2],[]] ∧ rows .caller route 2 = [[],[]] := by decide

#print axioms compatible
#print axioms reversed
#print axioms stale
end LinkReference.Equivalence.DriverTablesJoin.Controls
