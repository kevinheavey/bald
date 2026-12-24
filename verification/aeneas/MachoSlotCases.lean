import MachoIncrSlotsState

/-! Small tables of slots and selectors. -/
open Aeneas Aeneas.Std Result bald_macho_incr_slots_state
namespace MachoSlotCases

def bytes (l : List Nat) : List Std.U8 := l.map fun n => ⟨BitVec.ofNat 8 n⟩

def vec (l : List Std.U8) : alloc.vec.Vec Std.U8 := if h : l.length ≤ Std.Usize.max then .from l h else alloc.vec.Vec.new _

/-- A run of `count`, as four bytes, that starts at slot 0 of owner 1. -/
def owned (owner : Nat) (count : List Nat) : List Std.U8 := bytes ([owner,0,0,0] ++ count ++ [0,0,0,0,0,0,0,0])

/-- The number of runs after a slot joins a run whose count is full. -/
def SlotRunFull : Option Nat :=
  match (local_slots.LocalSlots.push (vec (owned 1 [255,255,255,255])) ⟨1#u32,0x7fffffff8#u64⟩).match with
  | .ok r => some (r.val.length / 16)
  | _ => none

def second : core.ops.function.FnMut Unit Std.U32 Bool := ⟨⟨fun _ o => ok (o = 2#u32)⟩,fun _ o => ok (decide (o = 2#u32),())⟩

/-- The first owner that is left after owner 1 is removed. -/
def SlotCompact : Option Nat :=
  match (local_slots.LocalSlots.retain_owners second (vec (owned 1 [1,0,0,0] ++ owned 2 [1,0,0,0])) ()).match with
  | .ok r => r.val[0]?.map (·.val)
  | _ => none

/-- One stub at 26 of a table with a stride of 13 bytes. -/
def table : objc_slots.Slots := some ⟨if h : 1 ≤ Std.Usize.max then .from [⟨26#u64,8#u64,16#u64,8#u64,⟨0#u32,0#u32⟩⟩] h else alloc.vec.Vec.new _,
  26#u64,⟨⟨13#u64,by decide⟩⟩⟩

/-- Whether an address inside the stub finds it. -/
def SelectorInside : Option Bool := match (objc_slots.Slots.get table 30#u64).match with
  | .ok r => some r.isSome
  | _ => none

def addresses (l : List Std.U64) : alloc.vec.Vec Std.U64 := if h : l.length ≤ Std.Usize.max then .from l h else alloc.vec.Vec.new _

/-- The uses of the stub after one reference. -/
def SelectorUses : Option (Nat × Nat) :=
  match (objc_slots.Slots.count (core.iter.traits.iterator.IteratorVecIntoIter Std.U64) table (addresses [26#u64])).match with
  | .ok (some _,some t) => t.slots.val[0]?.map fun s => (s.users.live.val,s.users.strong.val)
  | _ => none

/-- The length of the run that lists one address twice. -/
def SelectorTwice : Option Nat :=
  match (selector_refs.SelectorRefs.from_values (core.iter.traits.iterator.IteratorVecIntoIter Std.U64) (addresses [5#u64,5#u64])).match with
  | .ok r => r.val[8]?.map (·.val)
  | _ => none

/-- A run of one address, the last there is. -/
def last : List Std.U8 := bytes [255,255,255,255,255,255,255,255,1,0,0,0,1,0,0,0]

def SelectorLast : Option Bool :=
  match (selector_refs.Runs.parse (vec last).deref).match with
  | .ok r => some r.isSome
  | _ => none

/-- The first address of the second run. -/
def SelectorRow : Option Nat :=
  let runs := vec (bytes [1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,2,0,0,0,1,0,0,0])
  match (do
    let v ← selector_refs.SelectorRefs.values runs
    let (_,v) ← selector_refs.Values.Insts.CoreIterTraitsIteratorIteratorU64.next v
    let (x,_) ← selector_refs.Values.Insts.CoreIterTraitsIteratorIteratorU64.next v
    ok x : Result (Option Std.U64)).match with
  | .ok x => x.map (·.val)
  | _ => none

end MachoSlotCases
