import ResolveLazyShard

/-! Names that the members of two archives define. Inputs 0 to 2 are one archive, and 3 and 4 the next. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_shard
open bald_resolve_lazy_shard.bald_resolve_lazy_providers
namespace NameShardCases

def member (n : Std.U32) (h : n.val ≠ 0 := by decide) : MemberIndex := ⟨⟨n, by scalar_tac⟩⟩

def order : bald_resolve_lazy_shard.bald_resolve_scan_order.ScanOrder where
  rank := alloc.vec.Vec.from [] (by scalar_tac)
  read_until := none
  explicit_groups := alloc.vec.Vec.from [] (by scalar_tac)
  start := alloc.vec.Vec.from [0#u32, 0#u32, 0#u32, 3#u32, 3#u32] (by scalar_tac)
  lld := false
  keeps_commons := false
  skip_backward := false
  skip_backward_from_dsos := false

def define (id : Std.U64) (n : Std.U32) (archive : Std.Usize) (real : Bool) (h : n.val ≠ 0 := by decide) : Definition :=
  ⟨id, 1#u32, member n h, archive, real⟩

def run : List Definition → Shard × Slice (Option Metadata) → Result (Shard × Slice (Option Metadata))
  | [], x => ok x
  | d :: ds, x => do let next ← x.1.add order x.2 d; run ds next

def filled (ds : List Definition) (limit : Std.Usize) : Option (Shard × Slice (Option Metadata)) :=
  match (do let s ← Shard.new 0#usize 2#usize limit; run ds (s, Slice.from [none, none, none] (by scalar_tac))).match with
  | .ok x => some x
  | _ => none

def number (m : MemberIndex) : Nat := m.inner.val.val - 1

/-- The number of each name with its flags, and the slots. -/
def names (ds : List Definition) : Option (List Nat × List (Option (Nat × Option Nat))) :=
  (filled ds 9#usize).map fun x => (x.1.names.map (·.ordinal.inner.val.val), x.2.val.map (·.map fun m => (number m.any_member, m.real_member.map number)))

def lists (ds : List Definition) : Option (List (List (Nat × Option Nat))) :=
  (filled ds 9#usize).map fun x => x.1.providers.entries.map fun e => e.2.val.map fun p => (number p.member, p.strong.map number)

def later (ds : List Definition) (limit : Std.Usize) : Option (Option (List (Nat × Nat))) :=
  (filled ds limit).map fun x => x.1.later.list.map fun l => l.val.map fun p => (p.1.val, p.2.val)

/-- Two members of the first archive and both members of the second define one name. The other name is in one member. -/
def both : List Definition :=
  [define 7#u64 1#u32 0#usize false, define 8#u64 1#u32 0#usize true, define 7#u64 2#u32 0#usize true, define 7#u64 4#u32 3#usize false,
    define 7#u64 5#u32 3#usize true]

def ShardArchive := lists [define 7#u64 1#u32 0#usize false, define 7#u64 2#u32 0#usize true]
def ShardReal := names both
def ShardUsed := names [define 7#u64 1#u32 0#usize false]
def ShardLater := later both 2#usize
def ShardFlags := names [define 7#u64 1#u32 0#usize false, define 7#u64 2#u32 0#usize false]
def ShardFirst := lists [define 7#u64 1#u32 0#usize true, define 7#u64 4#u32 3#usize false]
def ShardInsert := lists [define 7#u64 1#u32 0#usize false, define 7#u64 4#u32 3#usize true, define 7#u64 5#u32 3#usize true]

/-! What members add from their rows, and the finished lists. -/

open bald_resolve_lazy_shard.bald_resolve_extract_types bald_resolve_lazy_shard.bald_input_facts.member

/-- Rows of kinds in turn: undefined, weak, strong. -/
instance : Foreign Unit where
  type0 := Unit
instance : Calls Unit where
  function0 _ _ h := ok h
  function1 _ _ i := ok (some (if i.val = 0 then .StrongUndef else if i.val = 1 then .Def else .StrongDef))
  function2 _ := ok 3#usize

def hears : core.ops.function.Fn Unit Std.U64 Unit where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok () }, call_mut := fun _ _ => ok ((), ()) }
  call := fun _ _ => ok ()

def row (id : Std.U64) (flags : Std.U32) : GsymMeta := ⟨1#u32, flags, 0#u64, id⟩

def seen (r : Result (Shard × Slice (Option Metadata))) : Option (List (Nat × Option Nat) × List (Nat × Nat × Bool)) :=
  match r.match with
  | .ok x => some (x.2.val.filterMap (·.map fun m => (number m.any_member, m.real_member.map number)), x.1.versioned.val.map fun v => (number v.1, v.2.1.val, v.2.2))
  | _ => none

def fresh : Result (Shard × Slice (Option Metadata)) := do
  let s ← Shard.new 0#usize 0#usize 9#usize
  ok (s, Slice.from [none, none, none] (by scalar_tac))

/-- The last row is a function, which is not real. -/
def readRows (flags : Std.U32) : Option (List (Nat × Option Nat) × List (Nat × Nat × Bool)) := seen do
  let x ← fresh
  Shard.add_rows (σ := Unit) hears x.1 order x.2 4#usize
    (.Deferred (), Slice.from [row 7#u64 0#u32, row 8#u64 1#u32, row 9#u64 flags] (by scalar_tac)) ()

def readRoutes : Option (List (Nat × Option Nat) × List (Nat × Nat × Bool)) := seen do
  let x ← fresh
  x.1.add_routes order x.2 4#usize (Slice.from [⟨7#u64, 1#u32, 3221225477#u32⟩, ⟨8#u64, 1#u32, 6#u32⟩] (by scalar_tac))

def finished (ds : List Definition) : Option (List (Nat × List Nat)) :=
  match (do
    let s ← Shard.new 0#usize 2#usize 9#usize
    let x ← run ds (s, Slice.from [none, none, none] (by scalar_tac))
    let ls ← bald_resolve_lazy_shard.lists x.1.names x.1.providers
    let one ← alloc.vec.Vec.push (alloc.vec.Vec.new _) ls
    joined (σ := Unit) one 1#usize).match with
  | .ok m => some (m.entries.map fun e => (e.1.val, e.2.val.map fun p => number p.member))
  | _ => none

def RowsReal := readRows 8#u32
def RowsNote := readRows 0#u32
def RouteReal := readRoutes
def ListsKey := finished both
def ListsJoin := finished both

end NameShardCases
