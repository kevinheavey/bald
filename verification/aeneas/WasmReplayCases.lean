import WasmLoadOrder

/-! Small states of the replay on which each fault shows. -/
open Aeneas Aeneas.Std Result bald_wasm_load_order
namespace WasmReplayCases

instance : Foreign Unit := ⟨Unit,fun _ _ => Unit,Unit,Unit,Unit⟩

def result {α : Type _} {β : Type} (m : Result α) (f : α → β) : Option β :=
  match m.match with
  | .ok x => some (f x)
  | _ => none

/-- A strong reference to a member that has offered its names loads it. -/
def ReplayLazy : Option Bool := result (load_order.Member.reference .Lazy) (·.1)

/-- Nothing was waiting for this member. -/
def ReplayWaiting : Option Bool := result (load_order.Member.begin_offer .Waiting) (·.1)

/-- A library doesn't replace a definition. -/
def ReplayProvided : Option Bool := result (load_order.Name.provide (.Defined 3#u32 true)) fun
  | .Provided => true
  | _ => false

def vec {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α := .from l h
def slice {α : Type} (l : List α) (h : l.length ≤ Usize.max := by scalar_tac) : Slice α := .from l h

def provider : Dyn (fun d => core.ops.function.Fn d Std.Usize (Option Std.Usize)) :=
  ⟨Unit,⟨⟨⟨fun _ _ => ok none⟩,fun _ _ => ok (none,())⟩,fun _ _ => ok none⟩,()⟩

/-- Two files define the name 0, both in a COMDAT group. File 0 waits for file 1, which has just come to its copy. -/
def state : load_order.Replay where
  input := {
    trace := false, eager := 1#usize, positions := slice [], definitions := slice [], provider, members := slice []
    symbols := ⟨vec [⟨0#u32,0#u32,true,true,true⟩,⟨0#u32,0#u32,true,true,true⟩],vec [(0#u32,1#u32),(1#u32,2#u32)]⟩
    bitcode := ⟨vec [],vec []⟩, bitcode_positions := slice [], bitcode_members := slice [], selected_for := slice [], roots := slice []
    complete := true, generated := slice [], active := slice [true,true], names := 1#usize, libraries := slice [], variants := slice [], met := slice []
    met_names := ⟨[]⟩, groups := none }
  state := vec [.Absent]
  members := vec []
  stack := vec [(0#usize,0#usize),(1#usize,1#usize)]
  progress := vec [.Open,.Open]
  contested := vec [0#u32]
  claimed := vec []
  claims := 0#usize
  next_symbol_rank := 0#usize
  variants := ⟨[]⟩
  met := ⟨[]⟩
  split := none
  order := {
    symbol_ranks := vec [0#usize], object_end_ranks := vec [0#usize,0#usize], trace := vec [], extractions := vec [], offered := vec []
    bitcode_met := vec [], bitcode_suspensions := vec [], parse := vec [0#usize,1#usize], list := vec [], first_definitions := vec []
    suspensions := vec [], contested := vec [], shared_weak := vec [], bitcode_parse := vec [], met_duplicates := vec []
    met_holders := vec [], file_parse := vec [], unselected := vec [], unreached := vec [] }
  turn := ⟨0#usize,0#usize,0#usize⟩

/-- File 0 claims the name, so file 1 drops its copy. For file 0 itself the name isn't claimed. -/
def ReplayClaimed : Option Bool := result (load_order.Replay.claimed_outside state 0#usize 0#usize) (·.1)

/-- `claimed` covers both files. Once file 1 ends, it covers one. -/
def ReplayClaims : Option Nat := result (load_order.Replay.end {state with claims := 2#usize} 1#usize 2#usize) (·.2.claims.val)

/-- A library defines the name, so a weak definition of it doesn't count. -/
def ReplayWeak : Option Bool :=
  result (load_order.Replay.define {state with state := vec [.Provided]} 2#usize 1#usize ⟨0#u32,0#u32,true,true,false⟩) fun r =>
    r.2.state.val.any fun | .Defined .. => true | _ => false

/-- File 1 was begun and file 0 wasn't, so member 1, which is file 0, is left out. -/
def ReplayLeft : Option (List Nat) :=
  result (load_order.unplaced (slice [some 1#usize,some 0#usize]) (slice [.Unplaced,.Listed])) fun v => v.val.map (·.val)

end WasmReplayCases
