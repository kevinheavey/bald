import WasmMemoryTypes

/-! Two objects, with three functions of which one adapts a signature. The linker makes four more. -/
open Aeneas Aeneas.Std Result bald_wasm_memory_types
namespace WasmFunctionCases

def get {α : Type} (r : Result α) : Option α :=
  match r.match with
  | .ok x => some x
  | _ => none

def chunks : alloc.vec.Vec (Std.Usize × Std.Usize) := ⟨.from [(0#usize,0#usize),(0#usize,2#usize),(1#usize,1#usize)] (by simp; scalar_tac)⟩
def lengths : alloc.vec.Vec Std.Usize := ⟨.from [3#usize,2#usize] (by simp; scalar_tac)⟩

/-- The functions of the second object go first. -/
def second : core.ops.function.Fn Unit (Std.Usize × Std.Usize) Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ r => ok (r.1 == 1#usize) }, call_mut := fun _ r => ok (r.1 == 1#usize, ()) }
  call := fun _ r => ok (r.1 == 1#usize)

def table (n : NativeFunctions) : List (List (Option Nat)) := (n.ids : List (List (Option Std.U32))).map (·.map (·.map (·.val)))

def first : Option (List (List (Option Nat))) := do
  let n ← get (NativeFunctions.new (core.iter.traits.collect.IntoIteratorVec Std.Usize) chunks lengths 5#u32)
  return table n

/-- Four imports, and one missing function. The linker makes all that it can. -/
def final (native : NativeFunctions) (stubs : Std.Usize) : Option (List (List (Option Nat)) × List (Option Nat) × Nat × Nat × Bool) := do
  let ((f, moved), n) ← get (FinalFunctions.number ⟨4#u32, true, true, stubs, 1#u32, true, some (.Shared 8#u64), true⟩ false native)
  return (table n, [f.ctors_id, f.tls_id, f.data_relocs_id, f.initializer.map (·.id), f.global_relocs_id, f.start_id].map (·.map (·.val)),
    f.weak_start.val, f.function_count.val, moved)

def adapted := do
  let n ← get (NativeFunctions.new (core.iter.traits.collect.IntoIteratorVec Std.Usize) chunks lengths 4#u32)
  let (stubs, n) ← get (NativeFunctions.prioritize second n ())
  final n stubs

def plain := do
  let n ← get (NativeFunctions.new (core.iter.traits.collect.IntoIteratorVec Std.Usize) chunks lengths 4#u32)
  final n 0#usize

def NumberThread := adapted
def NumberStart := adapted
def NumberRest := adapted
def NumberCount := adapted
def NumberFirst := adapted
def NumberFront := adapted
def NumberMoved := plain
def NumberNew := first
def NumberPlace := first

/-- The names in the order of the Rust's list. -/
def named : Option (List (Option Nat)) := do
  let e : Edges := ⟨1024#u64, 2000#u64, 2000#u64, 3000#u64, 3008#u64, 65536#u64, 65536#u64, 65535#u64⟩
  [.HeapBase, .HeapEnd, .DataEnd, .GlobalBase, .StackLow, .StackHigh, .DsoHandle, .FirstPageEnd, .RodataStart].mapM fun n => do
    return (← get (Edges.of e n)).map (·.val)
def EdgeName := named
def EdgeWrap := named

end WasmFunctionCases
