import WasmRuntime

/-! One observation for each way in which start-up code could go wrong. -/
open Aeneas Aeneas.Std Result bald_wasm_runtime
namespace WasmRuntimeCases

def shown (r : Result (core.result.Result (alloc.vec.Vec Std.U8) core.num.error.TryFromIntError)) : Option (List Nat) :=
  match r.match with
  | .ok (.Ok out) => some (out.val.map (·.val))
  | _ => none

/-- Data, then a block of 16 bytes at 64: a segment and 4 bytes of zeros. -/
def segments : Slice runtime.Segment := (Array.make 3#usize [⟨some 0#u32,32#u64,8#u32,false⟩,⟨some 1#u32,64#u64,12#u32,true⟩,
  ⟨none,76#u64,4#u32,true⟩]).to_slice

/-- Global 2 has the block, and global 3 an address in it. -/
def tls : runtime.Tls := ⟨64#u64,16#u64,2#u32,none,(Array.make 1#usize [(3#u32,4#u64)]).to_slice,
  (Array.make 1#usize [(8#u64,.BasePlus 1#u32 5#u64)]).to_slice⟩

def thread := shown (runtime.init_tls segments tls false)
def memory := shown (runtime.init_memory segments 16#u64 tls false (some 1#u32))
def functions := shown (do
  let out ← runtime.start (Array.make 2#usize [7#u32,300#u32]).to_slice
  ok (.Ok out))
def loaded := shown (runtime.apply_relocations (Array.make 1#usize [(3#u32,.BasePlus 1#u32 5#u64)]).to_slice
  (Array.make 1#usize [(8#u64,.GotPlus 2#u32 0#u64)]).to_slice (some 1#u32) false)
def cleared := shown (runtime.init_bss segments false (some 1#u32))

/-- The bytes around one place. -/
def around (code : Option (List Nat)) (first count : Nat) : Option (List Nat) := code.map fun l => (l.drop first).take count

def ThreadPointer := around thread 5 7
def ThreadClear := around thread 12 9
def ThreadTemplate := around thread 21 7
def ThreadStores := around thread 31 5
def StartParts := functions
def OnceLocals := around memory 0 3
def OnceClaim := around memory 22 4
def OnceBase := around memory 45 8
def OncePublish := around memory 85 4
def OnceWake := around memory 97 4
def OnceDrop := around memory 117 4
def LoadGlobal := around loaded 6 2
def LoadWidth := around loaded 8 5
def LoadClear := around cleared 1 5

end WasmRuntimeCases
