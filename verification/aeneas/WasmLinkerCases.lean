import WasmLinkerCode

/-! One observation for each way in which the calls of constructors could go wrong. -/
open Aeneas Aeneas.Std Result bald_wasm_linker_code
namespace WasmLinkerCases

/-- Function 3 has two results, function 200 none. -/
def calls : Slice (Std.U32 × Std.Usize) := (Array.make 2#usize [(3#u32,2#usize),(200#u32,0#usize)]).to_slice

def written : Option (List Nat) :=
  match (call_constructors calls).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def commandBytes (before : Option Std.U32) (parameters target : Std.U32) (after : Option Std.U32) : Option (List Nat) :=
  match (command before parameters target after).match with
  | .ok out => some (out.val.map (·.val))
  | _ => none

def CommandLocal := commandBytes none 2#u32 9#u32 none
def CommandTarget := commandBytes none 0#u32 4294967295#u32 none
def CommandDispatch := commandBytes (some 128#u32) 0#u32 1#u32 (some 255#u32)

def NoLocals := written
def FirstCalled := written
def CallOpcode := written
def EachDropped := written
def EndOfBody := written

/-- File 1 lists symbols 0 and 1, and file 2 symbols 2 and 3. Symbol 1 has no function. -/
def files : Slice (Std.Usize × Slice (Std.U32 × Std.Usize)) := (Array.make 2#usize [
  (1#usize,(Array.make 2#usize [(9#u32,0#usize),(5#u32,1#usize)]).to_slice),
  (2#usize,(Array.make 2#usize [(9#u32,2#usize),(5#u32,3#usize)]).to_slice)]).to_slice

def answer (r : Std.Usize × Std.Usize) : Result (core.result.Result (Option (Std.Usize × Std.Usize)) Unit) :=
  ok (.Ok (if r.2 = 1#usize then none else some r))

def found : Option (List (Nat × Nat × Nat)) :=
  match (constructors (core.iter.traits.iterator.IteratorSliceIter _)
      ⟨⟨⟨fun _ => answer⟩,fun _ r => do let a ← answer r; ok (a,())⟩,fun _ => answer⟩ ⟨files,0⟩ ()).match with
  | .ok (.Ok out) => some (out.val.map fun c => (c.1.val,c.2.1.val,c.2.2.val))
  | _ => none

def ByPriority := found
def EachListed := found
def OwnPriority := found
def OwnFile := found

def numbered : Option (List (Nat × Nat)) :=
  match (bald_wasm_linker_code.calls ⟨⟨⟨fun _ r => ok (.Ok (7#u32,r.2))⟩,fun _ r => ok (.Ok (7#u32,r.2),())⟩,fun _ r => ok (.Ok (7#u32,r.2))⟩
      (Array.make 2#usize [(1#u32,0#usize,3#usize),(2#u32,0#usize,4#usize)]).to_slice (E := Unit) ()).match with
  | .ok (.Ok out) => some (out.val.map fun c => (c.1.val,c.2.val))
  | _ => none

def EachCall := numbered

def body (n : Std.U8) : Option (alloc.vec.Vec Std.U8) := some (alloc.slice.Slice.into_vec (Array.make 1#usize [n]).to_slice)

def bodies : Option (List Nat × List Nat) :=
  match (Bodies.parts ⟨body 1#u8,body 2#u8,1#usize,body 3#u8,body 4#u8,body 5#u8,body 6#u8⟩).match with
  | .ok (u,v) => some (u.val.map (·.val),v.val.map (·.val))
  | _ => none

def FirstBodies := bodies
def LaterBodies := bodies
def EachTrap := bodies

/-- Three exports, two of them of one command. -/
def wrapped : Option (List (Nat × List Nat) × List (Nat × Nat)) :=
  let wrap (_ : Unit) (r : Std.Usize × Std.Usize) : Result (core.result.Result (Std.U32 × alloc.vec.Vec Std.U8) Unit) :=
    ok (.Ok (7#u32,alloc.slice.Slice.into_vec (Array.make 1#usize [if r.1 = 1#usize then 1#u8 else 2#u8]).to_slice))
  match (wrappers ⟨⟨⟨wrap⟩,fun u r => do let w ← wrap u r; ok (w,())⟩,wrap⟩
      (Array.make 3#usize [(1#usize,0#usize),(2#usize,0#usize),(1#usize,0#usize)]).to_slice 5#u32 ()).match with
  | .ok (.Ok (fs,ns)) => some (fs.val.map fun w => (w.1.val,w.2.val.map (·.val)),List.map (fun x : (Std.Usize × Std.Usize) × Std.U32 => (x.1.1.val,x.2.val)) ns)
  | _ => none

def WrapOnce := wrapped
def WrapNumber := wrapped

end WasmLinkerCases
