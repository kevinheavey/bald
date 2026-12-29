import WasmLinkerCode
import WasmSections
import WasmLinkBegins

/-! The bodies of functions that Bald writes itself. The Lean linker's reader of
instructions gives back exactly what was asked for. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code LinkBytes
open CoreLink (Codec putAll)
open WasmLink.Meaning
namespace WasmLinkerBodies

private theorem uint_same : @bald_wasm_linker_code.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

/-- The bytes of some instructions. -/
def codes (os : List Op) : ByteArray := (os.flatMap Op.code).toByteArray

theorem codes_append (os ps : List Op) : codes (os++ps) = codes os++codes ps := by simp [codes,List.toByteArray_append]

theorem Puts.then {out : Buffer} {os ps : List Op} {r : Result Buffer} {f : Buffer → Result Buffer}
    (h : Puts out (codes os) r) (k : ∀ w : Buffer, Puts w (codes ps) (f w)) : Puts out (codes (os++ps)) (Std.bind r f) :=
  codes_append os ps ▸ h.bind k

/-- An opcode and a number. -/
theorem indexed {out : Buffer} {opcode : Std.U8} {n : Std.U32} {o : Op} (code : o.code = raw opcode::numberBytes n.val) :
    Puts out (codes [o]) (Std.bind (alloc.vec.Vec.push out opcode) fun w => bald_wasm_linker_code.bald_wasm_binary.binary.uint w n) := by
  have := (Puts.push out opcode).bind fun w => WasmBytes.uint_put w n
  rw [← uint_same] at this
  refine Puts.as (cast (congrArg (Puts out · _) ?_) this) rfl
  apply ByteArray.ext
  apply Array.ext'
  simp [codes,code,numberBytes,CoreLink.single,Codec.u32,Codec.unsigned]

theorem call_put (out : Buffer) (n : Std.U32) : Puts out (codes [.call n.val]) (call out n) := indexed rfl

private theorem step (a hi : Std.Usize) (lt : a.val < hi.val) :
    ∃ n : Std.Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,hi⟩ = ok (some a,⟨n,hi⟩) ∧ n.val = a.val + 1 := by
  have small : a.val < UScalar.max .Usize := by
    have := UScalar.hmax hi
    rw [UScalar.max]
    omega
  refine ⟨UScalar.ofNatCore (ty := .Usize) (a.val + 1) (by have := hi.bv.isLt; exact Nat.lt_of_le_of_lt lt this),?_,rfl⟩
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,
    core.iter.range.UScalarStep.forward_checked,lt,small]

private theorem stop (lo hi : Std.Usize) (h : ¬ lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

/-- One `drop` for each result. -/
theorem drops_put (hi : Std.Usize) : ∀ (n : Nat) (lo : Std.Usize) (out : Buffer), hi.val - lo.val = n →
    Puts out (codes (List.replicate n .drop)) (call_and_drop_loop ⟨lo,hi⟩ out)
  | 0, lo, out, left => by
    refine Puts.as (Puts.done out) ?_
    rw [call_and_drop_loop,loop.eq_def]
    simp only [call_and_drop_loop.body,stop lo hi (by omega),bind_ok,uncurry]
  | n+1, lo, out, left => by
    obtain ⟨next,run,value⟩ := step lo hi (by omega)
    refine Puts.as (Puts.then (os := [.drop]) (Puts.push out 26#u8) fun w => drops_put hi n next w (by omega)) ?_
    rw [call_and_drop_loop,loop.eq_def]
    simp only [call_and_drop_loop.body,run,bind_ok,uncurry]
    refine (WasmSections.assoc _ _ _).trans ?_
    simp only [bind_ok]
    rfl

theorem call_and_drop_put (out : Buffer) (n : Std.U32) (results : Std.Usize) :
    Puts out (codes (callOps n.val results.val)) (call_and_drop out n results) :=
  Puts.then (os := [.call n.val]) (call_put out n) fun w => drops_put results results.val 0#usize w (by simp)

/-- A loop that writes the code of one row after the other. -/
theorem loop_put {I T : Type} (it : core.iter.traits.iterator.Iterator I T) (body : I → Buffer → Result (ControlFlow (I × Buffer) Buffer))
    (write : T → Buffer → Result Buffer) (ops : T → List Op)
    (stop : ∀ i j w, it.next i = ok (none,j) → body i w = ok (done w))
    (next : ∀ i j x w, it.next i = ok (some x,j) → body i w = Std.bind (write x w) fun w => ok (cont (j,w)))
    (puts : ∀ x w, Puts w (codes (ops x)) (write x w)) {xs : List T} {i : I} (run : it.Yields i xs) (out : Buffer) :
    Puts out (codes (xs.flatMap ops)) (loop (fun (i,w) => body i w) (i,out)) := by
  have same : codes (xs.flatMap ops) = putAll (fun x => codes (ops x)) xs := by
    clear run
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,codes_append,ih,CoreLink.putAll_cons]
  rw [same]
  exact WasmSections.rows_put it body write _ stop next xs (fun x _ w => puts x w) i run out

/-- What a function body starts with: no locals. -/
def start : Buffer := alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [0#u8] : Array Std.U8 1#usize))

/-- A body with its instructions written is read as these. -/
theorem whole {os : List Op} {r : Result Buffer} (puts : Puts start (codes os) r) (fits : ∀ o ∈ os, o.Fits)
    (room : (os.flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, Std.bind r (fun w => alloc.vec.Vec.push w 11#u8) = ok w ∧ (bytes w.val).toList = 0::(os.flatMap Op.code++[0x0b]) ∧
      ops? (bytes w.val).toList = some os := by
  have first : start.val = [0#u8] := Slice.from_val _ _
  have wrote := puts.bind fun w => Puts.push w 11#u8
  have code : bytes start.val++(codes os++CoreLink.single (raw 11#u8)) = (0::(os.flatMap Op.code++[0x0b])).toByteArray := by
    rw [first]
    apply ByteArray.ext
    apply Array.ext'
    simp [codes,bytes,CoreLink.single]
    constructor <;> rfl
  obtain ⟨w,run,read⟩ := wrote (by
    rw [first]
    simp only [codes,ByteArray.size_append,List.length_singleton,List.size_toByteArray]
    change _ + (_ + 1) ≤ _
    omega)
  have is : (bytes w.val).toList = 0::(os.flatMap Op.code++[0x0b]) := by rw [read,code,toList_data,List.toList_data_toByteArray]
  exact ⟨w,run,is,is ▸ ops_code fits⟩

/-! ### `__wasm_call_ctors` -/

/-- The calls and drops that are asked for. -/
def asked (calls : Slice (Std.U32 × Std.Usize)) : List Op := calls.val.flatMap fun c => callOps c.1.val c.2.val

/-- If the body of `__wasm_call_ctors` fits in memory, it reads as one call of each constructor
in the order given, followed by a `drop` for each of its results. -/
theorem call_constructors_reads (calls : Slice (Std.U32 × Std.Usize)) (room : ((asked calls).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, call_constructors calls = ok w ∧ ops? (bytes w.val).toList = some (asked calls) := by
  have run : (core.iter.traits.iterator.IteratorSliceIter (Std.U32 × Std.Usize)).Yields ⟨calls,0⟩ calls.val := by
    simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice calls 0
  have puts := loop_put _ call_constructors_loop.body (fun c w => call_and_drop w c.1 c.2) (fun c => callOps c.1.val c.2.val)
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [call_constructors_loop.body,h,bind_ok,uncurry])
    (fun i j x w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [call_constructors_loop.body,h,bind_ok,uncurry])
    (fun c w => call_and_drop_put w c.1 c.2) run start
  obtain ⟨w,ran,_,read⟩ := whole puts (fun o m => by
    obtain ⟨c,-,m⟩ := List.mem_flatMap.mp m
    exact callOps_fits c.1.hBounds o m) room
  refine ⟨w,?_,read⟩
  rw [← ran]
  simp only [call_constructors,lift,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rfl

#print axioms call_constructors_reads

/-- **`__wasm_call_ctors` is what the claim asks for**, if it is made of the bytes that `call_constructors` gives and each call is that of
the constructor in its place: its number, and how many results it has. -/
theorem call_constructors_made {l : Link} {im : Image} {out : WasmLink.Module} {n : Nat} {stub} {calls : Slice (Std.U32 × Std.Usize)} {w}
    (ran : call_constructors calls = ok w) (room : ((asked calls).flatMap Op.code).length + 2 ≤ Std.Usize.max)
    (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList)) (stubs : l.Stubs out im stub)
    (each : (l.running im.live im.has).map (l.construct im stub) = calls.val.map fun c => some (callOps c.1.val c.2.val)) :
    l.Made out im n "__wasm_call_ctors" := by
  obtain ⟨w',ran',read⟩ := call_constructors_reads calls room
  rw [ran] at ran'
  obtain rfl : w = w' := by simpa using ran'
  exact ⟨_,_,stub,there,read,stubs,l.construction_calls each⟩

#print axioms call_constructors_made

/-! ### Exported commands -/

/-- A call of a function that may be missing. -/
def maybe (f : Option Std.U32) : List Op := (f.map fun n => Op.call n.val).toList

private theorem maybe_put (f : Option Std.U32) (out : Buffer) :
    Puts out (codes (maybe f)) (match f with | none => ok out | some n => call out n) := by
  cases f with
  | none => exact Puts.done out
  | some n => exact call_put out n

/-- The code of a command that passes on its parameters. -/
def commandOps (before : Option Std.U32) (parameters target : Std.U32) (after : Option Std.U32) : List Op :=
  maybe before ++ (List.range parameters.val).map .localGet ++ [.call target.val] ++ maybe after

theorem command_reads (before : Option Std.U32) (parameters target : Std.U32) (after : Option Std.U32)
    (room : ((commandOps before parameters target after).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, command before parameters target after = ok w ∧ ops? (bytes w.val).toList = some (commandOps before parameters target after) := by
  obtain ⟨xs,run,values⟩ := WasmSections.range_yields 0#u32 parameters parameters.val rfl
  have values : xs.map (·.val) = List.range parameters.val := by rw [values,List.range_eq_range']; rfl
  have arguments (w : Buffer) : Puts w (codes ((List.range parameters.val).map .localGet)) (command_loop ⟨0#u32,parameters⟩ w) := by
    have := loop_put _ command_loop.body (fun p w => do
        let w ← alloc.vec.Vec.push w 32#u8
        bald_wasm_linker_code.bald_wasm_binary.binary.uint w p) (fun p => [.localGet p.val])
      (fun i j w h => by
        change core.iter.range.IteratorRange.next core.iter.range.StepU32 i = _ at h
        simp only [command_loop.body,h,bind_ok,uncurry])
      (fun i j x w h => by
        change core.iter.range.IteratorRange.next core.iter.range.StepU32 i = _ at h
        simp only [command_loop.body,h,bind_ok,uncurry]
        exact (WasmSections.assoc _ _ _).symm)
      (fun p w => indexed rfl) run w
    have same : (List.range parameters.val).map Op.localGet = xs.flatMap fun p => [.localGet p.val] := by
      rw [← values,List.map_map,List.map_eq_flatMap]
      rfl
    rw [same]
    exact this
  have puts := Puts.then (Puts.then (Puts.then (maybe_put before start) arguments) fun w => call_put w target) fun w => maybe_put after w
  have fits : ∀ o ∈ commandOps before parameters target after, o.Fits := by
    have optional : ∀ f, ∀ o ∈ maybe f, o.Fits := by
      intro f o m
      cases f with
      | none => cases m
      | some n => obtain rfl := List.mem_singleton.mp m; exact n.hBounds
    intro o m
    simp only [commandOps,List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · exact optional _ o m
    · obtain ⟨i,inside,rfl⟩ := List.mem_map.mp m
      exact Nat.lt_trans (List.mem_range.mp inside) parameters.hBounds
    · obtain rfl := List.mem_singleton.mp m; exact target.hBounds
    · exact optional _ o m
  obtain ⟨w,ran,_,read⟩ := whole puts fits room
  refine ⟨w,?_,read⟩
  rw [← ran]
  cases before <;> cases after <;> simp [command,lift,start]

#print axioms command_reads

/-- **An exported command is what the claim asks for**, if it is made of the bytes that `command` gives, and gets the numbers of
`__wasm_call_ctors`, of the function and of the destructors, and as many parameters as the function has. -/
theorem command_made {l : Link} {im : Image} {t : Thing} {type : WasmLink.FuncType} {before after : Option Std.U32} {parameters target : Std.U32} {w}
    (ran : command before parameters target after = ok w)
    (room : ((commandOps before parameters target after).flatMap Op.code).length + 2 ≤ Std.Usize.max)
    (arity : parameters.val = type.params.length)
    (constructs : match before with | some c => im.at (.made "__wasm_call_ctors") = some c.val | none => l.running im.live im.has = [])
    (there : im.at t = some target.val)
    (ends : l.destructors.map im.at = after.map fun c => some c.val) :
    ∃ code, ops? (bytes w.val).toList = some code ∧ l.IsCommand im t type code := by
  obtain ⟨w',ran',read⟩ := command_reads before parameters target after room
  rw [ran] at ran'
  obtain rfl : w = w' := by simpa using ran'
  refine ⟨_,read,?_⟩
  have := Link.isCommand (l := l) (im := im) (t := t) (type := type) (before := before.map (·.val)) (after := after.map (·.val)) (n := target.val)
    (by cases before <;> exact constructs) there (by rw [ends,Option.map_map]; rfl)
  simpa only [commandOps,maybe,arity,Option.map_map,Function.comp_def] using this

#print axioms command_made

end WasmLinkerBodies
