import WasmLinkerCode
import WasmSections
import WasmLinkBegins

/-! The bodies of functions that Bald writes itself. The Lean linker's reader of
instructions gives back exactly the calls that were asked for. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_linker_code LinkBytes
open CoreLink (Codec putAll)
open WasmLink.Meaning
namespace WasmLinkerBodies

private theorem uint_same : @bald_wasm_linker_code.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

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
    Puts out (List.replicate n 0x1a).toByteArray (call_and_drop_loop ⟨lo,hi⟩ out)
  | 0, lo, out, left => by
    refine Puts.as (by simpa using Puts.done out) ?_
    rw [call_and_drop_loop,loop.eq_def]
    simp only [call_and_drop_loop.body,stop lo hi (by omega),bind_ok,uncurry]
  | n+1, lo, out, left => by
    obtain ⟨next,run,value⟩ := step lo hi (by omega)
    have := (Puts.push out 26#u8).bind fun w => drops_put hi n next w (by omega)
    have e : (List.replicate (n+1) (0x1a : UInt8)).toByteArray = CoreLink.single (raw 26#u8)++(List.replicate n 0x1a).toByteArray := by
      rw [List.replicate_succ,← List.singleton_append,List.toByteArray_append]
      rfl
    rw [e]
    refine this.as ?_
    rw [call_and_drop_loop,loop.eq_def]
    simp only [call_and_drop_loop.body,run,bind_ok,uncurry]
    refine (WasmSections.assoc _ _ _).trans ?_
    simp only [bind_ok]
    rfl

theorem call_put (out : Buffer) (n : Std.U32) (results : Std.Usize) :
    Puts out (callBytes n.val results.val).toByteArray (call_and_drop out n results) := by
  have number := fun w => WasmBytes.uint_put w n
  rw [← uint_same] at number
  have := (Puts.push out 16#u8).bind fun w => (number w).bind fun v => drops_put results results.val 0#usize v (by simp)
  have e : (callBytes n.val results.val).toByteArray = CoreLink.single (raw 16#u8)++(Codec.u32.put n.val++(List.replicate results.val 0x1a).toByteArray) := by
    apply ByteArray.ext
    apply Array.ext'
    simp [callBytes,numberBytes,CoreLink.single,Codec.u32,Codec.unsigned]
    rfl
  rw [e]
  exact this

/-- The calls as numbers. -/
def asked (calls : Slice (Std.U32 × Std.Usize)) : List (Nat × Nat) := calls.val.map fun c => (c.1.val,c.2.val)

theorem calls_put (calls : Slice (Std.U32 × Std.Usize)) (i) (run : (core.iter.traits.iterator.IteratorSliceIter _).Yields i calls.val) (out : Buffer) :
    Puts out (putAll (fun c : Std.U32 × Std.Usize => (callBytes c.1.val c.2.val).toByteArray) calls.val) (call_constructors_loop i out) :=
  WasmSections.rows_put _ call_constructors_loop.body (fun c w => call_and_drop w c.1 c.2) _
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [call_constructors_loop.body,h,bind_ok,uncurry])
    (fun i j x w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [call_constructors_loop.body,h,bind_ok,uncurry])
    _ (fun c _ w => call_put w c.1 c.2) i run out

/-- The bytes of a body that makes some calls. -/
def body (calls : List (Nat × Nat)) : Bytes := 0::((calls.flatMap fun c => callBytes c.1 c.2)++[0x0b])

/-- If the body of `__wasm_call_ctors` fits in memory, it reads as one call of each constructor
in the order given, followed by a `drop` for each of its results. -/
theorem call_constructors_reads (calls : Slice (Std.U32 × Std.Usize)) (room : (body (asked calls)).length ≤ Std.Usize.max) :
    ∃ w, call_constructors calls = ok w ∧
      ops? (bytes w.val).toList = some ((asked calls).flatMap fun c => callOps c.1 c.2) := by
  have start : (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [0#u8] : Array Std.U8 1#usize))).val = [0#u8] := Slice.from_val _ _
  have wrote := (calls_put calls ⟨calls,0⟩ (by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice calls 0)
    (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [0#u8] : Array Std.U8 1#usize)))).bind fun w => Puts.push w 11#u8
  have code : bytes [0#u8]++(putAll (fun c : Std.U32 × Std.Usize => (callBytes c.1.val c.2.val).toByteArray) calls.val++CoreLink.single (raw 11#u8)) =
      (body (asked calls)).toByteArray := by
    have all : ∀ l : List (Std.U32 × Std.Usize), putAll (fun c : Std.U32 × Std.Usize => (callBytes c.1.val c.2.val).toByteArray) l =
        ((l.map fun c => (c.1.val,c.2.val)).flatMap fun c => callBytes c.1 c.2).toByteArray := fun l => by
      induction l with
      | nil => rfl
      | cons c l ih => simp only [CoreLink.putAll_cons,ih,List.map_cons,List.flatMap_cons,List.toByteArray_append]
    rw [all]
    apply ByteArray.ext
    apply Array.ext'
    simp [body,asked,bytes,CoreLink.single]
    constructor <;> rfl
  obtain ⟨w,run,read⟩ := wrote (by
    have := congrArg ByteArray.size code
    simp only [ByteArray.size_append,bytes_size,List.length_singleton,List.size_toByteArray] at this
    rw [start,ByteArray.size_append,List.length_singleton]
    omega)
  refine ⟨w,?_,?_⟩
  · rw [← run]
    simp only [call_constructors,lift,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [read,start,code,toList_data,List.toList_data_toByteArray]
  exact ops_calls fun c m => by
    simp only [asked,List.mem_map] at m
    obtain ⟨d,-,rfl⟩ := m
    exact d.1.hBounds

#print axioms call_constructors_reads

/-- **`__wasm_call_ctors` is what the claim asks for**, if it is made of the bytes that `call_constructors` gives and each call is that of
the constructor in its place: its number, and how many results it has. -/
theorem call_constructors_made {l : Link} {im : Image} {out : WasmLink.Module} {n : Nat} {stub} {calls : Slice (Std.U32 × Std.Usize)} {w}
    (ran : call_constructors calls = ok w) (room : (body (asked calls)).length ≤ Std.Usize.max)
    (there : functionAt out n = some (⟨[],[]⟩,(bytes w.val).toList)) (stubs : l.Stubs out im stub)
    (each : (l.running im.live).map (l.construct im stub) = (asked calls).map fun c => some (callOps c.1 c.2)) :
    l.Made out im n "__wasm_call_ctors" := by
  obtain ⟨w',ran',read⟩ := call_constructors_reads calls room
  rw [ran] at ran'
  obtain rfl : w = w' := by simpa using ran'
  exact ⟨_,_,stub,there,read,stubs,l.construction_calls each⟩

#print axioms call_constructors_made

end WasmLinkerBodies
