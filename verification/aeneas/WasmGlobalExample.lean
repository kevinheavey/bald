import WasmGlobalMade
import WasmExportCases
import WasmLinkStartedExample

/-! The linker's own globals in a program with 64-bit addresses, for which the assumptions about them hold together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections
open WasmLink.Meaning (Link Image)
namespace WasmGlobalExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a shift.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)

def nothing : Input := by any

/-- Nothing that this example reaches calls these. -/
instance : Calls Unit := by constructor <;> (intros; exact fail .panic)

def vec {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : alloc.vec.Vec α := ⟨.from l h⟩

/-- The stack pointer, and what an allocator of threads reads. -/
def own : List (bald_wasm_options.SyntheticGlobal × Bool) := [(.StackPointer,true),(.TlsSize,false),(.TlsAlign,false),(.MemoryBase,false),(.TableBase,false)]

def input : Input := { nothing with
  synthetic_globals := vec own (by simp [own]; scalar_tac)
  stack_top := 66560#u64
  tls_base := 1024#u64
  tls_size := 24#u64
  tls_alignment := some 3#u32
  patcher := { nothing.patcher with opts := { nothing.patcher.opts with module := { nothing.patcher.opts.module with table_base := 1#u64 } } } }

/-- One global is imported. Addresses have 64 bits. -/
def addresses : exports.Addresses := ⟨1#u32,126#u8,true,1024#u64⟩

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem push_ (globals : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) (room : globals.val.length < 100) (address : Std.U64) (mutable : Bool) :
    ∃ w, exports.Addresses.push addresses globals address mutable = ok (.Ok (),w) ∧ w.val.length = globals.val.length+1 := by
  have size := WasmBytes.expression_put (.new Std.U8) (.Wide address) (by
    have := WasmExportRow.address_size (.Wide address)
    simp; scalar_tac)
  obtain ⟨init,wrote,_⟩ := size
  have wrote : bald_wasm_image_sections.bald_wasm_binary.binary.Pointer.expression (.Wide address) (.new Std.U8) = ok init := wrote
  simp [exports.Addresses.push,show addresses.memory64 = true from rfl,bald_wasm_image_sections.bald_wasm_binary.binary.Pointer.checked,wrote,lift,core.result.Result.Insts.CoreOpsTry.branch]
  first
  | have ht := Straight.shl (t := .U32) (core.convert.num.FromU32Bool.from mutable) 8#i32 (by decide)
    obtain ⟨w,pw,iw⟩ := pushes globals (core.convert.num.FromU32U8.from addresses.pointer_type ||| ⟨(core.convert.num.FromU32Bool.from mutable).bv <<< 8⟩,init) room
    exact ⟨w,by simp [ht,pw],by simp [iw]⟩
  | obtain ⟨w,pw,iw⟩ := pushes globals (core.convert.num.FromU32U8.from addresses.pointer_type |||
      Std.U32.wrapping_shl (core.convert.num.FromU32Bool.from mutable) (IScalar.hcast .U32 8#i32),init) room
    exact ⟨w,by simp [pw],by simp [iw]⟩

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

theorem made : ∃ gs, make_globals input addresses = ok (.Ok gs) ∧ gs.val.length = 5 := by
  have list : input.synthetic_globals.val = own := Slice.from_val _ _
  have next (i : Nat) (x) (h : own[i]? = some x) : core.slice.iter.IteratorSliceIter.next (⟨input.synthetic_globals.slice,i⟩ : core.slice.iter.Iter _) =
      ok (some x,⟨input.synthetic_globals.slice,i+1⟩) := by
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    have lt' : i < input.synthetic_globals.slice.val.length := by show i < input.synthetic_globals.val.length; rw [list]; exact lt
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dite_eq_left (show i < input.synthetic_globals.slice.len.val by simpa using lt')]
    have : input.synthetic_globals.slice.val[i]'lt' = x := by
      rw [← is]; exact List.getElem_of_eq list lt'
    show ok (some (input.synthetic_globals.slice.val[i]'lt'),_) = _
    rw [this]
  have stop : core.slice.iter.IteratorSliceIter.next (⟨input.synthetic_globals.slice,5⟩ : core.slice.iter.Iter _) = ok (none,⟨input.synthetic_globals.slice,5⟩) := by
    unfold core.slice.iter.IteratorSliceIter.next
    have : input.synthetic_globals.slice.val.length = 5 := by show input.synthetic_globals.val.length = 5; rw [list]; rfl
    rw [dite_eq_right (show ¬ 5 < input.synthetic_globals.slice.len.val by simp [this])]
  obtain ⟨a,pa,la⟩ := push_ (.new _) (by simp) 66560#u64 true
  obtain ⟨b,pb,lb⟩ := push_ a (by rw [la]; simp) 24#u64 false
  obtain ⟨c,pc,lc⟩ := push_ b (by rw [lb,la]; simp) 8#u64 false
  obtain ⟨d,pd,ld⟩ := push_ c (by rw [lc,lb,la]; simp) 0#u64 false
  obtain ⟨e,pe,le⟩ := push_ d (by rw [ld,lc,lb,la]; simp) 1#u64 false
  refine ⟨e,?_,by rw [le,ld,lc,lb,la]; simp⟩
  have pic : bald_wasm_options.Options.pic input.patcher.opts = ok false := by
    show bald_wasm_output_kind.OutputKind.pic .Executable = ok false
    simp [bald_wasm_output_kind.OutputKind.pic,bald_wasm_output_kind.OutputKind.shared,bald_wasm_output_kind.OutputKind.Insts.CoreCmpPartialEqOutputKind.eq,
      Discriminant.read_discriminant,bald_wasm_output_kind.OutputKind.read_discriminant]
  have shared : bald_wasm_options.Options.shared_memory input.patcher.opts = ok false := by
    show bald_wasm_output_kind.Threading.Insts.CoreCmpPartialEqThreading.eq .Single .SharedMemory = ok false
    simp [bald_wasm_output_kind.Threading.Insts.CoreCmpPartialEqThreading.eq,Discriminant.read_discriminant,bald_wasm_output_kind.Threading.read_discriminant]
  have align : (core.option.Option.map_or globals.Initial.of.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64 (some 3#u32) 0#u64 () : Result Std.U64) = ok 8#u64 := by
    simp [core.option.Option.map_or,globals.Initial.of.closure.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once,lift]
    first
    | obtain ⟨x,run,is⟩ := Straight.result (U64.ShiftLeft_spec 1#u64 3#u32 (by decide))
      rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (is.1.trans (by simp [U64.size,U64.numBits])))
    | decide +kernel
  let first : globals.Initial := ⟨66560#u64,1#u64,1024#u64,24#u64,some 3#u32,false,false⟩
  have own_ : globals.own input.synthetic_globals.slice first addresses (.new _) = ok (.Ok (),e) := by
    unfold globals.own globals.own_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine go (y := ((⟨input.synthetic_globals.slice,1⟩ : core.slice.iter.Iter _),a)) ?_ (go (y := ((⟨input.synthetic_globals.slice,2⟩ : core.slice.iter.Iter _),b)) ?_
      (go (y := ((⟨input.synthetic_globals.slice,3⟩ : core.slice.iter.Iter _),c)) ?_ (go (y := ((⟨input.synthetic_globals.slice,4⟩ : core.slice.iter.Iter _),d)) ?_
        (go (y := ((⟨input.synthetic_globals.slice,5⟩ : core.slice.iter.Iter _),e)) ?_ (fin ?_)))))
    · simp only [globals.own_loop.body,next 0 _ rfl,bind_ok,uncurry,globals.Initial.of,first,pa,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [globals.own_loop.body,next 1 _ rfl,bind_ok,uncurry,globals.Initial.of,first,pb,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [globals.own_loop.body,next 2 _ rfl,bind_ok,uncurry,globals.Initial.of,first,align,pc,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [globals.own_loop.body,next 3 _ rfl,bind_ok,uncurry,globals.Initial.of,first,pd,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [globals.own_loop.body,next 4 _ rfl,bind_ok,uncurry,globals.Initial.of,first,pe,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [globals.own_loop.body,stop,bind_ok,uncurry]
  have empty : core.slice.iter.IteratorSliceIter.next (⟨Slice.new _,0⟩ : core.slice.iter.Iter (Std.Usize × Std.Usize)) = ok (none,⟨Slice.new _,0⟩) := rfl
  have live : globals.live input.live_globals input.code_offsets input.patcher e = ok (.Ok (),e) := by
    unfold globals.live globals.live_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine fin ?_
    simp only [globals.live_loop.body,show input.live_globals = Slice.new _ from rfl,empty,bind_ok,uncurry]
  have rest : globals.addresses input.own_addresses addresses input.patcher e = ok (.Ok (),e) := by
    unfold globals.addresses globals.addresses_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine fin ?_
    simp only [globals.addresses_loop.body,show input.own_addresses = Slice.new _ from rfl,empty,bind_ok,uncurry]
  unfold make_globals
  simp only [pic,shared,bind_ok,Bool.false_eq_true,ite_false,bald_wasm_options.Options.startup_tls_base]
  have own_ : globals.own input.synthetic_globals.deref ⟨input.stack_top,input.patcher.opts.module.table_base,input.tls_base,input.tls_size,input.tls_alignment,false,false⟩
      addresses (.new _) = ok (.Ok (),e) := own_
  simp only [own_,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,live,rest]

/-! ## The link -/

def link : Link where
  options := {wide := true}
  files := #[]
  listed := []
  direct := []
  groups := {}
  chosen := {}

def image : Image where
  tableBase := 1
  threadBase := 1024
  threadSize := 24
  threadAlign := 8
  stackTop := some 66560

/-- A module with these globals behind an imported one. -/
def output (gs : List (Std.U32 × alloc.vec.Vec Std.U8)) : WasmLink.Module where
  imports := #[⟨"env","counter",.global ⟨.i64,true⟩⟩]
  memories := #[⟨2,none,false,true,none⟩]
  globals := WasmTail.moduleGlobals gs

theorem around (gs : List (Std.U32 × alloc.vec.Vec Std.U8)) (few : gs.length = 5) : WasmExportClaim.Around (output gs) addresses gs where
  globals := rfl
  imported := by simp [WasmLink.Meaning.importsOf,output,WasmLink.Meaning.isGlobal]; rfl
  wide := by simp [WasmLink.Meaning.wideMemory,WasmLink.Meaning.memory?,output]; rfl
  pointer := rfl
  few := by rw [few]; decide +kernel

theorem size (gs) : WasmLink.Meaning.memorySize (output gs) = 131072 := by
  have : WasmLink.Meaning.isMovable (output gs) = false := by simp [WasmLink.Meaning.isMovable,WasmLink.Meaning.importsOf,output,WasmLink.Meaning.isGlobal]
  unfold WasmLink.Meaning.memorySize
  rw [this]
  simp [WasmLink.Meaning.memory?,output]

/-- **Bald's own globals are what the claim asks for.** -/
theorem whole : ∃ gs, make_globals input addresses = ok (.Ok gs) ∧ link.Made (output gs.val) image 1 "__stack_pointer" ∧ link.Made (output gs.val) image 2 "__tls_size" ∧
    link.Made (output gs.val) image 3 "__tls_align" ∧ link.Made (output gs.val) image 4 "__memory_base" ∧ link.Made (output gs.val) image 5 "__table_base" := by
  obtain ⟨gs,run,few⟩ := made
  obtain ⟨i,from_,starts⟩ := WasmGlobalMade.own_starts run (m := output gs.val) (more := []) (by simpa using around gs.val few)
  have list : input.synthetic_globals.val = own := Slice.from_val _ _
  have at_ (k : Nat) (g asked) (h : own[k]? = some (g,asked)) := starts k g asked (by rw [list]; exact h)
  refine ⟨gs,run,?_,?_,?_,?_,?_⟩
  · exact WasmGlobalMade.made_ok from_ (at_ 0 .StackPointer true rfl) (by simp) rfl (by decide +kernel) (by decide +kernel) (by rw [size]; decide +kernel)
  · exact WasmGlobalMade.made_ok from_ (at_ 1 .TlsSize false rfl) (by simp) rfl
  · exact WasmGlobalMade.made_ok from_ (at_ 2 .TlsAlign false rfl) (by simp) rfl
  · exact WasmGlobalMade.made_ok from_ (at_ 3 .MemoryBase false rfl) (by simp)
  · exact WasmGlobalMade.made_ok from_ (at_ 4 .TableBase false rfl) (by simp) rfl

/-- **The base of the thread-locals in shared memory**, which code sets in every thread. -/
theorem base : ({link with options := {shared := true}} : Link).Made WasmLink.Meaning.StartedExample.out {image with threadBase := 1032,threadSize := 8} 0 "__tls_base" :=
  WasmGlobalMade.base_shared (i := ⟨66560#u64,1#u64,1032#u64,8#u64,some 3#u32,false,true⟩) ⟨_,rfl,by decide +kernel,by decide +kernel⟩ rfl (.inr (by decide +kernel))

#print axioms whole
#print axioms base
end WasmGlobalExample
