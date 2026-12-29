import WasmRuntime
import WasmLinkerBodies
import WasmLinkPrepareRun

/-! The start-up code that Bald writes, as instructions. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_runtime LinkBytes
open WasmLink.Meaning WasmLinkerBodies
namespace WasmRuntimeCode

abbrev Failure := core.num.error.TryFromIntError
abbrev Checked (α : Type) := core.result.Result α Failure

private theorem uint_same : @bald_wasm_runtime.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl
private theorem sint_same : @bald_wasm_runtime.bald_wasm_binary.binary.sint = @_root_.bald_wasm_binary.binary.sint := rfl
private theorem sleb_same : @bald_wasm_runtime.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

/-! ### Steps of a writer -/

/-- With room, a step succeeds and appends the instructions. What it returns is `form` of the new buffer:
the buffer alone, one with a success, or a loop's next state. -/
def Does {β : Type} (out : Buffer) (os : List Op) (form : Buffer → β) (r : Result β) : Prop :=
  out.val.length + (codes os).size ≤ Std.Usize.max → ∃ w, r = ok (form w) ∧ bytes w.val = bytes out.val ++ codes os

/-- A step that can fail, which it does not. -/
abbrev Tells (out : Buffer) (os : List Op) (r : Result (Checked Unit × Buffer)) : Prop := Does out os (fun w => (.Ok (),w)) r

theorem Does.as {β : Type} {out : Buffer} {os : List Op} {form : Buffer → β} {r q} (h : Does out os form r) (e : q = r) : Does out os form q := e ▸ h

theorem Does.of {out : Buffer} {os : List Op} {r : Result Buffer} (h : Puts out (codes os) r) : Does out os id r := h

theorem Does.done {β : Type} (out : Buffer) (form : Buffer → β) : Does out [] form (ok (form out)) := fun _ => ⟨out,rfl,by simp [codes]⟩

theorem Does.bind {α β : Type} {out : Buffer} {os ps : List Op} {form : Buffer → α} {next : Buffer → β} {r : Result α} {f : α → Result β}
    (h : Does out os form r) (k : ∀ w : Buffer, Does w ps next (f (form w))) : Does out (os++ps) next (Std.bind r f) := by
  intro room
  rw [codes_append,ByteArray.size_append] at room
  obtain ⟨w,run,wrote⟩ := h (by omega)
  obtain ⟨z,more,rest⟩ := k w (by have := grown wrote; omega)
  exact ⟨z,by rw [run]; simpa using more,by rw [rest,wrote,codes_append,ByteArray.append_assoc]⟩

/-- The last step, if what it writes is all. -/
theorem Does.last {α β : Type} {out : Buffer} {os : List Op} {form : Buffer → α} {next : Buffer → β} {r : Result α} {f : α → Result β}
    (h : Does out os form r) (k : ∀ w : Buffer, f (form w) = ok (next w)) : Does out os next (Std.bind r f) := by
  have := h.bind (ps := []) (next := next) (f := f) fun w => (Does.done w next).as (k w)
  rwa [List.append_nil] at this

/-- A loop with a step for each row. -/
theorem Does.loop {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {body : I → Buffer → Result (ControlFlow (I × Buffer) (Checked Unit × Buffer))}
    {ops : T → List Op} (stop : ∀ i j w, it.next i = ok (none,j) → body i w = ok (ControlFlow.done (.Ok (),w))) {xs : List T}
    (row : ∀ x ∈ xs, ∀ i j w, it.next i = ok (some x,j) → Does w (ops x) (fun w => ControlFlow.cont (j,w)) (body i w))
    {i : I} (run : it.Yields i xs) (out : Buffer) :
    Tells out (xs.flatMap ops) (Std.loop (fun (i,w) => body i w) (i,out)) := by
  induction xs generalizing i out with
  | nil =>
    cases run with | nil step =>
    refine (Does.done out _).as ?_
    rw [loop.eq_def]
    simp only [stop _ _ _ step,bind_ok]
  | cons x xs ih =>
    cases run with | @cons _ j _ _ step rest =>
    rw [List.flatMap_cons,loop.eq_def]
    exact (row x List.mem_cons_self _ _ out step).bind fun w => ih (fun y m => row y (List.mem_cons_of_mem _ m)) rest w

/-! ### Single instructions -/

theorem extend_put {n : Std.Usize} (out : Buffer) (a : Std.Array Std.U8 n) :
    Puts out (bytes a.val) (alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 n) out a) := by
  intro room
  rw [bytes_size] at room
  have cap : (out.val ++ a.val).length ≤ Std.Usize.max := by simpa using room
  rw [alloc.vec.Vec.extend_array _ _ cap]
  exact ⟨_,rfl,by simp⟩

/-- An address fits in the memory's address type. -/
def Fits (wide : Bool) (v : Std.U64) : Prop := wide = true ∨ v.val < 2^32

theorem Fits.op {wide v} (h : Fits wide v) : (Op.const wide v.val).Fits := by
  cases wide with
  | true => exact v.hBounds
  | false => rcases h with h | h; cases h; exact h

theorem const_code {out : Buffer} {opcode : Std.U8} {wide : Bool} {n : Nat} {v : Std.I64}
    (code : raw opcode = if wide then 0x42 else 0x41) (value : v.val = signedOf wide n) :
    Puts out (codes [.const wide n]) (Std.bind (alloc.vec.Vec.push out opcode) fun w => bald_wasm_runtime.bald_binary_write.write_sleb128 w v) := by
  have := (Puts.push out opcode).bind fun w => LebPut.write_sleb128_put w v
  rw [← sleb_same] at this
  refine Puts.as (cast (congrArg (Puts out · _) ?_) this) rfl
  apply ByteArray.ext
  apply Array.ext'
  simp [codes,Op.code,signedBytes,CoreLink.single,code,value]

theorem signed32 (n : Std.U32) : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 n)).val = signedOf false n.val := by
  have small : n.val < 2^32 := n.hBounds
  have same : (core.convert.num.FromI64I32.from (UScalar.hcast .I32 n)).val = (UScalar.hcast .I32 n).val := BitVec.toInt_signExtend_of_le (by decide)
  rw [same,UScalar.hcast_val_eq]
  simp only [signedOf,Bool.false_eq_true,ite_false]
  change (n.val : Int).bmod (2^32) = _
  rw [Int.bmod_def]
  split <;> split <;> omega

theorem signed64 (n : Std.U64) : (UScalar.hcast .I64 n).val = signedOf true n.val := by
  have small : n.val < 2^64 := n.hBounds
  rw [UScalar.hcast_val_eq]
  simp only [signedOf,ite_true]
  change (n.val : Int).bmod (2^64) = _
  rw [Int.bmod_def]
  split <;> split <;> omega

theorem i32_put (out : Buffer) (n : Std.U32) : Puts out (codes [.const false n.val]) (runtime.i32 out n) := by
  refine (const_code (opcode := 65#u8) (by decide) (signed32 n)).as ?_
  simp only [runtime.i32,lift,bind_ok,bald_wasm_runtime.bald_wasm_binary.binary.sint]

/-- An address that fits has an instruction. -/
theorem pointer_code {v : Std.U64} {wide : Bool} (fits : Fits wide v) :
    ∃ p, bald_wasm_runtime.bald_wasm_binary.binary.Pointer.checked v wide = ok (.Ok p) ∧
      ∀ out, Puts out (codes [.const wide v.val]) (bald_wasm_runtime.bald_wasm_binary.binary.Pointer.instruction p out) := by
  cases wide with
  | true =>
    refine ⟨.Wide v,rfl,fun out => (const_code (opcode := 66#u8) (by decide) (signed64 v)).as ?_⟩
    simp only [bald_wasm_runtime.bald_wasm_binary.binary.Pointer.instruction,lift,bind_ok,uncurry]
  | false =>
    have small : v.val < 2^32 := by rcases fits with h | h; cases h; exact h
    obtain ⟨r,conv,fit,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
    obtain ⟨n,rfl,value⟩ := fit (by scalar_tac)
    have value : n.val = v.val := value
    refine ⟨.Narrow n,?_,fun out => value ▸ (const_code (opcode := 65#u8) (by decide) (signed32 n)).as ?_⟩
    · simp only [bald_wasm_runtime.bald_wasm_binary.binary.Pointer.checked,Bool.false_eq_true,ite_false,conv,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [bald_wasm_runtime.bald_wasm_binary.binary.Pointer.instruction,lift,bind_ok,uncurry]

theorem ptr_tells {out : Buffer} {v : Std.U64} {wide : Bool} (fits : Fits wide v) : Tells out [.const wide v.val] (runtime.ptr out v wide) := by
  obtain ⟨p,run,code⟩ := pointer_code fits
  simp only [runtime.ptr,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  exact (Does.of (code out)).last fun _ => rfl

theorem number_put {out : Buffer} {opcode : Std.U8} {n : Std.U32} {o : Op} (code : o.code = raw opcode::numberBytes n.val) :
    Puts out (codes [o]) (Std.bind (alloc.vec.Vec.push out opcode) fun w => bald_wasm_runtime.bald_wasm_binary.binary.uint w n) :=
  indexed code

/-- The addition for addresses. -/
theorem add_put (out : Buffer) (wide : Bool) :
    Puts out (codes [.add wide]) (Std.bind (if wide then ok 124#u8 else ok 106#u8) fun i => alloc.vec.Vec.push out i) := by
  cases wide
  · exact Puts.as (s := codes [.add false]) (Puts.push out 106#u8) (by simp)
  · exact Puts.as (s := codes [.add true]) (Puts.push out 124#u8) (by simp)

/-- `memory.init` of a whole segment. -/
theorem copy_put (out : Buffer) (index size : Std.U32) :
    Puts out (codes [.const false 0,.const false size.val,.copy index.val]) (runtime.copy out index size) := by
  have last (w : Buffer) : Puts w (codes [.copy index.val]) (do
      let a ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 2#usize) w (Array.make 2#usize [252#u8,8#u8])
      let b ← bald_wasm_runtime.bald_wasm_binary.binary.uint a index
      alloc.vec.Vec.push b 0#u8) := by
    have := (extend_put w (Array.make 2#usize [252#u8,8#u8])).bind fun w => (WasmBytes.uint_put w index).bind fun w => Puts.push w 0#u8
    rw [← uint_same] at this
    refine Puts.as (cast (congrArg (Puts w · _) ?_) this) rfl
    apply ByteArray.ext
    apply Array.ext'
    simp [codes,Op.code,numberBytes,CoreLink.single,CoreLink.Codec.u32,CoreLink.Codec.unsigned,bytes]
    decide
  exact Puts.then (os := [_]) (i32_put out 0#u32) fun w => Puts.then (os := [_]) (i32_put w size) last

/-! ### The next instruction of a longer writer -/

section
variable {β : Type} {out : Buffer} {ps : List Op} {next : Buffer → β}

theorem Does.number {opcode : Std.U8} {n : Std.U32} {o : Op} {f : Buffer → Result β} (code : o.code = raw opcode::numberBytes n.val)
    (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (o::ps) next (Std.bind (alloc.vec.Vec.push out opcode) fun w => Std.bind (bald_wasm_runtime.bald_wasm_binary.binary.uint w n) f) :=
  ((Does.of (number_put code)).bind k).as (WasmSections.assoc _ _ _).symm

theorem Does.add {wide : Bool} {f : Buffer → Result β} (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (.add wide::ps) next (Std.bind (if wide then ok 124#u8 else ok 106#u8) fun i => Std.bind (alloc.vec.Vec.push out i) f) :=
  ((Does.of (add_put out wide)).bind k).as (WasmSections.assoc _ _ _).symm

theorem Does.ptr {v : Std.U64} {wide : Bool} {f : Checked Unit × Buffer → Result β} (fits : Fits wide v)
    (k : ∀ w : Buffer, Does w ps next (f (.Ok (),w))) : Does out (.const wide v.val::ps) next (Std.bind (runtime.ptr out v wide) f) :=
  (ptr_tells fits).bind k

theorem Does.i32 {n : Std.U32} {f : Buffer → Result β} (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (.const false n.val::ps) next (Std.bind (runtime.i32 out n) f) :=
  (Does.of (i32_put out n)).bind k

/-- An instruction whose bytes are known. -/
theorem Does.fixed {o : Op} {n : Std.Usize} {a : Std.Array Std.U8 n} {f : Buffer → Result β} (code : bytes a.val = codes [o])
    (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (o::ps) next (Std.bind (alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 n) out a) f) :=
  (Does.of (code ▸ extend_put out a)).bind k

theorem Does.push {o : Op} {b : Std.U8} {f : Buffer → Result β} (code : o.code = [raw b])
    (k : ∀ w : Buffer, Does w ps next (f w)) : Does out (o::ps) next (Std.bind (alloc.vec.Vec.push out b) f) := by
  have e : codes [o] = CoreLink.single (raw b) := by simp [codes,code,CoreLink.single]
  exact (Does.of (e ▸ Puts.push out b)).bind k

end

/-! ### Setting up a thread -/

theorem argument_code : bytes (Array.make 2#usize [32#u8,0#u8]).val = codes [.localGet 0] := by decide +kernel

theorem fill_code : bytes (Array.make 3#usize [252#u8,11#u8,0#u8]).val = codes [.fill] := by decide +kernel

/-- The settings of thread-locals as the numbers that they are. -/
def computed : bald_wasm_shared.shared.Address → Computed
  | .Absolute n => .absolute n.val
  | .BasePlus g n => .plus g.val n.val
  | .GotPlus g n => .given g.val n.val

def block (tls : runtime.Tls) : Block where
  base := tls.base.val
  size := tls.size.val
  global := tls.global.val
  pointers := tls.got.val.map fun p => (p.1.val,p.2.val)
  stores := tls.stores.val.map fun p => (p.1.val,computed p.2)

def piece (s : runtime.Segment) : Chunk := ⟨s.index.map (·.val),s.address.val,s.size.val,s.tls⟩

theorem slice_yields {α : Type} (s : Slice α) : (core.iter.traits.iterator.IteratorSliceIter α).Yields ⟨s,0⟩ s.val := by
  simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice s 0

theorem update_got_tells (out : Buffer) (tls : runtime.Tls) (wide : Bool) (fits : ∀ p ∈ tls.got.val, Fits wide p.2) :
    Tells out ((block tls).pointerOps wide) (runtime.Tls.update_got tls out wide) := by
  have := Does.loop (body := runtime.Tls.update_got_loop.body tls.global wide)
    (ops := fun p : Std.U32 × Std.U64 => [.globalGet tls.global.val,.const wide p.2.val,.add wide,.globalSet p.1.val])
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.Tls.update_got_loop.body,h,bind_ok,uncurry])
    (fun p m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      obtain ⟨global,offset⟩ := p
      simp only [runtime.Tls.update_got_loop.body,h,bind_ok,uncurry]
      refine Does.number rfl fun w => Does.ptr (fits _ m) fun w => ?_
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact Does.add fun w => Does.number rfl fun w => Does.done w _)
    (slice_yields tls.got) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · simp only [Block.pointerOps,block,List.flatMap_map]
  · simp only [runtime.Tls.update_got,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

/-- The block's address goes into the global that holds the base of the thread-locals. -/
theorem set_base_does (out : Buffer) (tls : runtime.Tls) (plain : tls.set = none) :
    Does out [.localGet 0,.globalSet tls.global.val] id (runtime.set_base out tls) := by
  simp only [runtime.set_base,plain]
  refine Does.fixed argument_code fun w => ?_
  exact Does.of (number_put rfl)

theorem clear_block_tells (out : Buffer) (size : Std.U64) (wide : Bool) (fits : Fits wide size) :
    Tells out [.localGet 0,.const false 0,.const wide size.val,.fill] (runtime.clear_block out size wide) := by
  unfold runtime.clear_block
  refine Does.fixed argument_code fun w => Does.i32 (n := 0#u32) fun w => Does.ptr fits fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact Does.fixed fill_code fun w => Does.done w _

/-- The templates of the block begin in it, and their addresses fit. -/
def Inside (tls : runtime.Tls) (wide : Bool) (s : runtime.Segment) : Prop :=
  s.tls = true → s.index.isSome = true → tls.base.val ≤ s.address.val ∧ Fits wide s.address

theorem copy_template_tells (out : Buffer) (tls : runtime.Tls) (s : runtime.Segment) (wide : Bool)
    (inside : Inside tls wide s) :
    Tells out ((block tls).templateOps wide (piece s)) (runtime.copy_template out s tls.base wide) := by
  obtain ⟨index,address,size,local_⟩ := s
  unfold runtime.copy_template Block.templateOps piece
  cases local_ with
  | false => exact Does.done out _
  | true =>
    cases index with
    | none => exact Does.done out _
    | some index =>
      simp only [Option.map_some,ite_true]
      refine Does.fixed argument_code fun w => ?_
      have copied (w : Buffer) : Tells w [.const false 0,.const false size.val,.copy index.val] (do
          let w ← runtime.copy w index size
          ok (.Ok (),w)) := (Does.of (copy_put w index size)).last fun _ => rfl
      by_cases same : address = tls.base
      · subst same
        simp only [block,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,List.nil_append]
        exact copied w
      · have other : ¬ address.val = (block tls).base := fun h => same (UScalar.eq_of_val_eq h)
        obtain ⟨low,fits⟩ := inside rfl rfl
        obtain ⟨d,sub,wrapped,value⟩ := Straight.minus64 address tls.base low
        have value : address.val-(block tls).base = d.val := value.symm
        have fits : Fits wide d := fits.imp id fun h => by
          have : d.val ≤ address.val := by rw [← value]; exact Nat.sub_le _ _
          exact Nat.lt_of_le_of_lt this h
        have differ : (address != tls.base) = true := by simpa using same
        simp only [other,differ,ite_true,ite_false,lift,sub,wrapped,bind_ok,value,List.cons_append,List.nil_append]
        refine Does.ptr fits fun w => ?_
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        exact Does.add fun w => copied w

theorem copy_templates_tells (out : Buffer) (tls : runtime.Tls) (segments : Slice runtime.Segment) (wide : Bool)
    (inside : ∀ s ∈ segments.val, Inside tls wide s) :
    Tells out ((segments.val.map piece).flatMap ((block tls).templateOps wide)) (runtime.copy_templates out segments tls.base wide) := by
  have := Does.loop (body := runtime.copy_templates_loop.body tls.base wide)
    (ops := fun s => (block tls).templateOps wide (piece s))
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.copy_templates_loop.body,h,bind_ok,uncurry])
    (fun s m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.copy_templates_loop.body,h,bind_ok,uncurry]
      exact (copy_template_tells w tls s wide (inside s m)).last fun w => by
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch])
    (slice_yields segments) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · simp only [List.flatMap_map]
  · simp only [runtime.copy_templates,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

theorem covered_is (segments : Slice runtime.Segment) (tls : runtime.Tls) :
    runtime.covered segments tls = ok ((block tls).covered (segments.val.map piece)) := by
  have run := (slice_yields segments).filter
    runtime.covered.closure.Insts.CoreOpsFunctionFnMutTupleShared4Shared3SegmentBool () (·.tls) fun _ _ => rfl
  have same : (segments.val.map piece).filter (·.local_) = (segments.val.filter (·.tls)).map piece := by
    rw [List.filter_map]; rfl
  unfold runtime.covered Block.covered
  rw [same]
  simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.filter.default]
  generalize segments.val.filter (·.tls) = found at run
  change Std.bind (core.iter.adapters.filter.Filter.next _ _ _) _ = _
  cases run with
  | nil step =>
    change core.iter.adapters.filter.Filter.next _ _ _ = _ at step
    simp only [step,bind_ok,uncurry]
    rfl
  | cons step rest =>
    rename_i s _
    change core.iter.adapters.filter.Filter.next _ _ _ = _ at step
    simp only [step,bind_ok,uncurry]
    cases rest with
    | nil step =>
      change core.iter.adapters.filter.Filter.next _ _ _ = _ at step
      simp only [step,bind_ok,uncurry,core.option.Option.is_none,ite_true,List.map_cons,List.map_nil]
      have wide : (core.convert.num.FromU64U32.from s.size).val = s.size.val :=
        (BitVec.toNat_setWidth 64 s.size.bv).trans (Nat.mod_eq_of_lt (Nat.lt_trans s.size.hBounds (by decide)))
      obtain ⟨index,address,size,local_⟩ := s
      cases index with
      | none => rfl
      | some index =>
        have one : (address.val == (block tls).base) = decide (address = tls.base) := by
          simp only [block,beq_eq_decide,UScalar.eq_equiv]
        have two : (size.val == (block tls).size) = decide (core.convert.num.FromU64U32.from size = tls.size) := by
          simp only [block,beq_eq_decide,UScalar.eq_equiv,wide]
        simp only [piece,Option.map_some,Option.isSome_some,Bool.true_and,one,two,core.option.Option.is_some,ite_true,lift,bind_ok]
        by_cases h : address = tls.base <;> simp [h]
    | cons step rest =>
      change core.iter.adapters.filter.Filter.next _ _ _ = _ at step
      simp only [step,bind_ok,uncurry,core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,List.map_cons]

theorem fill_block_tells (out : Buffer) (tls : runtime.Tls) (segments : Slice runtime.Segment) (wide : Bool) (plain : tls.set = none)
    (size : Fits wide tls.size) (got : ∀ p ∈ tls.got.val, Fits wide p.2)
    (inside : ∀ s ∈ segments.val, Inside tls wide s) :
    Tells out ([.localGet 0,.globalSet (block tls).global]++(block tls).pointerOps wide++
      (if (block tls).covered (segments.val.map piece) then [] else [.localGet 0,.const false 0,.const wide (block tls).size,.fill])++
      (segments.val.map piece).flatMap ((block tls).templateOps wide)) (runtime.fill_block out segments tls wide) := by
  simp only [runtime.fill_block,plain,core.option.Option.is_none,covered_is,bind_ok,List.append_assoc]
  refine Does.bind (set_base_does out tls plain) fun w => Does.bind (update_got_tells w tls wide got) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,ite_true]
  cases (block tls).covered (segments.val.map piece) with
  | true => exact copy_templates_tells w tls segments wide inside
  | false =>
    refine Does.bind (clear_block_tells w tls.size wide size) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact copy_templates_tells w tls segments wide inside

/-- The addresses in a computed one fit. -/
def Holds (wide : Bool) : bald_wasm_shared.shared.Address → Prop
  | .Absolute n | .BasePlus _ n | .GotPlus _ n => Fits wide n

theorem emit_tells (out : Buffer) (a : bald_wasm_shared.shared.Address) (wide : Bool) (fits : Holds wide a) :
    Tells out ((computed a).ops wide) (bald_wasm_shared.shared.Address.emit a out wide) := by
  cases a with
  | Absolute n =>
    obtain ⟨p,run,code⟩ := pointer_code (v := n) fits
    simp only [bald_wasm_shared.shared.Address.emit,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact (Does.of (code out)).last fun _ => rfl
  | BasePlus g n =>
    obtain ⟨p,run,code⟩ := pointer_code (v := n) fits
    simp only [bald_wasm_shared.shared.Address.emit,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.is_some,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true]
    exact Does.number rfl fun w => Does.bind (os := [_]) (Does.of (code w)) fun w => Does.add fun w => Does.done w _
  | GotPlus g n =>
    obtain ⟨p,run,code⟩ := pointer_code (v := n) fits
    unfold computed Computed.ops
    simp only [bald_wasm_shared.shared.Address.emit,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.option.Option.is_some,Option.isSome_some,ite_true]
    by_cases zero : n.val = 0
    · simp only [zero,ite_true]
      refine Does.number rfl fun w => ?_
      split
      · simp only [bind_ok,ite_true]
        exact Does.done w _
      · rename_i no
        exact absurd (UScalar.eq_of_val_eq zero) no
    · simp only [zero,ite_false]
      refine Does.number rfl fun w => ?_
      split
      · exact absurd rfl zero
      · simp only [bind_ok,Bool.false_eq_true,ite_false]
        exact Does.bind (os := [_]) (Does.of (code w)) fun w => Does.add fun w => Does.done w _

/-- A store, which counts on no more than an address that is a multiple of 4. -/
theorem Does.store {β : Type} {out : Buffer} {ps : List Op} {next : Buffer → β} {wide : Bool} {f : Buffer → Result β}
    (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (.store wide 0::ps) next (Std.bind (if wide then ok 55#u8 else ok 54#u8) fun i => Std.bind (alloc.vec.Vec.push out i) fun a =>
      Std.bind (bald_wasm_runtime.bald_wasm_binary.binary.uint a 2#u32) fun b => Std.bind (bald_wasm_runtime.bald_wasm_binary.binary.uint b 0#u32) f) := by
  have := fun i => (Puts.push out i).bind fun w => (WasmBytes.uint_put w 2#u32).bind fun w => WasmBytes.uint_put w 0#u32
  rw [← uint_same] at this
  cases wide
  · refine Does.as (Does.bind (Does.of (os := [.store false 0]) (Puts.as (cast (congrArg (Puts out · _) ?_) (this 54#u8)) rfl)) k) (by simp)
    apply ByteArray.ext
    apply Array.ext'
    simp [codes,Op.code,numberBytes,CoreLink.single,CoreLink.Codec.u32,CoreLink.Codec.unsigned]
    rfl
  · refine Does.as (Does.bind (Does.of (os := [.store true 0]) (Puts.as (cast (congrArg (Puts out · _) ?_) (this 55#u8)) rfl)) k) (by simp)
    apply ByteArray.ext
    apply Array.ext'
    simp [codes,Op.code,numberBytes,CoreLink.single,CoreLink.Codec.u32,CoreLink.Codec.unsigned]
    rfl

theorem emit_stores_tells (out : Buffer) (stores : Slice (Std.U64 × bald_wasm_shared.shared.Address)) (base : Option Std.U32) (wide : Bool)
    (fits : ∀ s ∈ stores.val, Fits wide s.1 ∧ Holds wide s.2) :
    Tells out (storeOps wide (base.map (·.val)) (stores.val.map fun p => (p.1.val,computed p.2)))
      (bald_wasm_shared.shared.emit_stores out stores base wide) := by
  have := Does.loop (body := bald_wasm_shared.shared.emit_stores_loop.body base wide)
    (ops := fun p : Std.U64 × bald_wasm_shared.shared.Address =>
      .const wide p.1.val::((((base.map (·.val)).map fun g => [.globalGet g,.add wide]).getD []++(computed p.2).ops wide)++[.store wide 0]))
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [bald_wasm_shared.shared.emit_stores_loop.body,h,bind_ok,uncurry])
    (fun s m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      obtain ⟨offset,value⟩ := s
      obtain ⟨p,run,code⟩ := pointer_code (fits _ m).1
      have rest (w : Buffer) := (emit_tells w value wide (fits _ m).2)
      cases base with
      | none =>
        simp only [bald_wasm_shared.shared.emit_stores_loop.body,h,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        refine Does.bind (os := [_]) (Does.of (code w)) fun w => Does.bind (rest w) fun w => ?_
        simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
        exact Does.store fun w => Does.done w _
      | some base =>
        simp only [bald_wasm_shared.shared.emit_stores_loop.body,h,run,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
          Option.map_some,Option.getD_some,List.cons_append,List.nil_append]
        refine Does.bind (os := [_]) (Does.of (code w)) fun w => ?_
        refine Does.bind (os := [.globalGet base.val,.add wide]) (form := fun w => (w,j,value))
          (Does.number (out := w) rfl fun w => Does.add fun w => Does.done w _) fun w => ?_
        refine Does.bind (rest w) fun w => ?_
        simp only [bind_ok,uncurry]
        exact Does.store fun w => Does.done w _)
    (slice_yields stores) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · simp only [storeOps,List.flatMap_map]
  · simp only [bald_wasm_shared.shared.emit_stores,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

/-- What has to hold of the numbers that Bald passes: they fit in an address, and the thread-local segments are in the block. -/
structure Ready (segments : Slice runtime.Segment) (tls : runtime.Tls) (wide : Bool) : Prop where
  /-- Not cooperative threading, which the claim leaves out. -/
  plain : tls.set = none
  size : Fits wide tls.size
  pointers : ∀ p ∈ tls.got.val, Fits wide p.2
  stores : ∀ s ∈ tls.stores.val, Fits wide s.1 ∧ Holds wide s.2
  inside : ∀ s ∈ segments.val, Inside tls wide s

/-- A finished body is read as its instructions. -/
theorem finished {os : List Op} {r : Result (Checked Buffer)} (does : Does start (os++[.«end»]) (fun w => (.Ok w : Checked Buffer)) r)
    (fits : ∀ o ∈ os, o.Fits) (room : (os.flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, r = ok (.Ok w) ∧ (bytes w.val).toList = 0::(os.flatMap Op.code++[0x0b]) ∧ ops? (bytes w.val).toList = some os := by
  have first : start.val = [0#u8] := Slice.from_val _ _
  have code : bytes start.val++codes (os++[.«end»]) = (0::(os.flatMap Op.code++[0x0b])).toByteArray := by
    rw [first]
    apply ByteArray.ext
    apply Array.ext'
    simp [codes,bytes,Op.code]
    rfl
  obtain ⟨w,run,read⟩ := does (by
    rw [first]
    simp only [codes,List.length_singleton,List.size_toByteArray,List.flatMap_append,List.length_append,List.flatMap_cons,List.flatMap_nil,Op.code]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega)
  have is : (bytes w.val).toList = 0::(os.flatMap Op.code++[0x0b]) := by rw [read,code,toList_data,List.toList_data_toByteArray]
  exact ⟨w,run,is,is ▸ ops_code fits⟩

theorem computed_fits {a : bald_wasm_shared.shared.Address} {wide : Bool} (h : Holds wide a) : ∀ o ∈ (computed a).ops wide, o.Fits := by
  cases a with
  | Absolute n => simpa [computed,Computed.ops] using Fits.op h
  | BasePlus g n =>
    simp only [computed,Computed.ops,List.mem_cons,List.not_mem_nil,or_false]
    rintro o (rfl | rfl | rfl)
    · exact g.hBounds
    · exact Fits.op (v := n) h
    · trivial
  | GotPlus g n =>
    simp only [computed,Computed.ops]
    split
    · simpa [Op.Fits] using g.hBounds
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro o (rfl | rfl | rfl)
      · exact g.hBounds
      · exact Fits.op (v := n) h
      · trivial

theorem threadOps_fits {segments : Slice runtime.Segment} {tls : runtime.Tls} {wide : Bool} (ready : Ready segments tls wide) :
    ∀ o ∈ (block tls).threadOps wide (segments.val.map piece), o.Fits := by
  intro o m
  simp only [Block.threadOps,List.mem_append] at m
  rcases m with m | m
  · split at m
    · cases m
    · simp only [List.mem_append] at m
      rcases m with ((m | m) | m) | m
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl
        · exact (by decide : 0 < 2^32)
        · exact tls.global.hBounds
      · simp only [Block.pointerOps,block,List.flatMap_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at m
        obtain ⟨p,m,rfl | rfl | rfl | rfl⟩ := m
        · exact tls.global.hBounds
        · exact Fits.op (ready.pointers p m)
        · trivial
        · exact p.1.hBounds
      · split at m
        · cases m
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
          rcases m with rfl | rfl | rfl | rfl
          · exact (by decide : 0 < 2^32)
          · exact (by decide : 0 < 2^32)
          · exact Fits.op ready.size
          · trivial
      · simp only [List.flatMap_map,List.mem_flatMap] at m
        obtain ⟨s,m,m'⟩ := m
        have inside := ready.inside s m
        obtain ⟨index,address,size,local_⟩ := s
        unfold Block.templateOps piece at m'
        cases local_ with
        | false => cases m'
        | true =>
          cases index with
          | none => cases m'
          | some index =>
            simp only [Option.map_some,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m'
            rcases m' with rfl | m' | rfl | rfl | rfl
            · exact (by decide : 0 < 2^32)
            · split at m'
              · cases m'
              · simp only [List.mem_cons,List.not_mem_nil,or_false] at m'
                rcases m' with rfl | rfl
                · have := Fits.op (inside rfl rfl).2
                  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
                · trivial
            · exact (by decide : 0 < 2^32)
            · exact size.hBounds
            · exact index.hBounds
  · simp only [storeOps,block,List.flatMap_map,List.mem_flatMap] at m
    obtain ⟨s,m,m'⟩ := m
    obtain ⟨one,two⟩ := ready.stores s m
    simp only [Option.map_some,Option.getD_some,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m'
    rcases m' with rfl | ((rfl | rfl) | m') | rfl
    · exact Fits.op one
    · exact tls.global.hBounds
    · trivial
    · exact computed_fits two o m'
    · exact (by decide : 0 < 2^64)

/-- **`__wasm_init_tls` sets up a thread** with exactly the instructions of `Block.threadOps`. -/
theorem init_tls_reads (segments : Slice runtime.Segment) (tls : runtime.Tls) (wide : Bool) (ready : Ready segments tls wide)
    (room : (((block tls).threadOps wide (segments.val.map piece)).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, runtime.init_tls segments tls wide = ok (.Ok w) ∧
      (bytes w.val).toList = 0::(((block tls).threadOps wide (segments.val.map piece)).flatMap Op.code++[0x0b]) ∧
      ops? (bytes w.val).toList = some ((block tls).threadOps wide (segments.val.map piece)) := by
  refine finished ?_ (threadOps_fits ready) room
  -- The stores and the end, whatever came before.
  have last (w : Buffer) {f} (is : ∀ w, f ((.Ok (),w) : Checked Unit × Buffer) = Std.bind (alloc.vec.Vec.push w 11#u8) fun w => ok (.Ok w)) :
      Does w (storeOps wide (some (block tls).global) (block tls).stores++[.«end»]) (fun w => (.Ok w : Checked Buffer))
        (Std.bind (bald_wasm_shared.shared.emit_stores w tls.stores (some tls.global) wide) f) :=
    Does.bind (emit_stores_tells w tls.stores (some tls.global) wide ready.stores) fun w =>
      (Does.push (o := .«end») (by decide) fun w => Does.done w _).as (is w)
  unfold runtime.init_tls Block.threadOps
  simp only [lift,bind_ok,ready.plain,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false]
  by_cases empty : tls.size = 0#u64
  · have none_ : (block tls).size = 0 := by simp [block,empty]
    simp only [none_,empty,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_true,List.nil_append]
    exact last start fun w => by simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  · have some_ : ¬ (block tls).size = 0 := fun h => empty (UScalar.eq_of_val_eq h)
    have some_' : (tls.size != 0#u64) = true := by simpa using empty
    simp only [some_,some_',ite_true,ite_false]
    rw [List.append_assoc]
    refine Does.bind (fill_block_tells start tls segments wide ready.plain ready.size ready.pointers ready.inside) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact last w fun w => by simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]

#print axioms init_tls_reads

theorem small_fits {wide : Bool} {v : Std.U64} (h : v.val < 2^(if wide then 64 else 32)) : Fits wide v := by
  cases wide with
  | true => exact .inl rfl
  | false => exact .inr h

/-- Numbers that are good for a module fit. -/
theorem ready_of {m : WasmLink.Module} {frame : Frame} {wide : Bool} {drops : List Nat} {segments : Slice runtime.Segment} {tls : runtime.Tls}
    (plain : tls.set = none) (good : (block tls).Good m frame wide drops (segments.val.map piece)) : Ready segments tls wide where
  plain := plain
  size := small_fits good.small
  pointers p m := small_fits (good.pointers _ (List.mem_map.mpr ⟨p,m,rfl⟩)).2
  stores s m := by
    obtain ⟨-,small,v,is,sum⟩ := good.stores _ (List.mem_map.mpr ⟨s,m,rfl⟩)
    refine ⟨small_fits small,?_⟩
    obtain ⟨_,a⟩ := s
    cases a with
    | Absolute n =>
      obtain rfl : (⟨.fixed,n.val⟩ : Address) = v := by simpa [computed,Computed.value] using is
      exact small_fits sum
    | BasePlus g n | GotPlus g n =>
      simp only [computed,Computed.value,Option.map_eq_some_iff] at is
      obtain ⟨a,-,rfl⟩ := is
      exact small_fits (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) sum)
  inside s m local_ some_ := by
    obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨-,low,-,small,-⟩ := good.copied _ (List.mem_map.mpr ⟨s,m,rfl⟩) local_ i.val (by simp [piece,hi])
    exact ⟨low,small_fits small⟩

/-- **`__wasm_init_tls` is what the claim asks for**, if it is made of the bytes that `init_tls` gives and
the numbers that Bald passes are those of the link. -/
theorem init_tls_made {l : Link} {im : Image} {out : WasmLink.Module} {n : Nat} {segments : Slice runtime.Segment} {tls : runtime.Tls} {wide : Bool}
    {boot : Boot} {w : Buffer} (ran : runtime.init_tls segments tls wide = ok (.Ok w)) (plain : tls.set = none)
    (room : (((block tls).threadOps wide (segments.val.map piece)).flatMap Op.code).length + 2 ≤ Std.Usize.max)
    (known : boot? out = some boot) (there : functionAt out n = some (⟨[pointerType out],[]⟩,(bytes w.val).toList))
    (good : (block tls).Good out (threadFrame out im) wide boot.first.drops (segments.val.map piece))
    (named : 0 < tls.size.val → im.at (.made "__tls_base") = some tls.global.val) (base : im.threadBase = tls.base.val)
    (stored : ∀ s ∈ tls.stores.val, l.StoredIn im (tls.base.val+s.1.val))
    (same : (block tls).Same out (segments.val.map piece)) : l.Made out im n "__wasm_init_tls" := by
  obtain ⟨w',ran',_,read⟩ := init_tls_reads segments tls wide (ready_of plain good) room
  rw [ran] at ran'
  obtain rfl : w = w' := by simpa using ran'
  refine Block.setsUp (b := block tls) known there read good named base (fun s m => ?_) same
  obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
  exact stored s ms

#print axioms init_tls_made

/-! ### The start function -/

/-- The start function calls each part in turn. -/
theorem start_reads (functions : Slice Std.U32) (room : ((functions.val.map fun n => Op.call n.val).flatMap Op.code).length + 2 ≤ Std.Usize.max) :
    ∃ w, runtime.start functions = ok w ∧ (bytes w.val).toList = 0::((functions.val.map fun n => Op.call n.val).flatMap Op.code++[0x0b]) ∧
      ops? (bytes w.val).toList = some (functions.val.map fun n => .call n.val) := by
  have puts := loop_put _ runtime.start_loop.body (fun (n : Std.U32) w => do
      let w ← alloc.vec.Vec.push w 16#u8
      bald_wasm_runtime.bald_wasm_binary.binary.uint w n) (fun n => [.call n.val])
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.start_loop.body,h,bind_ok,uncurry])
    (fun i j x w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.start_loop.body,h,bind_ok,uncurry]
      exact (WasmSections.assoc _ _ _).symm)
    (fun n w => number_put rfl) (slice_yields functions) start
  have same : (functions.val.map fun n => Op.call n.val) = functions.val.flatMap fun n => [.call n.val] := List.map_eq_flatMap ..
  rw [same] at room ⊢
  obtain ⟨w,ran,read⟩ := whole puts (fun o m => by
    obtain ⟨n,-,m⟩ := List.mem_flatMap.mp m
    obtain rfl := List.mem_singleton.mp m
    exact n.hBounds) room
  refine ⟨w,?_,read⟩
  rw [← ran]
  simp only [runtime.start,lift,bind_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rfl

#print axioms start_reads

/-! ### Shared memory -/

def home (p : runtime.Place) : Home := ⟨p.memory64,p.base.map (·.val)⟩

theorem address_tells (out : Buffer) (p : runtime.Place) (a : Std.U64) (fits : Fits p.memory64 a) :
    Tells out ((home p).addressOps a.val) (runtime.address out p.base a p.memory64) := by
  unfold runtime.address Home.addressOps home
  refine Does.ptr fits fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  cases p.base with
  | none => exact Does.done w _
  | some g => exact Does.number rfl fun w => Does.add fun w => Does.done w _

theorem flag_tells (out : Buffer) (p : runtime.Place) (flag : Std.U64) (fits : Fits p.memory64 flag) :
    Tells out [(home p).flagOp flag.val] (runtime.flag_address out flag p) := by
  unfold runtime.flag_address Home.flagOp home
  cases p.base with
  | none =>
    simp only [core.option.Option.is_some,Option.isSome_none,Option.map_none,Bool.false_eq_true,ite_false]
    exact ptr_tells fits
  | some g =>
    simp only [core.option.Option.is_some,Option.isSome_some,Option.map_some,ite_true]
    exact Does.fixed argument_code fun w => Does.done w _

theorem Does.atomic {β : Type} {out : Buffer} {ps : List Op} {next : Buffer → β} {o : Op} {c : Std.U8} {f : Buffer → Result β}
    (code : o.code = [0xfe,raw c,2,0]) (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (o::ps) next (Std.bind (runtime.atomic c out) f) := by
  refine Does.fixed ?_ k
  simp only [codes,List.flatMap_cons,List.flatMap_nil,List.append_nil,code]
  rfl

theorem block_code : bytes (Array.make 2#usize [2#u8,64#u8]).val = codes [.block] := by decide +kernel

theorem claim_tells (out : Buffer) (p : runtime.Place) (flag : Std.U64) (fits : Fits p.memory64 flag) :
    Tells out [.block,.block,.block,(home p).flagOp flag.val,.const false 0,.const false 1,.exchange,.brTable [0,1] 2,.«end»] (runtime.claim out flag p) := by
  unfold runtime.claim
  refine Does.fixed block_code fun w => Does.fixed block_code fun w => Does.fixed block_code fun w => Does.bind (os := [_]) (flag_tells w p flag fits) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact Does.i32 (n := 0#u32) fun w => Does.i32 (n := 1#u32) fun w => Does.atomic (by decide) fun w => Does.fixed (o := .brTable [0,1] 2) (by decide +kernel)
    fun w => Does.push (by decide) fun w => Does.done w _

theorem publish_tells (out : Buffer) (p : runtime.Place) (flag : Std.U64) (fits : Fits p.memory64 flag) :
    Tells out [(home p).flagOp flag.val,.const false 2,.mark,(home p).flagOp flag.val,.const false (2^32-1),.notify,.drop,.br 1,.«end»,
      (home p).flagOp flag.val,.const false 1,.const true (2^64-1),.wait,.drop,.«end»] (runtime.publish out flag p) := by
  unfold runtime.publish
  refine Does.bind (os := [_]) (flag_tells out p flag fits) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine Does.i32 (n := 2#u32) fun w => Does.atomic (by decide) fun w => Does.bind (os := [_]) (flag_tells w p flag fits) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  refine Does.i32 (n := core.num.U32.MAX) fun w => Does.atomic (by decide) fun w => Does.push (by decide) fun w => Does.fixed (o := .br 1) (by decide +kernel)
    fun w => Does.push (by decide) fun w => Does.bind (os := [_]) (flag_tells w p flag fits) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  exact Does.i32 (n := 1#u32) fun w => Does.fixed (o := .const true (2^64-1)) (by decide +kernel) fun w => Does.atomic (by decide)
    fun w => Does.push (by decide) fun w => Does.push (by decide) fun w => Does.done w _

theorem keep_base_tells (out : Buffer) (tls : runtime.Tls) (p : runtime.Place) (fits : Fits p.memory64 tls.base) :
    Tells out ((block tls).keepOps (home p)) (runtime.keep_base out tls p) := by
  unfold runtime.keep_base Block.keepOps home
  cases p.base with
  | none =>
    simp only [core.option.Option.is_some,Option.isSome_none,Option.map_none,Bool.false_eq_true,ite_false]
    refine Does.ptr fits fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    exact Does.number rfl fun w => Does.done w _
  | some g =>
    simp only [core.option.Option.is_some,Option.isSome_some,Option.map_some,ite_true]
    exact Does.fixed (o := .localTee 1) (by decide +kernel) fun w => Does.number rfl fun w =>
      Does.fixed (o := .localGet 1) (by decide +kernel) fun w => Does.done w _

theorem size_wide (size : Std.U32) : core.convert.IntoFrom.into core.convert.FromU64U32 size = ok (core.convert.num.FromU64U32.from size) ∧
    (core.convert.num.FromU64U32.from size).val = size.val :=
  ⟨rfl,(BitVec.toNat_setWidth 64 size.bv).trans (Nat.mod_eq_of_lt (Nat.lt_trans size.hBounds (by decide)))⟩

theorem Does.copy {β : Type} {out : Buffer} {ps : List Op} {next : Buffer → β} {index size : Std.U32} {f : Buffer → Result β}
    (k : ∀ w : Buffer, Does w ps next (f w)) :
    Does out (.const false 0::.const false size.val::.copy index.val::ps) next (Std.bind (runtime.copy out index size) f) :=
  Does.bind (os := [_,_,_]) (Does.of (copy_put out index size)) k

theorem fill_does (out : Buffer) (s : runtime.Segment) (tls : runtime.Tls) (set : Bool) (p : runtime.Place)
    (here : Fits p.memory64 s.address) (base : Fits p.memory64 tls.base) :
    Does out ((block tls).fillOps (home p) set (piece s)) (fun w => ((.Ok (set || (block tls).starts (piece s)),w) : Checked Bool × Buffer))
      (runtime.fill out s tls set p) := by
  have same : (block tls).starts (piece s) = (s.tls && decide (s.address = tls.base)) := by
    simp only [Block.starts,block,piece,beq_eq_decide,UScalar.eq_equiv]
  unfold runtime.fill Block.fillOps
  refine Does.bind (address_tells out p s.address here) fun w => ?_
  simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
  rw [same]
  obtain ⟨index,address,size,local_⟩ := s
  obtain ⟨into,value⟩ := size_wide size
  have small : Fits p.memory64 (core.convert.num.FromU64U32.from size) := .inr (by rw [value]; exact size.hBounds)
  have wide_ : (home p).wide = p.memory64 := rfl
  simp only [piece] at *
  by_cases sets : (local_ && decide (address = tls.base) && !set) = true
  · simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at sets
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := sets
    simp only [ite_true,bind_ok,uncurry,Bool.false_eq_true,not_false_eq_true,decide_true,Bool.and_self,Bool.not_false,Bool.or_true]
    refine Does.bind (keep_base_tells w tls p base) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases index with
    | some index =>
      exact Does.copy fun w => Does.done w _
    | none =>
      simp only [Option.map_none,← value,wide_]
      refine Does.i32 (n := 0#u32) fun w => Does.as (q := Std.bind _ _) (r := Std.bind (ok (core.convert.num.FromU64U32.from size)) _) ?_ rfl
      rw [bind_ok]
      refine Does.ptr small fun w => ?_
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]
      exact Does.fixed fill_code fun w => Does.done w _
  · have pair : (if local_ = true then (do
          let b : Bool ← (if address = tls.base then ok (decide ¬set = true) else ok false)
          ok (w,b)) else ok (w,false)) = ok (w,false) := by
      cases local_ <;> cases set <;> by_cases h : address = tls.base <;> simp_all
    have none_ : (if (local_ && decide (address = tls.base) && !set) = true then (block tls).keepOps (home p) else []) = [] := ite_eq_right sets
    have after : (if set = true then true else false) = (set || (local_ && decide (address = tls.base))) := by
      cases local_ <;> cases set <;> by_cases h : address = tls.base <;> simp_all
    rw [none_,List.nil_append,← after]
    simp only [pair,bind_ok,uncurry,Bool.false_eq_true,ite_false]
    cases index with
    | some index =>
      refine Does.copy fun w => ?_
      cases set <;> exact Does.done w _
    | none =>
      simp only [Option.map_none,← value,wide_]
      refine Does.i32 (n := 0#u32) fun w => Does.as (q := Std.bind _ _) (r := Std.bind (ok (core.convert.num.FromU64U32.from size)) _) ?_ rfl
      rw [bind_ok]
      refine Does.ptr small fun w => ?_
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      refine Does.fixed fill_code fun w => ?_
      cases set <;> exact Does.done w _

/-- Filling each piece in turn, whether or not the base is set. -/
theorem fill_all_does (out : Buffer) (segments : Slice runtime.Segment) (tls : runtime.Tls) (p : runtime.Place)
    (here : ∀ s ∈ segments.val, Fits p.memory64 s.address) (base : Fits p.memory64 tls.base) :
    Does out ((block tls).fillAll (home p) false (segments.val.map piece))
      (fun w => ((.Ok ((segments.val.map piece).any (block tls).starts),w) : Checked Bool × Buffer)) (runtime.fill_all out segments tls p) := by
  have go : ∀ {i xs}, (core.iter.traits.iterator.IteratorSliceIter runtime.Segment).Yields i xs → (∀ s ∈ xs, Fits p.memory64 s.address) →
      ∀ (out : Buffer) (set : Bool), Does out ((block tls).fillAll (home p) set (xs.map piece))
        (fun w => ((.Ok (set || (xs.map piece).any (block tls).starts),w) : Checked Bool × Buffer))
        (runtime.fill_all_loop tls i out tls.base tls.size tls.global tls.set p set) := by
    intro i xs run
    induction run with
    | nil step =>
      intro _ out set
      change core.slice.iter.IteratorSliceIter.next _ = _ at step
      rw [runtime.fill_all_loop,loop.eq_def]
      simp only [runtime.fill_all_loop.body,step,bind_ok,uncurry,List.map_nil,List.any_nil,Bool.or_false]
      exact Does.done out _
    | @cons i j s xs step rest ih =>
      intro here out set
      change core.slice.iter.IteratorSliceIter.next _ = _ at step
      rw [runtime.fill_all_loop,loop.eq_def]
      simp only [runtime.fill_all_loop.body,step,bind_ok,uncurry,List.map_cons,List.any_cons,Block.fillAll]
      refine Does.bind (form := fun w => cont (j,w,set || (block tls).starts (piece s)))
        ((fill_does out s tls set p (here s List.mem_cons_self) base).last fun w => by
          simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]) fun w => ?_
      have := ih (fun t m => here t (List.mem_cons_of_mem _ m)) w (set || (block tls).starts (piece s))
      rw [Bool.or_assoc] at this
      exact this
  have := go (slice_yields segments) here out false
  simp only [Bool.false_or] at this
  refine this.as ?_
  simp only [runtime.fill_all,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]

theorem drop_segments_does (out : Buffer) (segments : Slice runtime.Segment) :
    Does out (dropOps (segments.val.map piece)) id (runtime.drop_segments out segments) := by
  have := loop_put _ runtime.drop_segments_loop.body (fun (s : runtime.Segment) w => if s.tls then ok w else match s.index with
      | none => ok w
      | some index => do
        let w ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 2#usize) w (Array.make 2#usize [252#u8,9#u8])
        bald_wasm_runtime.bald_wasm_binary.binary.uint w index) (fun s => ((if s.tls then none else s.index.map fun i => Op.dropData i.val) : Option Op).toList)
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.drop_segments_loop.body,h,bind_ok,uncurry])
    (fun i j s w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.drop_segments_loop.body,h,bind_ok,uncurry]
      cases s.tls <;> cases s.index <;> simp)
    (fun s w => by
      obtain ⟨index,address,size,local_⟩ := s
      cases local_ with
      | true => exact Puts.done w
      | false =>
        cases index with
        | none => exact Puts.done w
        | some index =>
          have := (extend_put w (Array.make 2#usize [252#u8,9#u8])).bind fun w => WasmBytes.uint_put w index
          rw [← uint_same] at this
          refine Puts.as (cast (congrArg (Puts w · _) ?_) this) rfl
          apply ByteArray.ext
          apply Array.ext'
          simp [codes,Op.code,numberBytes,CoreLink.Codec.u32,CoreLink.Codec.unsigned,bytes]
          decide) (slice_yields segments) out
  have same : dropOps (segments.val.map piece) = segments.val.flatMap fun s =>
      ((if s.tls then none else s.index.map fun i => Op.dropData i.val) : Option Op).toList := by
    unfold dropOps
    induction segments.val with
    | nil => rfl
    | cons s l ih =>
      rw [List.map_cons,List.filterMap_cons,List.flatMap_cons,ih]
      obtain ⟨index,address,size,local_⟩ := s
      cases local_ <;> cases index <;> rfl
  rw [same]
  refine (Does.of this).as ?_
  simp only [runtime.drop_segments,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  rfl

theorem main_stores_tells (out : Buffer) (tls : runtime.Tls) (wide : Bool)
    (fits : ∀ s ∈ tls.stores.val, (∃ a : Std.U64, a.val = tls.base.val+s.1.val ∧ Fits wide a) ∧ Holds wide s.2) :
    Tells out (storeOps wide none ((block tls).stores.map fun s => ((block tls).base+s.1,s.2))) (runtime.Tls.main_stores tls out wide) := by
  have := Does.loop (body := runtime.Tls.main_stores_loop.body tls.base wide)
    (ops := fun p : Std.U64 × bald_wasm_shared.shared.Address => .const wide (tls.base.val+p.1.val)::((computed p.2).ops wide++[.store wide 0]))
    (fun i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      simp only [runtime.Tls.main_stores_loop.body,h,bind_ok,uncurry])
    (fun s m i j w h => by
      change core.slice.iter.IteratorSliceIter.next i = _ at h
      obtain ⟨offset,value⟩ := s
      obtain ⟨⟨a,sum,small⟩,holds⟩ := fits _ m
      obtain ⟨b,add,wrapped,is⟩ := Straight.plus64 tls.base offset (by
        have := a.hBounds; simp only at sum; scalar_tac)
      obtain rfl : b = a := UScalar.eq_of_val_eq (is.trans sum.symm)
      simp only [runtime.Tls.main_stores_loop.body,h,bind_ok,uncurry,add,wrapped,lift]
      have one := emit_stores_tells w (Array.to_slice (Array.make 1#usize [(b,value)])) none wide (by
        intro s m
        have : s = (b,value) := by simpa [Array.to_slice] using m
        subst this
        exact ⟨small,holds⟩)
      have same : storeOps wide ((none : Option Std.U32).map (·.val)) ((Array.to_slice (Array.make 1#usize [(b,value)])).val.map fun p => (p.1.val,computed p.2)) =
          .const wide (tls.base.val+offset.val)::((computed value).ops wide++[.store wide 0]) := by
        simp [storeOps,Array.to_slice,← sum]
      rw [same] at one
      exact one.last fun w => by simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch])
    (slice_yields tls.stores) out
  refine Does.as (cast (congrArg (Tells out · _) ?_) this) ?_
  · simp [storeOps,block,List.flatMap_map]
  · simp only [runtime.Tls.main_stores,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rfl

theorem finish_tells (out : Buffer) (tls : runtime.Tls) (set : Bool) (p : runtime.Place) (base : Fits p.memory64 tls.base)
    (got : ∀ q ∈ tls.got.val, Fits p.memory64 q.2)
    (stores : p.base = none → ∀ s ∈ tls.stores.val, (∃ a : Std.U64, a.val = tls.base.val+s.1.val ∧ Fits p.memory64 a) ∧ Holds p.memory64 s.2) :
    Tells out ((block tls).finishOps (home p) set) (runtime.finish_tls out tls set p) := by
  obtain ⟨wide,base_⟩ := p
  unfold runtime.finish_tls Block.finishOps
  have wide_ : (home ⟨wide,base_⟩).wide = wide := rfl
  rw [wide_]
  cases set with
  | true =>
    simp only [ite_true,List.nil_append]
    refine Does.bind (update_got_tells out tls wide got) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,home]
    cases base_ with
    | none => exact (main_stores_tells w tls wide (stores rfl)).last fun _ => by simp [core.result.Result.Insts.CoreOpsTry.branch]
    | some g => exact Does.done w _
  | false =>
    simp only [Bool.false_eq_true,ite_false,List.append_assoc,List.cons_append,List.nil_append]
    refine Does.bind (address_tells out ⟨wide,base_⟩ tls.base base) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    refine Does.number (o := .globalSet tls.global.val) rfl fun w => ?_
    refine Does.bind (update_got_tells w tls wide got) fun w => ?_
    simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,home]
    cases base_ with
    | none => exact (main_stores_tells w tls wide (stores rfl)).last fun _ => by simp [core.result.Result.Insts.CoreOpsTry.branch]
    | some g => exact Does.done w _

/-- What the body starts with: how many locals it has, and of which type. -/
def header (locals_ : Bool) (p : runtime.Place) : List UInt8 :=
  match p.base with
  | none => [0]
  | some _ => [1,if locals_ then 2 else 1,if p.memory64 then 0x7e else 0x7f]

theorem prologue_does (flag : Std.U64) (locals_ : Bool) (p : runtime.Place) (fits : Fits p.memory64 flag)
    (room : (((home p).before flag.val).flatMap Op.code).length + 3 ≤ Std.Usize.max) :
    ∃ w, runtime.prologue flag locals_ p = ok (.Ok w) ∧ bytes w.val = (header locals_ p).toByteArray ++ codes ((home p).before flag.val) := by
  obtain ⟨wide,base⟩ := p
  unfold runtime.prologue Home.before home header
  cases base with
  | none =>
    obtain ⟨w,run,wrote⟩ := Puts.push (alloc.vec.Vec.new Std.U8) 0#u8 (by simp [CoreLink.single]; omega)
    exact ⟨w,by simp only [run,bind_ok],by rw [wrote]; simp [codes,CoreLink.single]; rfl⟩
  | some g =>
    have sum : 1#u8 + core.convert.num.FromU8Bool.from locals_ = ok (if locals_ then 2#u8 else 1#u8) := by
      obtain ⟨x,run,is⟩ := Straight.result (UScalar.add_spec (x := 1#u8) (y := core.convert.num.FromU8Bool.from locals_) (by
        have : (core.convert.num.FromU8Bool.from locals_).val ≤ 1 := by cases locals_ <;> decide
        scalar_tac))
      rw [run]
      exact congrArg ok (UScalar.eq_of_val_eq (is.trans (by cases locals_ <;> rfl)))
    have wrapped : Std.U8.wrapping_add 1#u8 (core.convert.num.FromU8Bool.from locals_) = if locals_ then 2#u8 else 1#u8 := by
      cases locals_ <;> rfl
    let a : Std.Array Std.U8 3#usize := Array.make 3#usize [1#u8,if locals_ then 2#u8 else 1#u8,if wide then 126#u8 else 127#u8]
    have content : bytes a.val = ([1,if locals_ then 2 else 1,if wide then 0x7e else 0x7f] : List UInt8).toByteArray := by
      cases locals_ <;> cases wide <;> decide +kernel
    have third : (if wide then ok 126#u8 else ok 127#u8 : Result Std.U8) = ok (if wide then 126#u8 else 127#u8) := by cases wide <;> rfl
    obtain ⟨u,run,wrote⟩ := extend_put (alloc.vec.Vec.new Std.U8) a (by simp; omega)
    have size : u.val.length = 3 := by
      have := grown wrote
      simpa using this
    have more : Does u [.globalGet g.val,.const wide flag.val,.add wide,.localSet 0] (fun w => (.Ok w : Checked Buffer)) (do
        let w ← alloc.vec.Vec.push u 35#u8
        let w ← bald_wasm_runtime.bald_wasm_binary.binary.uint w g
        let (r,w) ← runtime.ptr w flag wide
        let c ← core.result.Result.Insts.CoreOpsTry.branch r
        match c with
        | core.ops.control_flow.ControlFlow.Continue _ => do
          let i ← if wide then ok 124#u8 else ok 106#u8
          let w ← alloc.vec.Vec.push w i
          let w ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorArray Std.U8 2#usize) w (Array.make 2#usize [33#u8,0#u8])
          ok (.Ok w)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Std.U8)
            (core.convert.FromSame Failure) residual) := by
      refine Does.number rfl fun w => Does.ptr fits fun w => ?_
      simp only [bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
      exact Does.add fun w => Does.fixed (o := .localSet 0) (by decide +kernel) fun w => Does.done w _
    obtain ⟨w,ran,read⟩ := more (by
      rw [size]
      simp only [home,Home.before,Option.map_some,Option.getD_some] at room
      simp only [codes,List.size_toByteArray]
      omega)
    refine ⟨w,?_,?_⟩
    · rw [← ran]
      simp only [lift,bind_ok,sum,wrapped,third]
      change Std.bind (alloc.vec.Vec.extend _ _ a) _ = _
      rw [run,bind_ok]
      rfl
    · rw [read,wrote,content]
      simp

/-- What has to hold of the numbers that Bald passes to `init_memory`: they fit in an address. -/
structure Filled (segments : Slice runtime.Segment) (flag : Std.U64) (tls : runtime.Tls) (p : runtime.Place) : Prop where
  flag : Fits p.memory64 flag
  segments : ∀ s ∈ segments.val, Fits p.memory64 s.address
  base : Fits p.memory64 tls.base
  pointers : ∀ q ∈ tls.got.val, Fits p.memory64 q.2
  stores : p.base = none → ∀ s ∈ tls.stores.val, (∃ a : Std.U64, a.val = tls.base.val+s.1.val ∧ Fits p.memory64 a) ∧ Holds p.memory64 s.2

/-- All numbers in some code fit. -/
def AllFit (os : List Op) : Prop := ∀ o ∈ os, o.Fits

theorem AllFit.nil : AllFit [] := fun _ m => by cases m
theorem AllFit.cons {o os} (h : o.Fits) (k : AllFit os) : AllFit (o::os) := List.forall_mem_cons.mpr ⟨h,k⟩
theorem AllFit.append {os ps} (h : AllFit os) (k : AllFit ps) : AllFit (os++ps) := List.forall_mem_append.mpr ⟨h,k⟩

theorem startOps_fits {segments : Slice runtime.Segment} {flag : Std.U64} {tls : runtime.Tls} {p : runtime.Place} (ready : Filled segments flag tls p) :
    AllFit ((block tls).startOps (home p) flag.val (segments.val.map piece)) := by
  have wide_ : (home p).wide = p.memory64 := rfl
  have zero : ∀ {wide}, (Op.const wide 0).Fits := fun {wide} => Nat.pow_pos (by decide)
  have address : ∀ {a : Std.U64}, Fits p.memory64 a → AllFit ((home p).addressOps a.val) := by
    intro a h
    unfold Home.addressOps home
    cases p.base with
    | none => exact .cons (Fits.op h) .nil
    | some g => exact .cons (Fits.op h) (.cons g.hBounds (.cons trivial .nil))
  have flag_ : ((home p).flagOp flag.val).Fits := by
    unfold Home.flagOp
    split
    · exact (by decide : 0 < 2^32)
    · exact Fits.op ready.flag
  have before : AllFit ((home p).before flag.val) := by
    unfold Home.before home
    cases p.base with
    | none => exact .nil
    | some g => exact .cons g.hBounds (.cons (Fits.op ready.flag) (.cons trivial (.cons (by decide : 0 < 2^32) .nil)))
  have fill : ∀ s ∈ segments.val, ∀ set, AllFit ((block tls).fillOps (home p) set (piece s)) := by
    intro s m set
    unfold Block.fillOps
    refine (address (ready.segments s m)).append (.append ?_ ?_)
    · split
      · unfold Block.keepOps
        split
        · exact .cons (by decide : 1 < 2^32) (.cons tls.global.hBounds (.cons (by decide : 1 < 2^32) .nil))
        · exact .cons (Fits.op ready.base) (.cons tls.global.hBounds .nil)
      · exact .nil
    · unfold piece
      cases s.index with
      | some i => exact .cons zero (.cons s.size.hBounds (.cons i.hBounds .nil))
      | none =>
        refine .cons zero (.cons ?_ (.cons trivial .nil))
        obtain ⟨_,value⟩ := size_wide s.size
        have := Fits.op (wide := p.memory64) (v := core.convert.num.FromU64U32.from s.size) (.inr (by rw [value]; exact s.size.hBounds))
        rwa [value] at this
  have all : ∀ {l : List runtime.Segment}, (∀ s ∈ l, s ∈ segments.val) → ∀ set, AllFit ((block tls).fillAll (home p) set (l.map piece)) := by
    intro l
    induction l with
    | nil => intro _ _; exact .nil
    | cons s l ih => intro sub set; exact (fill s (sub s List.mem_cons_self) set).append (ih (fun t m => sub t (List.mem_cons_of_mem _ m)) _)
  have finish : ∀ set, AllFit ((block tls).finishOps (home p) set) := by
    intro set
    unfold Block.finishOps
    refine .append ?_ (.append ?_ ?_)
    · split
      · exact .nil
      · exact (address ready.base).append (.cons tls.global.hBounds .nil)
    · intro o m
      simp only [Block.pointerOps,block,List.flatMap_map,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at m
      obtain ⟨q,m,rfl | rfl | rfl | rfl⟩ := m
      · exact tls.global.hBounds
      · exact Fits.op (ready.pointers q m)
      · trivial
      · exact q.1.hBounds
    · split
      · exact .nil
      · rename_i k
        have none_ : p.base = none := by simpa [home] using k
        intro o m
        simp only [storeOps,block,List.map_map,List.flatMap_map,List.mem_flatMap] at m
        obtain ⟨s,m,m'⟩ := m
        obtain ⟨⟨a,sum,small⟩,holds⟩ := ready.stores none_ s m
        simp only [Function.comp,Option.map_none,Option.getD_none,List.nil_append,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m'
        rcases m' with rfl | m' | rfl
        · exact sum ▸ Fits.op small
        · exact computed_fits holds o m'
        · exact (by decide : 0 < 2^64)
  have drops : AllFit (dropOps (segments.val.map piece)) := by
    intro o m
    obtain ⟨q,mq,h⟩ := List.mem_filterMap.mp m
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mq
    split at h
    · cases h
    · unfold piece at h
      cases k : s.index with
      | none => simp [k] at h
      | some i =>
        simp only [k,Option.map_some,Option.some.injEq] at h
        rw [← h]
        exact i.hBounds
  have one : ∀ n : Nat, n < 2^32 → (Op.const false n).Fits := fun _ h => h
  unfold Block.startOps once Block.firstOps
  refine before.append (.append (.append (.append ?_ ((all (fun _ m => m) false).append ?_)) ?_) drops)
  · exact .cons trivial (.cons trivial (.cons trivial (.cons flag_ (.cons zero (.cons (one 1 (by decide)) (.cons trivial
      (.cons ⟨by decide,by decide,by decide⟩ (.cons trivial .nil))))))))
  · split
    · exact finish _
    · exact .nil
  · exact .cons flag_ (.cons (one 2 (by decide)) (.cons trivial (.cons flag_ (.cons (one _ (by decide)) (.cons trivial (.cons trivial (.cons (by decide : 1 < 2^32)
      (.cons trivial (.cons flag_ (.cons (one 1 (by decide)) (.cons (by decide : 2^64-1 < 2^64) (.cons trivial (.cons trivial (.cons trivial .nil))))))))))))))

theorem locals_is (segments : Slice runtime.Segment) : ∃ j, core.slice.iter.IteratorSliceIter.any
    runtime.init_memory.closure.Insts.CoreOpsFunctionFnMutTupleShared3SegmentBool ⟨segments,0⟩ () = ok ((segments.val.map piece).any (·.local_),j) := by
  have := core.slice.iter.IteratorSliceIter.any_eq runtime.init_memory.closure.Insts.CoreOpsFunctionFnMutTupleShared3SegmentBool () (·.tls)
    (fun _ => rfl) segments 0
  rw [List.drop_zero] at this
  have same : (segments.val.map piece).any (·.local_) = segments.val.any (·.tls) := by rw [List.any_map]; rfl
  rw [same]
  exact ⟨_,this⟩

/-- With the header, the bytes of a body are read as its instructions. -/
theorem header_reads {locals_ : Bool} {p : runtime.Place} {os : List Op} (fits : ∀ o ∈ os, o.Fits) :
    code? ((header locals_ p).toByteArray ++ codes (os++[.«end»])).toList = some os := by
  have flat : ((header locals_ p).toByteArray ++ codes (os++[.«end»])).toList = header locals_ p ++ (os.flatMap Op.code ++ [0x0b]) := by
    rw [toList_data]
    simp [codes,Op.code]
  rw [flat]
  unfold header
  cases p.base with
  | none => exact ops_code fits
  | some g =>
    have : uleb 5 ((if locals_ then 2 else 1)::(if p.memory64 then 0x7e else 0x7f)::(os.flatMap Op.code ++ [0x0b])) =
        some (if locals_ then 2 else 1,(if p.memory64 then 0x7e else 0x7f)::(os.flatMap Op.code ++ [0x0b])) := by
      cases locals_ <;> rfl
    simp only [List.cons_append,List.nil_append,code?,this,Option.bind_eq_bind,Option.bind_some]
    exact instructions_code fits

/-- **`__wasm_init_memory` fills memory once**, with exactly the instructions of `Block.startOps`. It has as many locals as they use. -/
theorem init_memory_reads (segments : Slice runtime.Segment) (flag : Std.U64) (tls : runtime.Tls) (p : runtime.Place)
    (ready : Filled segments flag tls p)
    (room : (((block tls).startOps (home p) flag.val (segments.val.map piece)).flatMap Op.code).length + 4 ≤ Std.Usize.max) :
    ∃ w, runtime.init_memory segments flag tls p.memory64 p.base = ok (.Ok w) ∧
      bytes w.val = (header ((segments.val.map piece).any (·.local_)) p).toByteArray ++
        codes ((block tls).startOps (home p) flag.val (segments.val.map piece)++[.«end»]) ∧
      code? (bytes w.val).toList = some ((block tls).startOps (home p) flag.val (segments.val.map piece)) := by
  let pieces := segments.val.map piece
  let set := pieces.any (block tls).starts
  let locals_ := pieces.any (·.local_)
  obtain ⟨u,run,wrote⟩ := prologue_does flag locals_ p ready.flag (by
    simp only [Block.startOps,List.flatMap_append,List.length_append] at room
    omega)
  -- Everything after the thread-locals.
  have after {k : Checked Unit × Buffer → Result (Checked Buffer)} (is : ∀ w, k (.Ok (),w) =
      Std.bind (runtime.drop_segments w segments) fun w => Std.bind (alloc.vec.Vec.push w 11#u8) fun w => ok (.Ok w)) (w : Buffer) :
      Does w ([(home p).flagOp flag.val,.const false 2,.mark,(home p).flagOp flag.val,.const false (2^32-1),.notify,.drop,.br 1,.«end»,
        (home p).flagOp flag.val,.const false 1,.const true (2^64-1),.wait,.drop,.«end»]++(dropOps pieces++[.«end»])) (fun w => (.Ok w : Checked Buffer))
        (Std.bind (runtime.publish w flag p) k) := by
    refine Does.bind (publish_tells w p flag ready.flag) fun w => ?_
    rw [is]
    refine Does.bind (drop_segments_does w segments) fun w => ?_
    exact Does.push (o := .«end») (by decide) fun w => Does.done w _
  have body : Does u (([.block,.block,.block,(home p).flagOp flag.val,.const false 0,.const false 1,.exchange,.brTable [0,1] 2,.«end»]++
      ((block tls).fillAll (home p) false pieces++((if locals_ then (block tls).finishOps (home p) set else [])++
      ([(home p).flagOp flag.val,.const false 2,.mark,(home p).flagOp flag.val,.const false (2^32-1),.notify,.drop,.br 1,.«end»,
        (home p).flagOp flag.val,.const false 1,.const true (2^64-1),.wait,.drop,.«end»]++(dropOps pieces++[.«end»])))))) (fun w => (.Ok w : Checked Buffer))
      (runtime.init_memory segments flag tls p.memory64 p.base) := by
    obtain ⟨j,any⟩ := locals_is segments
    unfold runtime.init_memory
    simp only [core.slice.Slice.iter,bind_ok,any,uncurry]
    rw [show runtime.prologue flag ((segments.val.map piece).any (·.local_)) p = ok (.Ok u) from run]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    refine Does.bind (claim_tells u p flag ready.flag) fun w => ?_
    simp only [bind_ok,uncurry]
    refine Does.bind (fill_all_does w segments tls p ready.segments ready.base) fun w => ?_
    simp only [bind_ok,uncurry]
    by_cases h : locals_ = true
    · rw [show (segments.val.map piece).any (·.local_) = true from h]
      simp only [h,ite_true]
      refine Does.bind (finish_tells w tls _ p ready.base ready.pointers ready.stores) fun w => ?_
      simp only [bind_ok,uncurry]
      exact after (fun w => by simp only [bind_ok,uncurry]) w
    · rw [show (segments.val.map piece).any (·.local_) = false from Bool.eq_false_iff.mpr h]
      simp only [h,Bool.false_eq_true,ite_false,List.nil_append]
      exact after (fun w => by simp only [bind_ok,uncurry]) w
  have whole : (home p).before flag.val ++ (([.block,.block,.block,(home p).flagOp flag.val,.const false 0,.const false 1,.exchange,.brTable [0,1] 2,.«end»]++
      ((block tls).fillAll (home p) false pieces++((if locals_ then (block tls).finishOps (home p) set else [])++
      ([(home p).flagOp flag.val,.const false 2,.mark,(home p).flagOp flag.val,.const false (2^32-1),.notify,.drop,.br 1,.«end»,
        (home p).flagOp flag.val,.const false 1,.const true (2^64-1),.wait,.drop,.«end»]++(dropOps pieces++[.«end»])))))) =
      (block tls).startOps (home p) flag.val pieces++[.«end»] := by
    simp only [Block.startOps,once,Block.firstOps,List.append_assoc]
    rfl
  have size := congrArg (fun os => (codes os).size) whole
  simp only [codes_append,ByteArray.size_append] at size
  have few : (header locals_ p).length ≤ 3 := by unfold header; split <;> simp
  obtain ⟨w,ran,read⟩ := body (by
    have room : (((block tls).startOps (home p) flag.val pieces).flatMap Op.code).length + 4 ≤ Std.Usize.max := room
    have := congrArg ByteArray.size wrote
    simp only [bytes_size,ByteArray.size_append,List.size_toByteArray] at this
    have last : (codes [Op.«end»]).size = 1 := by decide
    have all : (codes ((block tls).startOps (home p) flag.val pieces)).size = (((block tls).startOps (home p) flag.val pieces).flatMap Op.code).length := by
      simp [codes]
    simp only [codes_append,ByteArray.size_append]
    omega)
  have all : bytes w.val = (header locals_ p).toByteArray ++ codes ((block tls).startOps (home p) flag.val pieces++[.«end»]) := by
    rw [read,wrote,ByteArray.append_assoc,← codes_append,whole]
  exact ⟨w,ran,all,all ▸ header_reads (startOps_fits ready)⟩

#print axioms init_memory_reads

end WasmRuntimeCode
