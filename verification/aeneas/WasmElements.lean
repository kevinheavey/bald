import WasmSections
import WasmConstExpr

/-! Element segments that inputs carry for `table.init`. Bald writes them
again with new indices. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_const_expr LinkBytes
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator)
open WasmLink.Tables (elementEntry functionRef functionType)
namespace WasmElements

private theorem uint_same : @bald_wasm_const_expr.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

private theorem signed_same : @bald_wasm_const_expr.bald_binary_write.write_sleb128 = @_root_.bald_binary_write.write_sleb128 := rfl

private theorem value_same : @bald_wasm_const_expr.bald_wasm_value_types.write_value = @_root_.bald_wasm_value_types.write_value := rfl

private theorem remap_same : @bald_wasm_const_expr.bald_wasm_value_types.remap_value = @_root_.bald_wasm_value_types.remap_value := by
  unfold bald_wasm_const_expr.bald_wasm_value_types.remap_value _root_.bald_wasm_value_types.remap_value
    bald_wasm_const_expr.bald_wasm_value_types.MAX_TYPES _root_.bald_wasm_value_types.MAX_TYPES
  rfl

variable {T : Type} (inst : core.ops.function.FnMut T Std.U32 (core.result.Result Std.U32 anyhow.Error)) (s : T)
  (types : Slice Std.U32) (index : Nat → Option Std.U32)

/-- The caller's closure gives a symbol its output index. -/
def Finds : Prop := ∀ i, inst.call_mut s i = ok (match index i.val with
  | some n => .Ok n
  | none => .Err (),s)

/-- The bytes that take an operand's place, if it has a new index. -/
def operand (r : Reference) : Option ByteArray :=
  match r.kind with
  | .Function | .Global => (index r.index.val).map (Codec.u32.put ·.val)
  | .TypeIndex => types.val[r.index.val]?.map (Codec.u32.put ·.val)
  | .SignedHeapType => types.val[r.index.val]?.map fun n => (Codec.signed 33).put n.val

/-- An expression with its operands replaced, from byte `k` on. -/
def splice (v : List Std.U8) : List Reference → Nat → Option ByteArray
  | [], k => if k ≤ v.length then some (bytes (v.drop k)) else none
  | r :: rs, k =>
    if k ≤ r.start.val ∧ r.start.val ≤ v.length then do
      some (bytes ((v.take r.start.val).drop k) ++ (← operand types index r) ++ (← splice v rs r.end.val))
    else none

/-- An item's bytes in the output. -/
def spell (e : BoundExpression) : Option ByteArray :=
  match e.body with
  | .Function i => (index i.val).map (functionRef ·.val)
  | .Decoded d => splice types index d.bytes.val d.references.val 0

/-- What a fallible writer does with room for `code`. -/
def Writes (out : Buffer) (code : ByteArray) (r : Result (core.result.Result Unit anyhow.Error × Buffer × T)) : Prop :=
  out.val.length + code.size ≤ Std.Usize.max → ∃ w, r = ok (.Ok (),w,s) ∧ bytes w.val = bytes out.val ++ code

private theorem slice_of (v : alloc.vec.Vec Std.U8) : v.slice.val = v.val := rfl

private theorem operand_put (finds : Finds inst s index) (r : Reference) (code : ByteArray) (h : operand types index r = some code)
    (v : alloc.vec.Vec Std.U8) (i j : core.slice.iter.Iter Reference)
    (step : core.slice.iter.IteratorSliceIter.next i = ok (some r,j)) (k : Std.Usize) (low : k.val ≤ r.start.val)
    (high : r.start.val ≤ v.val.length) (out : Buffer)
    (room : out.val.length + (bytes ((v.val.take r.start.val).drop k.val) ++ code).size ≤ Std.Usize.max) :
    ∃ w, BoundExpression.write_loop.body inst types v i out s k = ok (.cont (j,w,s,r.end)) ∧
      bytes w.val = bytes out.val ++ (bytes ((v.val.take r.start.val).drop k.val) ++ code) := by
  obtain ⟨part,cut,same,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨k,r.start⟩
    v.slice low high)
  have same : part.val = (v.val.take r.start.val).drop k.val := same.trans List.drop_take.symm
  have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v ⟨k,r.start⟩ = ok part := cut
  rw [← same,ByteArray.size_append] at room
  obtain ⟨w,copy,wrote⟩ := Puts.extend out part (by omega)
  have more := grown wrote
  have wide := WasmTypeMerge.width r.index
  have call := finds r.index
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32) types (UScalar.cast .Usize r.index) =
      ok types.val[r.index.val]? := by
    rw [← wide]; rfl
  unfold operand at h
  unfold BoundExpression.write_loop.body
  simp only [step,bind_ok,uncurry,cut,copy]
  have close (code : ByteArray) (big : (out.val.length + (bytes part.val).size) + code.size ≤ Std.Usize.max) (act : Result Buffer)
      (put : Puts w code act) : ∃ z, act = ok z ∧ bytes z.val = bytes out.val ++ (bytes part.val ++ code) := by
    obtain ⟨z,run,did⟩ := put (by omega)
    exact ⟨z,run,by rw [did,wrote,ByteArray.append_assoc]⟩
  rw [← same]
  have number (n : Std.U32) (same : Codec.u32.put n.val = code) := close code (by omega) _ (same ▸ WasmBytes.uint_put w n)
  cases kind : r.kind <;> simp only [kind,Option.map_eq_some_iff] at h <;> obtain ⟨n,found,same⟩ := h
  · obtain ⟨z,run,did⟩ := number n same
    rw [found] at call
    refine ⟨z,?_,did⟩
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,uint_same,run]
  · obtain ⟨z,run,did⟩ := number n same
    rw [found] at call
    refine ⟨z,?_,did⟩
    simp only [call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,uint_same,run]
  · obtain ⟨z,run,did⟩ := number n same
    refine ⟨z,?_,did⟩
    simp only [lift,get,found,bind_ok,core.option.Option.Insts.AnyhowContextTNever.context,
      core.result.Result.Insts.CoreOpsTry.branch,uint_same,run]
    exact (Straight.pass (show Operand.Insts.CoreCmpPartialEqOperand.eq .TypeIndex .SignedHeapType = ok false by
      simp [Operand.Insts.CoreCmpPartialEqOperand.eq,Discriminant.read_discriminant,Operand.read_discriminant]) _).trans rfl
  · have put := LebPut.write_sleb128_put w (core.convert.num.FromI64U32.from n)
    rw [show (core.convert.num.FromI64U32.from n).val = n.val by simp [core.convert.num.FromI64U32.from]] at put
    have same : CoreLink.putSigned n.val = code := same
    obtain ⟨z,run,did⟩ := close code (by omega) _ (same ▸ put)
    refine ⟨z,?_,did⟩
    simp only [lift,get,found,bind_ok,core.option.Option.Insts.AnyhowContextTNever.context,
      core.result.Result.Insts.CoreOpsTry.branch,signed_same,run]
    exact (Straight.pass (show Operand.Insts.CoreCmpPartialEqOperand.eq .SignedHeapType .SignedHeapType = ok true by
      simp [Operand.Insts.CoreCmpPartialEqOperand.eq]) _).trans rfl

private theorem splice_put (finds : Finds inst s index) (v : alloc.vec.Vec Std.U8) (rs : List Reference)
    (i : core.slice.iter.Iter Reference) (run : (core.iter.traits.iterator.IteratorSliceIter Reference).Yields i rs)
    (k : Std.Usize) (code : ByteArray) (h : splice types index v.val rs k.val = some code) (out : Buffer) :
    Writes s out code (BoundExpression.write_loop inst i out types s v k) := by
  intro room
  induction rs generalizing i k code out with
  | nil =>
    cases run with | @nil _ j step =>
    have step : core.slice.iter.IteratorSliceIter.next i = _ := step
    simp only [splice,Option.ite_none_right_eq_some,Option.some.injEq] at h
    obtain ⟨inside,rfl⟩ := h
    obtain ⟨part,cut,same,-⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨k⟩
      v.slice inside)
    have same : part.val = v.val.drop k.val := same
    have cut : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) v ⟨k⟩ = ok part := cut
    rw [← same] at room ⊢
    obtain ⟨w,copy,wrote⟩ := Puts.extend out part room
    refine ⟨w,?_,wrote⟩
    unfold BoundExpression.write_loop
    rw [loop.eq_def]
    simp only [BoundExpression.write_loop.body,step,bind_ok,uncurry,cut,copy]
  | cons r rs ih =>
    cases run with | @cons _ j _ _ step rest =>
    simp only [splice,Option.ite_none_right_eq_some,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨⟨low,high⟩,mine,found,others,later,rfl⟩ := h
    rw [ByteArray.size_append] at room
    obtain ⟨w,body,wrote⟩ := operand_put inst s types index finds r mine found v i j step k low high out (by omega)
    have more := grown wrote
    obtain ⟨z,run,last⟩ := ih j rest r.end others later w (by omega)
    refine ⟨z,?_,by rw [last,wrote,ByteArray.append_assoc]⟩
    unfold BoundExpression.write_loop at run ⊢
    rw [loop.eq_def]
    exact (Straight.pass body _).trans run

theorem expression_put (finds : Finds inst s index) (e : BoundExpression) (code : ByteArray) (h : spell types index e = some code)
    (out : Buffer) : Writes s out code (BoundExpression.write inst e out types s) := by
  obtain ⟨body,symbols⟩ := e
  cases body with
  | Function i =>
    intro room
    obtain ⟨n,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have : functionRef n.val = CoreLink.single (raw 210#u8) ++ (Codec.u32.put n.val ++ CoreLink.single (raw 11#u8)) := by
      simp [functionRef,WasmLink.Tables.expression,WasmLink.Tables.constants,WasmLink.Tables.constant,Codec.choice,
        WasmLink.Tables.Constant.tag,WasmLink.Tables.constantArm,Codec.form,Codec.byte,ByteArray.append_assoc]
      rfl
    rw [this] at room ⊢
    simp only [ByteArray.size_append,CoreLink.size_single] at room
    obtain ⟨a,one,wa⟩ := Puts.push out 210#u8 (by rw [CoreLink.size_single]; omega)
    have ga := grown wa
    obtain ⟨b,two,wb⟩ := WasmBytes.uint_put a n (by rw [CoreLink.size_single] at ga; omega)
    have gb := grown wb
    obtain ⟨c,three,wc⟩ := Puts.push b 11#u8 (by rw [CoreLink.size_single] at ga ⊢; omega)
    refine ⟨c,?_,by rw [wc,wb,wa]; simp only [ByteArray.append_assoc]⟩
    have call := finds i
    rw [found] at call
    simp only [BoundExpression.write,one,bind_ok,call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,uint_same,two,three]
  | Decoded d =>
    obtain ⟨i,each,yields⟩ := WasmTypeMerge.shared d.references
    have := splice_put inst s types index finds d.bytes d.references.val i yields 0#usize code h out
    simp only [BoundExpression.write,each,bind_ok]
    exact this

/-! ### Whole segments -/

/-- Whether Bald writes bare indices. -/
def Short (e : Element BoundExpression) : Prop :=
  e.ty = 112#u32 ∧ ∀ x ∈ e.values.val, ∃ i, x.body = .Function i

private theorem loops_same : @ElementBoundExpression.write_loop2 = @ElementBoundExpression.write_loop1 := rfl

private theorem long_put (finds : Finds inst s index) (xs : List BoundExpression) (codes : List ByteArray)
    (h : xs.mapM (spell types index) = some codes) (i : core.slice.iter.Iter BoundExpression)
    (run : (core.iter.traits.iterator.IteratorSliceIter BoundExpression).Yields i xs) (out : Buffer)
    (room : out.val.length + (putAll id codes).size ≤ Std.Usize.max) :
    ∃ w, ElementBoundExpression.write_loop1 inst i out types s = ok (.Ok (),w) ∧ bytes w.val = bytes out.val ++ putAll id codes := by
  induction xs generalizing i out codes with
  | nil =>
    cases run with | @nil _ j step =>
    have step : core.slice.iter.IteratorSliceIter.next i = _ := step
    cases h
    refine ⟨out,?_,by simp [putAll]⟩
    unfold ElementBoundExpression.write_loop1
    rw [loop.eq_def]
    simp only [ElementBoundExpression.write_loop1.body,step,bind_ok,uncurry]
  | cons x xs ih =>
    cases run with | @cons _ j _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next i = _ := step
    simp only [List.mapM_cons,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨c,mine,cs,others,rfl⟩ := h
    rw [CoreLink.putAll_cons,ByteArray.size_append] at room
    simp only [id] at room
    obtain ⟨w,one,wrote⟩ := expression_put inst s types index finds x c mine out (by omega)
    have more := grown wrote
    obtain ⟨z,run,last⟩ := ih cs others j rest w (by omega)
    refine ⟨z,?_,by rw [last,wrote,CoreLink.putAll_cons,ByteArray.append_assoc]; rfl⟩
    unfold ElementBoundExpression.write_loop1 at run ⊢
    rw [loop.eq_def]
    simp only [ElementBoundExpression.write_loop1.body,step,bind_ok,uncurry,one,core.result.Result.Insts.CoreOpsTry.branch]
    exact run

private theorem short_put (finds : Finds inst s index) (xs : List BoundExpression) (short : ∀ x ∈ xs, ∃ i, x.body = .Function i)
    (codes : List ByteArray) (h : xs.mapM (spell types index) = some codes) :
    ∃ ns : List Std.U32, codes = ns.map (functionRef ·.val) ∧ ∀ (i : core.slice.iter.Iter BoundExpression)
      (_ : (core.iter.traits.iterator.IteratorSliceIter BoundExpression).Yields i xs) (out : Buffer)
      (_ : out.val.length + (putAll Codec.u32.put (ns.map (·.val))).size ≤ Std.Usize.max),
      ∃ w, ElementBoundExpression.write_loop0 inst i out s = ok (.Ok (),w) ∧
        bytes w.val = bytes out.val ++ putAll Codec.u32.put (ns.map (·.val)) := by
  induction xs generalizing codes with
  | nil =>
    cases h
    refine ⟨[],rfl,fun i run out _ => ⟨out,?_,by simp [putAll]⟩⟩
    cases run with | @nil _ j step =>
    have step : core.slice.iter.IteratorSliceIter.next i = _ := step
    unfold ElementBoundExpression.write_loop0
    rw [loop.eq_def]
    simp only [ElementBoundExpression.write_loop0.body,step,bind_ok,uncurry]
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨c,mine,cs,others,rfl⟩ := h
    simp only [List.mem_cons,forall_eq_or_imp] at short
    obtain ⟨⟨f,body⟩,short⟩ := short
    obtain ⟨ns,rfl,go⟩ := ih short cs others
    simp only [spell,body,Option.map_eq_some_iff] at mine
    obtain ⟨n,found,rfl⟩ := mine
    refine ⟨n :: ns,rfl,fun i run out room => ?_⟩
    cases run with | @cons _ j _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next i = _ := step
    rw [List.map_cons,CoreLink.putAll_cons,ByteArray.size_append] at room
    obtain ⟨w,one,wrote⟩ := WasmBytes.uint_put out n (by omega)
    have more := grown wrote
    obtain ⟨z,run,last⟩ := go j rest w (by omega)
    refine ⟨z,?_,by rw [last,wrote,List.map_cons,CoreLink.putAll_cons,ByteArray.append_assoc]⟩
    have call := finds f
    rw [found] at call
    have body : ElementBoundExpression.write_loop0.body inst i out s = ok (.cont (j,w,s)) := by
      simp only [ElementBoundExpression.write_loop0.body,step,bind_ok,uncurry,BoundExpression.function_symbol,body,
        core.option.Option.expect,ofOption,call,core.result.Result.Insts.CoreOpsTry.branch,uint_same,one]
    unfold ElementBoundExpression.write_loop0 at run ⊢
    rw [loop.eq_def]
    exact (Straight.pass body _).trans run

private theorem all_short (e : Element BoundExpression) :
    core.slice.iter.IteratorSliceIter.all (ElementBoundExpression.write.closure.Insts.CoreOpsFunctionFnMutTupleShared3BoundExpressionBool
      inst) ⟨alloc.vec.Vec.deref e.values,0⟩ () = ok (e.values.val.all fun x => match x.body with | .Function _ => true | _ => false,
        ⟨alloc.vec.Vec.deref e.values,core.slice.iter.IteratorSliceIter.visits
          (fun x => !(match x.body with | .Function _ => true | _ => false)) e.values.val⟩) := by
  have := core.slice.iter.IteratorSliceIter.all_eq
    (ElementBoundExpression.write.closure.Insts.CoreOpsFunctionFnMutTupleShared3BoundExpressionBool inst) ()
    (fun x => match x.body with | .Function _ => true | _ => false) (by
      rintro ⟨body,symbols⟩
      cases body <;> simp [ElementBoundExpression.write.closure.Insts.CoreOpsFunctionFnMutTupleShared3BoundExpressionBool,
        ElementBoundExpression.write.closure.Insts.CoreOpsFunctionFnMutTupleShared3BoundExpressionBool.call_mut,
        BoundExpression.function_symbol,core.option.Option.is_some]) (alloc.vec.Vec.deref e.values) 0
  simpa [WasmTypeMerge.deref_val] using this

private theorem renamed (ty : Std.U32) (packed : WasmValues.Packed ty) (known : ∀ m ∈ types.val, m.val < 1000000) (t : WasmLink.ValType)
    (h : WasmLink.Tables.renameValue (WasmValues.places types) (WasmValues.value ty) = .ok t) :
    ∃ new, _root_.bald_wasm_value_types.remap_value ty types = ok (.Ok new) ∧ WasmValues.Packed new ∧ WasmValues.value new = t := by
  obtain ⟨r,run,what⟩ := WasmValues.remap_value_renames ty types packed
  cases r with
  | Ok new =>
    obtain ⟨good,-,same⟩ := what
    rw [h] at same
    exact ⟨new,run,good,(Except.ok.inj same).symm⟩
  | Err e =>
    exfalso
    obtain ⟨i,refers,big⟩ := what
    unfold WasmValues.refers at refers
    split at refers
    · next n heap eq =>
      split at refers
      · cases refers
      · next pos =>
        cases refers
        rw [eq] at h
        simp only [WasmLink.Tables.renameValue,ite_eq_right pos] at h
        cases at_ : (WasmValues.places types)[heap.toNat]? with
        | none => simp [at_] at h
        | some m =>
          have large := big m at_
          have : m ∈ types.val.map (·.val) := by
            simp only [WasmValues.places,List.getElem?_toArray] at at_
            exact List.mem_of_getElem? at_
          obtain ⟨x,mem,rfl⟩ := List.mem_map.mp this
          have := known x mem
          omega
    · cases refers

private theorem small_number (n : Nat) (h : n < 128) : Codec.u32.put n = CoreLink.single (.ofNat n) := by
  change CoreLink.putUnsigned n = _
  rw [CoreLink.putUnsigned,ite_eq_left h]

private theorem long_code (t : WasmLink.ValType) (codes : List ByteArray)
    (plain : t = functionType → ∃ c ∈ codes, WasmLink.Tables.functionOf c = none) :
    elementEntry.put ⟨.passive,t,codes.toArray⟩ = CoreLink.single (raw 5#u8) ++ (WasmLink.Tables.valType.put t ++
      (Codec.u32.put codes.length ++ putAll id codes)) := by
  have flags : WasmLink.Tables.Element.flags ⟨.passive,t,codes.toArray⟩ = 5 := by
    refine (ite_eq_right ?_).trans (ite_eq_left (Or.inr Nat.one_ne_zero))
    rintro ⟨e,all⟩
    obtain ⟨c,m,bad⟩ := plain e
    simp only [List.all_toArray,List.all_eq_true] at all
    have := all c m
    rw [bad] at this
    cases this
  have one : CoreLink.single (raw 5#u8) = Codec.u32.put 5 := (small_number 5 (by decide)).symm
  rw [one]
  simp [elementEntry,Codec.choice,flags,Codec.map,Codec.pair,Codec.vec,WasmLink.Tables.placement,WasmLink.Tables.elementType,
    Codec.const]
  rfl

private theorem short_code (ns : List Std.U32) :
    elementEntry.put ⟨.passive,functionType,(ns.map (functionRef ·.val)).toArray⟩ =
      bytes [1#u8,0#u8] ++ (Codec.u32.put ns.length ++ putAll Codec.u32.put (ns.map (·.val))) := by
  have := WasmSections.segment_code .passive (ns.map (·.val)) (by
    intro n m
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp m
    scalar_tac)
  rw [List.map_map] at this
  refine this.trans ?_
  have one : bytes [1#u8,0#u8] = Codec.u32.put 1 ++ CoreLink.single 0 := by
    rw [small_number 1 (by decide)]; rfl
  have kind : (WasmLink.Tables.elementType 1).put functionType = CoreLink.single 0 := rfl
  rw [one]
  simp [WasmLink.Tables.Placement.flags,WasmLink.Tables.placement,kind,Codec.const,Codec.vec,
    ByteArray.append_assoc]
  rfl

open Classical in
/-- A passive segment is written as the reference writes it, with its type
and items renumbered. Bald writes bare indices whenever every item is a
function, and so gives such a segment the type that is never null. The
reference also writes bare indices for expressions of that type (`plain`). -/
theorem element_put (finds : Finds inst s index) (e : Element BoundExpression) (packed : WasmValues.Packed e.ty)
    (few : e.values.val.length < 2 ^ 32) (known : ∀ m ∈ types.val, m.val < 1000000)
    (codes : List ByteArray) (h : e.values.val.mapM (spell types index) = some codes) (t : WasmLink.ValType)
    (type : WasmLink.Tables.renameValue (WasmValues.places types) (WasmValues.value e.ty) = .ok t)
    (plain : t = functionType → ¬Short e → ∃ c ∈ codes, WasmLink.Tables.functionOf c = none) (out : Buffer)
    (room : out.val.length + (elementEntry.put ⟨.passive,if Short e then functionType else t,codes.toArray⟩).size ≤ Std.Usize.max) :
    ∃ w, ElementBoundExpression.write inst e out types s = ok (.Ok (),w) ∧
      bytes w.val = bytes out.val ++ elementEntry.put ⟨.passive,if Short e then functionType else t,codes.toArray⟩ := by
  obtain ⟨i,each,yields⟩ := WasmTypeMerge.shared e.values
  have size : codes.length = e.values.val.length := by
    clear room plain
    generalize e.values.val = xs at h
    induction xs generalizing codes with
    | nil => cases h; rfl
    | cons x xs ih =>
      simp only [List.mapM_cons,Option.pure_def,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.some.injEq] at h
      obtain ⟨c,-,cs,others,rfl⟩ := h
      simp [ih cs others]
  obtain ⟨n,cast,count,-⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec
    (alloc.vec.Vec.len e.values))
  have large : 2 ^ 32 - 1 ≤ Std.Usize.max := by scalar_tac
  have len : (alloc.vec.Vec.len e.values).val = e.values.val.length := by simp
  obtain ⟨n,rfl,value⟩ := count (by rw [len]; scalar_tac)
  rw [len] at value
  have functions : (e.values.val.all fun x => match x.body with | .Function _ => true | _ => false) = true ↔
      ∀ x ∈ e.values.val, ∃ i, x.body = .Function i := by
    simp only [List.all_eq_true]
    refine forall₂_congr fun x _ => ?_
    cases x.body <;> simp
  by_cases short : Short e
  · rw [ite_eq_left short] at room ⊢
    obtain ⟨ns,rfl,go⟩ := short_put inst s types index finds _ short.2 codes h
    rw [short_code] at room ⊢
    simp only [ByteArray.size_append] at room
    have sized : (bytes [1#u8,0#u8]).size = 2 := by decide
    have fits : (out.val ++ (Array.make 2#usize [1#u8,0#u8]).val).length ≤ Std.Usize.max := by simp; omega
    have first := alloc.vec.Vec.extend_array out _ fits
    generalize start : alloc.vec.Vec.from _ fits = a at first
    have wa : bytes a.val = bytes out.val ++ bytes [1#u8,0#u8] := by
      rw [← start,← bytes_append]
      simp
    have ga := grown wa
    rw [List.length_map] at size
    rw [size,← value] at room ⊢
    obtain ⟨b,two,wb⟩ := WasmBytes.uint_put a n (by omega)
    have gb := grown wb
    obtain ⟨c,three,wc⟩ := go i yields b (by omega)
    refine ⟨c,?_,by rw [wc,wb,wa]; simp only [ByteArray.append_assoc]⟩
    unfold ElementBoundExpression.write
    rw [ite_eq_left short.1]
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass (all_short inst e) _).trans ?_
    refine (ite_eq_left (functions.mpr short.2)).trans ?_
    refine (Straight.pass first _).trans ?_
    refine (Straight.pass cast _).trans ?_
    refine (Straight.pass rfl _).trans ?_
    refine (Straight.pass two _).trans ?_
    exact (Straight.pass each _).trans three
  · rw [ite_eq_right short] at room ⊢
    rw [long_code t codes (fun e => plain e short),size,← value] at room ⊢
    simp only [ByteArray.size_append,CoreLink.size_single] at room
    obtain ⟨new,rename,good,rfl⟩ := renamed types e.ty packed known t type
    obtain ⟨a,one,wa⟩ := Puts.push out 5#u8 (by rw [CoreLink.size_single]; omega)
    have ga := grown wa
    rw [CoreLink.size_single] at ga
    obtain ⟨b,two,wb⟩ := WasmValues.write_value_put a new good (by omega)
    have gb := grown wb
    obtain ⟨c,three,wc⟩ := WasmBytes.uint_put b n (by omega)
    have gc := grown wc
    obtain ⟨d,four,wd⟩ := long_put inst s types index finds _ codes h i yields c (by omega)
    refine ⟨d,?_,by rw [wd,wc,wb,wa]; simp only [ByteArray.append_assoc]⟩
    unfold ElementBoundExpression.write
    by_cases ty : e.ty = 112#u32
    · rw [ite_eq_left ty]
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass (all_short inst e) _).trans ?_
      refine (ite_eq_right fun all => short ⟨ty,functions.mp all⟩).trans ?_
      refine (Straight.pass one _).trans ?_
      refine (Straight.pass (remap_same ▸ rename) _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass two _).trans ?_
      refine (Straight.pass cast _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass three _).trans ?_
      exact (Straight.pass each _).trans four
    · rw [ite_eq_right ty]
      refine (Straight.pass one _).trans ?_
      refine (Straight.pass (remap_same ▸ rename) _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass two _).trans ?_
      refine (Straight.pass cast _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass three _).trans ?_
      exact (Straight.pass each _).trans four

#print axioms expression_put
#print axioms element_put

end WasmElements
