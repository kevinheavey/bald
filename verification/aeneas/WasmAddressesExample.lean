import WasmPatchCases
import WasmPatchAddresses

/-! The patcher of the cases, for which the assumptions of the proofs about it hold together: a movable module with shared memory that has a global for the
address of each symbol: a missing function, a variable, a function, a thread-local and a function that traps. The last comes from a loader. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_patch WasmPatchCases WasmPatch
namespace WasmAddressesExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The tables -/

def order (a b : Key) : Ordering := (compare a.1.val b.1.val).then (compare a.2.val b.2.val)

theorem cmp_ (a b : Key) : core.tuple.OrdPair.cmp core.cmp.OrdUsize core.cmp.OrdUsize a b = ok (order a b) := by
  simp [core.tuple.OrdPair.cmp,order]
  cases h : compare a.1.val b.1.val <;> simp [Ordering.then]

theorem order_eq {a b : Key} (h : order a b = .eq) : a = b := by
  unfold order at h
  rw [Ordering.then_eq_eq,Nat.compare_eq_eq,Nat.compare_eq_eq] at h
  exact Prod.ext (UScalar.eq_of_val_eq h.1) (UScalar.eq_of_val_eq h.2)

theorem split_ (k : Key) : ∀ es : List (Key × Std.U32), es.Pairwise (fun a b => order a.1 b.1 = .lt) →
    ∃ l r, alloc.collections.btree.map.split (core.borrow.Borrow.Blanket Key) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) k es =
      ok (l,es.find? (·.1 = k),r)
  | [], _ => ⟨_,_,rfl⟩
  | e::es, sorted => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨l,r,ih⟩ := split_ k es rest
    unfold alloc.collections.btree.map.split
    simp only [core.borrow.Borrow.Blanket.borrow,bind_ok,cmp_]
    cases o : order e.1 k with
    | lt =>
      have : e.1 ≠ k := fun h => by rw [h] at o; simp [order] at o
      simp only [ih,bind_ok,uncurry]
      exact ⟨_,_,by rw [List.find?_cons_of_neg (by simpa using this)]⟩
    | eq => exact ⟨_,_,by rw [List.find?_cons_of_pos (by simpa using order_eq o)]⟩
    | gt =>
      have : (e::es).find? (·.1 = k) = none := by
        refine List.find?_eq_none.mpr fun x m h => ?_
        have h : x.1 = k := by simpa using h
        rcases List.mem_cons.mp m with rfl | m
        · rw [h] at o; simp [order] at o
        · have := first x m; rw [h,o] at this; cases this
      exact ⟨_,_,by rw [this]⟩

theorem map_ (es : List (Key × Std.U32)) (flag : Bool) (k : Key) (sorted : es.Pairwise (fun a b => order a.1 b.1 = .lt)) :
    global ⟨es,flag⟩ k = ok ((es.find? (·.1 = k)).map (·.2)) := by
  obtain ⟨l,r,h⟩ := split_ k es sorted
  simp only [global,alloc.collections.btree.map.BTreeMap.get,alloc.collections.btree.map.BTreeMap.get_key_value,h,bind_ok,uncurry]

theorem row_ {α : Type} (l : List α) (n : Std.Usize) (h) (le : n.val = l.length) : ∃ s : Slice α, bald_ragged_table.RaggedTable.get (WasmPatchCases.row l n h) 0#usize = ok (some s) ∧ s.val = l := by
  have starts : (WasmPatchCases.row l n h).starts.val = [0#usize,n] := Slice.from_val _ _
  have first : Slice.index_usize (WasmPatchCases.row l n h).starts 0#usize = ok 0#usize := by
    unfold Slice.index_usize; simp [starts]
  have second : Slice.index_usize (WasmPatchCases.row l n h).starts 1#usize = ok n := by
    unfold Slice.index_usize; simp [starts]
  have next : (0#usize + 1#usize : Result Std.Usize) = ok 1#usize := by
    obtain ⟨n,run,is,_⟩ := Straight.result (Usize.add_bv_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq is)
  have next' : Std.Usize.wrapping_add 0#usize 1#usize = 1#usize := UScalar.eq_of_val_eq (by
    rw [Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalar.size]; scalar_tac))
  have entries : (WasmPatchCases.row l n h).entries.val = l := Slice.from_val _ _
  obtain ⟨s,run,is,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨0#usize,n⟩ (WasmPatchCases.row l n h).entries.slice (by simp) (by
    show n.val ≤ (WasmPatchCases.row l n h).entries.val.length
    rw [entries,le]))
  have few : (0#usize : Std.Usize) < core.num.Usize.saturating_sub (WasmPatchCases.row l n h).starts.len 1#usize := by
    have : (WasmPatchCases.row l n h).starts.len.val = 2 := by simp [starts]
    show (0#usize : Std.Usize).val < (core.num.Usize.saturating_sub (WasmPatchCases.row l n h).starts.len 1#usize).val
    simp [core.num.Usize.saturating_sub,UScalar.saturating_sub,this]
    show 0 < (BitVec.ofNat System.Platform.numBits 1).toNat
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  refine ⟨s,?_,?_⟩
  · simp only [bald_ragged_table.RaggedTable.get,bald_ragged_table.RaggedTable.row_count,bald_ragged_table.RaggedTable.row,bind_ok,few,ite_true,first]
    first | rw [next] | rw [next',lift]
    simp only [bind_ok,second]
    show (do let s ← core.slice.index.SliceIndexRangeUsizeSlice.index ⟨0#usize,n⟩ (WasmPatchCases.row l n h).entries.slice; ok (some s)) = _
    rw [run]; simp
  · rw [is]
    show List.slice 0 n.val (WasmPatchCases.row l n h).entries.val = l
    rw [entries,le]; simp [List.slice]

/-- One step of a loop, and its last. -/
theorem go {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} {r : Result β} (h : body x = ok (cont y)) (rest : loop body y = r) : loop body x = r := by
  rw [loop.eq_def,h]; simpa using rest
theorem fin {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {r : β} (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop.eq_def,h]; simp

/-! ## What the patcher finds -/

theorem index_ {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index_usize v i = ok x := by
  have : v.slice.val[i.val]? = some x := h
  show Slice.index_usize v.slice i = _
  unfold Slice.index_usize
  simp [this]

theorem symbols_ : symbols.val = [{ symbol with kind := 0#u8, flags := 17#u32 }, { symbol with kind := 1#u8, index := 0#u32 }, { symbol with kind := 0#u8 },
    { symbol with kind := 1#u8, index := 1#u32, flags := 256#u32 }, { symbol with kind := 0#u8 }, { symbol with kind := 0#u8 }] := Slice.from_val _ _

theorem symbol_ : ∃ o, alloc.vec.Vec.index_usize owning.inputs.objects 0#usize = ok o ∧
    ∀ i s, symbols.val[i.val]? = some s → alloc.vec.Vec.index_usize o.symbols i = ok s := by
  have objects : owning.inputs.objects.val = [_] := Slice.from_val _ _
  exact ⟨_,index_ (i := 0#usize) (by rw [objects]; rfl),fun i s at_ => index_ (v := symbols) at_⟩

theorem value_ : ∀ i v, [core.num.U64.MAX, 1028#u64, 3#u64, 1044#u64, 7#u64, 4#u64][i.val]? = some v →
    bald_wasm_values.values.SymbolValues.get owning.values (0#usize,i) = ok (if v = core.num.U64.MAX then none else some v) := by
  intro i v at_
  obtain ⟨s,run,is⟩ := row_ [core.num.U64.MAX, 1028#u64, 3#u64, 1044#u64, 7#u64, 4#u64] 6#usize (by simp; scalar_tac) rfl
  rw [show owning.values = ⟨WasmPatchCases.row [core.num.U64.MAX, 1028#u64, 3#u64, 1044#u64, 7#u64, 4#u64] 6#usize, none⟩ from rfl]
  have here : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U64) s i = ok (some v) := by
    simp [core.slice.Slice.get,is,at_]
  simp [bald_wasm_values.values.SymbolValues.get,run,here,core.option.Try.branch]
  by_cases top : v = core.num.U64.MAX
  · subst top; simp [core.option.Option.is_some_and]
  · have : v.val ≠ U64.rMax := fun h => top (UScalar.eq_of_val_eq (by rw [h]; simp))
    simp [top,this]

theorem v0 : bald_wasm_values.values.SymbolValues.get owning.values (0#usize,0#usize) = ok none := (value_ 0#usize _ rfl).trans (by simp)
theorem v1 : bald_wasm_values.values.SymbolValues.get owning.values (0#usize,1#usize) = ok (some 1028#u64) :=
  (value_ 1#usize _ rfl).trans (by rw [ite_eq_right (by decide +kernel)])
theorem v2 : bald_wasm_values.values.SymbolValues.get owning.values (0#usize,2#usize) = ok (some 3#u64) :=
  (value_ 2#usize _ rfl).trans (by rw [ite_eq_right (by decide +kernel)])
theorem v3 : bald_wasm_values.values.SymbolValues.get owning.values (0#usize,3#usize) = ok (some 1044#u64) :=
  (value_ 3#usize _ rfl).trans (by rw [ite_eq_right (by decide +kernel)])
theorem v4 : bald_wasm_values.values.SymbolValues.get owning.values (0#usize,4#usize) = ok (some 7#u64) :=
  (value_ 4#usize _ rfl).trans (by rw [ite_eq_right (by decide +kernel)])

theorem stub_ (v : Std.U64) : Patcher.is_stub owning v = ok (decide (v = 7#u64)) := by
  simp [Patcher.is_stub,show owning.weak_start = 0#u32 from rfl,show owning.weak_end = 0#u32 from rfl,show owning.signature_stub_ids = [7#u64] from rfl,
    core.ops.range.Range.contains,lift,hashbrown_1.set.HashSet.contains,equivalent.Equivalent.Blanket.equivalent,core.cmp.impls.PartialOrdU64.le,core.cmp.impls.PartialOrdU64.lt,
    core.borrow.Borrow.Blanket.borrow]
  by_cases h : v = 7#u64 <;> simp [h]

theorem many : bald_wasm_options.Options.multithreaded owning.opts = ok true := rfl
theorem all : bald_wasm_object.numbering.FinalInputs.impl.objects owning.inputs = ok owning.inputs.objects := by
  simp [bald_wasm_object.numbering.FinalInputs.impl.objects]

/-- A loader supplies only symbol 5. -/
theorem other_ (k : Key) : global owning.dynamic_got k = ok (if k = (0#usize,5#usize) then some 1#u32 else none) := by
  rw [show owning.dynamic_got = ⟨[((0#usize,5#usize),1#u32)],true⟩ from rfl,map_ _ _ _ (List.pairwise_singleton _ _)]
  by_cases h : k = (0#usize,5#usize)
  · simp [h]
  · simp [h,Ne.symm h]

theorem target0 : stores.Patcher.target_address owning bases (0#usize,0#usize) 0#i64 = ok (.Ok (.Absolute 0#u64)) := by
  obtain ⟨o,object_,here⟩ := symbol_
  have d := other_ (0#usize,0#usize)
  unfold global at d
  simp [stores.Patcher.target_address,d,all,object_,here 0#usize _ (by rw [symbols_]; rfl),lift,v0,core.option.Option.copied]
  decide +kernel

theorem target1 : stores.Patcher.target_address owning bases (0#usize,1#usize) 0#i64 = ok (.Ok (.BasePlus 8#u32 1028#u64)) := by
  obtain ⟨o,object_,here⟩ := symbol_
  have d := other_ (0#usize,1#usize)
  unfold global at d
  have sum : core.num.U64.wrapping_add 1028#u64 (IScalar.hcast .U64 0#i64) &&& owning.address_limit = 1028#u64 := by decide +kernel
  simp [stores.Patcher.target_address,d,all,object_,here 1#usize _ (by rw [symbols_]; rfl),lift,v1,symbol,core.option.Option.copied,
    show ¬ 0#usize = bases.own by decide +kernel,bald_wasm_object.object.Symbol.absolute,bald_wasm_object.object.Symbol.undefined,
    show (default : Std.U32) = 0#u32 from rfl,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,sum]
  rfl

theorem target2 : stores.Patcher.target_address owning bases (0#usize,2#usize) 0#i64 = ok (.Ok (.BasePlus 9#u32 5#u64)) := by
  obtain ⟨o,object_,here⟩ := symbol_
  have d := other_ (0#usize,2#usize)
  unfold global at d
  have sum : core.num.U64.wrapping_add 5#u64 (IScalar.hcast .U64 0#i64) &&& owning.address_limit = 5#u64 := by decide +kernel
  have direct : FunctionAddress.direct Patcher.direct_function.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64 false (owning.table_ids,3#u64) = ok (.Ok (.Slot 5#u64)) := by
    simp [FunctionAddress.direct,Patcher.direct_function.closure.Insts.CoreOpsFunctionFnOnceTupleOptionU64.call_once,show owning.table_ids = .Sparse [(3#u64, 5#u64), (4#u64, 6#u64)] from rfl,
      bald_wasm_values.values.TableIndices.get,hashbrown_1.map.HashMap.get,equivalent.Equivalent.Blanket.equivalent,core.borrow.Borrow.Blanket.borrow,
      core.option.Option.map,P.Insts.CoreOpsFunctionFnOnceTupleU64FunctionAddress.call_once,FunctionAddress.Slot.constructor,
      core.option.Option.Insts.AnyhowContextTNever.context]
  simp [stores.Patcher.target_address,d,all,object_,here 2#usize _ (by rw [symbols_]; rfl),lift,v2,symbol,core.option.Option.copied,Patcher.direct_function,stub_,
    direct,core.result.Result.Insts.CoreOpsTry.branch,FunctionAddress.relative,sum]
  rfl

/-! ## The lists of globals -/

def rows : List (Key × Std.U32) := [((0#usize,0#usize),6#u32),((0#usize,1#usize),2#u32),((0#usize,2#usize),3#u32),((0#usize,3#usize),4#u32),((0#usize,4#usize),7#u32),
  ((0#usize,5#usize),1#u32)]

theorem got_ (k : Key) : global owning.got k = ok ((rows.find? (·.1 = k)).map (·.2)) := map_ rows true k (by decide +kernel)

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem outer_ (k : Key) : alloc.collections.btree.map.BTreeMap.contains_key core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Key)
    (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) owning.dynamic_got k = ok (decide (k = (0#usize,5#usize))) := by
  have := other_ k
  simp only [global,alloc.collections.btree.map.BTreeMap.get] at this
  obtain ⟨x,h,e⟩ := PartialLoop.bound this
  simp only [alloc.collections.btree.map.BTreeMap.contains_key,h,bind_ok]
  cases x <;> by_cases k = (0#usize,5#usize) <;> simp_all

/-- The loop has the patcher field by field. -/
abbrev again : Patcher := { owning with
  address_limit := owning.address_limit, tls_base := owning.tls_base, tls_debug := owning.tls_debug, weak_start := owning.weak_start, weak_end := owning.weak_end }

/-- The start function also sets global 20, for another reason. -/
def before : alloc.vec.Vec Found := vec [(20#u32,.Absolute 0#u64)]
theorem before_ : before.val = [(20#u32,.Absolute 0#u64)] := Slice.from_val _ _

abbrev body := addresses.Patcher.global_addresses_loop.body owning owning.address_limit owning.tls_base owning.tls_debug owning.weak_start owning.weak_end bases

/-- What a round finds of symbol `i`. -/
macro "round" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [body,addresses.Patcher.global_addresses_loop.body,alloc.collections.btree.map.Iter.Insts.CoreIterTraitsIteratorIteratorPairSharedAKSharedAV.next,
    outer_,all,many,lift,symbol,core.option.Option.is_some_and,addresses.Patcher.global_addresses.closure.Insts.CoreOpsFunctionFnOnceTupleShared5U64Bool.call_once,
    core.result.Result.Insts.CoreOpsTry.branch,$ts,*])

theorem globals_ : ∃ out, addresses.Patcher.global_addresses owning bases before = ok (.Ok (),out) ∧
    out.val = [(20#u32,.Absolute 0#u64),(6#u32,.Absolute 0#u64),(2#u32,.BasePlus 8#u32 1028#u64),(3#u32,.BasePlus 9#u32 5#u64)] := by
  obtain ⟨o,object_,here⟩ := symbol_
  obtain ⟨a,pa,ia⟩ := pushes before (6#u32,.Absolute 0#u64) (by simp [before_])
  obtain ⟨b,pb,ib⟩ := pushes a (2#u32,.BasePlus 8#u32 1028#u64) (by simp [ia,before_])
  obtain ⟨c,pc,ic⟩ := pushes b (3#u32,.BasePlus 9#u32 5#u64) (by simp [ia,ib,before_])
  have t0 : stores.Patcher.target_address again bases (0#usize,0#usize) 0#i64 = _ := target0
  have t1 : stores.Patcher.target_address again bases (0#usize,1#usize) 0#i64 = _ := target1
  have t2 : stores.Patcher.target_address again bases (0#usize,2#usize) 0#i64 = _ := target2
  have st (v) : Patcher.is_stub again v = _ := stub_ v
  refine ⟨c,?_,by simp [ia,ib,ic,before_]⟩
  unfold addresses.Patcher.global_addresses addresses.Patcher.global_addresses_loop
  refine Eq.trans (bind_tc_ok _ _) ?_
  change loop (fun x => body x.1 x.2) (rows,before) = _
  refine go (y := (rows.drop 1,a)) ?_ (go (y := (rows.drop 2,b)) ?_ (go (y := (rows.drop 3,c)) ?_ (go (y := (rows.drop 4,c)) ?_ (go (y := (rows.drop 5,c)) ?_
    (go (y := (rows.drop 6,c)) ?_ (fin ?_))))))
  · round [rows,object_,here 0#usize _ (by rw [symbols_]; rfl),v0,t0,pa]
  · round [rows,object_,here 1#usize _ (by rw [symbols_]; rfl),v1,t1,pb]
  · round [rows,object_,here 2#usize _ (by rw [symbols_]; rfl),v2,t2,st,pc]
  · round [rows,object_,here 3#usize _ (by rw [symbols_]; rfl)]
  · round [rows,object_,here 4#usize _ (by rw [symbols_]; rfl),v4,st]
  · round [rows]
  · round [rows]

/-- Only symbol 3 is a thread-local of the module. -/
theorem places_ : ∃ out, addresses.Patcher.thread_addresses owning = ok out ∧ out.val = [(4#u32,4#u64)] := by
  obtain ⟨o,object_,here⟩ := symbol_
  have test : ∀ x ∈ rows, addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut owning x = ok (decide (x.1 = (0#usize,3#usize)),owning) := by
    intro x m
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_,all,object_,here 0#usize _ (by rw [symbols_]; rfl),lift,bald_wasm_object.object.Symbol.undefined]
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_,all,object_,here 1#usize _ (by rw [symbols_]; rfl),lift,bald_wasm_object.object.Symbol.undefined,symbol]; rfl
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_,all,object_,here 2#usize _ (by rw [symbols_]; rfl),lift,bald_wasm_object.object.Symbol.undefined,symbol]; rfl
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_,all,object_,here 3#usize _ (by rw [symbols_]; rfl),lift,bald_wasm_object.object.Symbol.undefined]
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_,all,object_,here 4#usize _ (by rw [symbols_]; rfl),lift,bald_wasm_object.object.Symbol.undefined,symbol]; rfl
    · simp [addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool.call_mut,many,outer_]
  have four : (1044#u64 - 1040#u64 : Result Std.U64) = ok 4#u64 := by
    obtain ⟨n,run,is,_⟩ := Straight.result (U64.sub_bv_spec (x := 1044#u64) (y := 1040#u64) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
  have four' : Std.U64.wrapping_sub 1044#u64 1040#u64 = 4#u64 := by decide +kernel
  have item : addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut owning ((0#usize,3#usize),4#u32) = ok ((4#u32,4#u64),owning) := by
    simp [addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64.call_mut,bald_wasm_values.values.SymbolValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeU64.index,v3,core.option.Option.expect,
      show owning.tls_base = 1040#u64 from rfl]
    first | rw [four] | rw [four']
    simp [lift]
  have kept := (entries_yield rows).filter addresses.Patcher.thread_addresses.closure.Insts.CoreOpsFunctionFnMutTupleShared8PairShared3PairUsizeUsizeShared4U32Bool owning (fun x => decide (x.1 = (0#usize,3#usize))) test
  rw [show rows.filter (fun x => decide (x.1 = (0#usize,3#usize))) = [((0#usize,3#usize),4#u32)] by decide +kernel] at kept
  have mapped := kept.map addresses.Patcher.thread_addresses.closure_1.Insts.CoreOpsFunctionFnMutTuplePairShared3PairUsizeUsizeShared4U32PairU32U64 owning (fun _ => (4#u32,4#u64)) (by
    intro x m
    obtain rfl := List.mem_singleton.mp m
    exact item)
  obtain ⟨v,run,is⟩ := mapped.collect (by simp; scalar_tac)
  refine ⟨v,?_,is⟩
  unfold addresses.Patcher.thread_addresses
  refine Eq.trans (bind_tc_ok _ _) (Eq.trans (bind_tc_ok _ _) (Eq.trans (bind_tc_ok _ _) ?_))
  exact run

/-- The map is one, and no two symbols share a global. -/
def rank (r : Key) : Nat := r.1.val*2^64+r.2.val
theorem compares : alloc.collections.btree.map.Compares keyOrd rank := by
  have small : ∀ n : Std.Usize, n.val < 2^64 := fun n => by
    have : n.val ≤ Std.Usize.max := by scalar_tac
    rcases System.Platform.numBits_eq with e | e <;> simp [Std.Usize.max,Std.Usize.numBits,UScalarTy.numBits,e] at this <;> omega
  rintro ⟨a,b⟩ ⟨c,d⟩
  have := small b
  have := small d
  refine (cmp_ _ _).trans ?_
  refine congrArg ok ?_
  simp only [order,rank]
  rcases Nat.lt_trichotomy a.val c.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h,show compare (a.val*2^64+b.val) (c.val*2^64+d.val) = .lt from Nat.compare_eq_lt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_eq.mpr h,h]
    rcases Nat.lt_trichotomy b.val d.val with k | k | k
    · rw [Nat.compare_eq_lt.mpr k,Nat.compare_eq_lt.mpr (by omega)]; rfl
    · rw [Nat.compare_eq_eq.mpr k,Nat.compare_eq_eq.mpr (by omega)]; rfl
    · rw [Nat.compare_eq_gt.mpr k,Nat.compare_eq_gt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_gt.mpr h,show compare (a.val*2^64+b.val) (c.val*2^64+d.val) = .gt from Nat.compare_eq_gt.mpr (by omega)]; rfl

theorem homed (same : Key → Key → Prop) (refl : ∀ k, same k k) : Homed owning same where
  sorted := ⟨rank,compares,show rows.Pairwise _ by decide +kernel⟩
  alike := by
    intro a b g ha hb _ _
    rw [find_ok (got_ _)] at ha hb
    obtain ⟨x,found,ex⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨y,found',ey⟩ := Option.map_eq_some_iff.mp hb
    have ea : x.1 = a := by simpa using List.find?_some found
    have eb : y.1 = b := by simpa using List.find?_some found'
    have : x = y := by
      have once : ∀ x ∈ rows, ∀ y ∈ rows, x.2 = y.2 → x = y := by decide +kernel
      exact once x (List.mem_of_find?_eq_some found) y (List.mem_of_find?_eq_some found') (ex.trans ey.symm)
    subst this ea eb
    exact refl _

theorem limit : WasmField.Limit false owning.address_limit := rfl

/-- The addresses in the order of the globals. -/
def sorted : List (Nat × WasmLink.Meaning.Computed) := [(2,.plus 8 1028),(3,.plus 9 5),(6,.absolute 0)]

/-- **The lists are complete, and each global is set once.** -/
theorem lists : ∃ out places sets, addresses.Patcher.global_addresses owning bases before = ok (.Ok (),out) ∧ addresses.Patcher.thread_addresses owning = ok places ∧
    (records owning id).Sets (loader owning bases) (fun t => ∃ k, t = row k) sets (places.val.map fun x => (x.1.val,x.2.val)) ∧ sets.Pairwise (·.1 ≠ ·.1) := by
  obtain ⟨out,run,is⟩ := globals_
  obtain ⟨places,run',is'⟩ := places_
  obtain ⟨settled,each⟩ := settles (front := [(20,.absolute 0)]) (new := [(6,.absolute 0),(2,.plus 8 1028),(3,.plus 9 5)]) (tail := sorted) (List.perm_append_comm (l₁ := [_,_]) (l₂ := [_])) (by decide +kernel) (by decide)
    (by decide +kernel)
  refine ⟨out,places,_,run,run',lists_ok (before := before) limit (homed _ fun k => .inl rfl) ?_ run' (fun _ h => h) ?_ ?_,each⟩
  · have pic : (records owning id).pic = true := by
      show (look (bald_wasm_output_kind.OutputKind.pic .Shared)).getD false = true
      simp [bald_wasm_output_kind.OutputKind.pic,bald_wasm_output_kind.OutputKind.shared]
    rw [pic]
    refine ⟨out,run,?_⟩
    rw [is]
    exact settled
  · intro x m k g h _
    rw [before_] at m
    obtain rfl := List.mem_singleton.mp m
    rw [find_ok (got_ k)] at h
    obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have : ∀ y ∈ rows, y.2 ≠ 20#u32 := by decide +kernel
    exact this y (List.mem_of_find?_eq_some found)
  · intro x m own n is
    have plain {t} (h : ((records owning id).symbol (row t)).marked = false) (own : Own owning id t = true) : False := by
      simp [Own,WasmLink.Meaning.Records.apart,h] at own
    change x ∈ rows at m
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (plain (by decide +kernel) own).elim
    · exact (plain (by decide +kernel) own).elim
    · exact (plain (by decide +kernel) own).elim
    · have : (records owning id).value (row (0#usize,3#usize)) = some 1044 := by
        show (find (bald_wasm_values.values.SymbolValues.get owning.values (key (row (0#usize,3#usize))))).map (·.val) = _
        rw [key_row,find_ok v3]; rfl
      rw [this] at is
      cases is
      decide +kernel
    · exact (plain (by decide +kernel) own).elim
    · exact (plain (by decide +kernel) own).elim

#print axioms lists
end WasmAddressesExample
