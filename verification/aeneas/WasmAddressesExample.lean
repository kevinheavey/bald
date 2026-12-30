import WasmPatchCases
import WasmPatchKeep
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

/-- Only the start function knows these three, the thread-local is each thread's, and the function that traps is null. -/
theorem late_ : (∀ i ∈ [0#usize,1#usize,2#usize], addresses.Patcher.late owning (0#usize,i) = ok true) ∧
    ∀ i ∈ [3#usize,4#usize], addresses.Patcher.late owning (0#usize,i) = ok false := by
  obtain ⟨o,object_,here⟩ := symbol_
  constructor
  · intro i m
    fin_cases m
    · simp [addresses.Patcher.late,all,object_,here 0#usize _ (by rw [symbols_]; rfl),many,lift,v0,core.option.Option.is_some_and]
    · simp [addresses.Patcher.late,all,object_,here 1#usize _ (by rw [symbols_]; rfl),many,lift,symbol]
    · simp [addresses.Patcher.late,all,object_,here 2#usize _ (by rw [symbols_]; rfl),many,lift,v2,core.option.Option.is_some_and,symbol,
        addresses.Patcher.late.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once,stub_]
  · intro i m
    fin_cases m
    · simp [addresses.Patcher.late,all,object_,here 3#usize _ (by rw [symbols_]; rfl),many,lift]
    · simp [addresses.Patcher.late,all,object_,here 4#usize _ (by rw [symbols_]; rfl),many,lift,v4,core.option.Option.is_some_and,symbol,
        addresses.Patcher.late.closure.Insts.CoreOpsFunctionFnOnceTupleShared3U64Bool.call_once,stub_]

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

theorem home_ {k : Key} {g : Std.U32} (h : (rows.find? (·.1 = k)).map (·.2) = some g) :
    alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index core.alloc.AllocatorCloneGlobal
      (core.borrow.Borrow.Blanket Key) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize)
      owning.got k = ok g := by
  have := got_ k
  unfold global at this
  unfold alloc.collections.btree.map.BTreeMap.Insts.CoreOpsIndexIndexShared0QV.index
  rw [this,h]; simp

theorem pushes {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < 100) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] :=
  Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))

theorem owned_ : owned.val = [(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize),(0#usize,0#usize),(0#usize,4#usize)] := Slice.from_val _ _

/-- The symbol in place `i`. -/
theorem next_ (i : Nat) (x : Key) (h : owned.val[i]? = some x) : core.slice.iter.IteratorSliceIter.next (⟨owned,i⟩ : core.slice.iter.Iter _) = ok (some x,⟨owned,i+1⟩) := by
  rw [next_row,h]

/-- The loop has the patcher field by field. -/
abbrev again : Patcher := { owning with
  address_limit := owning.address_limit, tls_base := owning.tls_base, tls_debug := owning.tls_debug, weak_start := owning.weak_start, weak_end := owning.weak_end }

theorem globals_ : ∃ out, addresses.Patcher.global_addresses owning bases owned = ok (.Ok out) ∧
    out.val = [(2#u32,.BasePlus 8#u32 1028#u64),(3#u32,.BasePlus 9#u32 5#u64),(6#u32,.Absolute 0#u64)] := by
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) (2#u32,bald_wasm_shared.shared.Address.BasePlus 8#u32 1028#u64) (by simp)
  obtain ⟨b,pb,ib⟩ := pushes a (3#u32,.BasePlus 9#u32 5#u64) (by simp [ia])
  obtain ⟨c,pc,ic⟩ := pushes b (6#u32,.Absolute 0#u64) (by simp [ia,ib])
  refine ⟨c,?_,by simp [ia,ib,ic]⟩
  unfold addresses.Patcher.global_addresses addresses.Patcher.global_addresses_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine go (y := ((⟨owned,1⟩ : core.slice.iter.Iter _),a)) ?_ (go (y := ((⟨owned,2⟩ : core.slice.iter.Iter _),b)) ?_
    (go (y := ((⟨owned,3⟩ : core.slice.iter.Iter _),b)) ?_ (go (y := ((⟨owned,4⟩ : core.slice.iter.Iter _),c)) ?_
      (go (y := ((⟨owned,5⟩ : core.slice.iter.Iter _),c)) ?_ (fin ?_)))))
  · simp only [addresses.Patcher.global_addresses_loop.body,next_ 0 _ (by rw [owned_]; rfl),bind_ok,uncurry,late_.1 1#usize (by simp),ite_true,
      home_ (k := (0#usize,1#usize)) (g := 2#u32) (by decide +kernel),show stores.Patcher.target_address again bases (0#usize,1#usize) 0#i64 = _ from target1,core.result.Result.Insts.CoreOpsTry.branch,pa]
  · simp only [addresses.Patcher.global_addresses_loop.body,next_ 1 _ (by rw [owned_]; rfl),bind_ok,uncurry,late_.1 2#usize (by simp),ite_true,
      home_ (k := (0#usize,2#usize)) (g := 3#u32) (by decide +kernel),show stores.Patcher.target_address again bases (0#usize,2#usize) 0#i64 = _ from target2,core.result.Result.Insts.CoreOpsTry.branch,pb]
  · simp only [addresses.Patcher.global_addresses_loop.body,next_ 2 _ (by rw [owned_]; rfl),bind_ok,uncurry,late_.2 3#usize (by simp),Bool.false_eq_true,ite_false]
  · simp only [addresses.Patcher.global_addresses_loop.body,next_ 3 _ (by rw [owned_]; rfl),bind_ok,uncurry,late_.1 0#usize (by simp),ite_true,
      home_ (k := (0#usize,0#usize)) (g := 6#u32) (by decide +kernel),show stores.Patcher.target_address again bases (0#usize,0#usize) 0#i64 = _ from target0,core.result.Result.Insts.CoreOpsTry.branch,pc]
  · simp only [addresses.Patcher.global_addresses_loop.body,next_ 4 _ (by rw [owned_]; rfl),bind_ok,uncurry,late_.2 4#usize (by simp),Bool.false_eq_true,ite_false]
  · simp only [addresses.Patcher.global_addresses_loop.body,next_row,show owned.val[5]? = none by rw [owned_]; rfl,bind_ok,uncurry]

theorem places_ : ∃ out, addresses.Patcher.thread_addresses owning owned = ok out ∧ out.val = [(4#u32,4#u64)] := by
  obtain ⟨o,object_,here⟩ := symbol_
  obtain ⟨a,pa,ia⟩ := pushes (alloc.vec.Vec.new _) (4#u32,4#u64) (by simp)
  refine ⟨a,?_,by simp [ia]⟩
  unfold addresses.Patcher.thread_addresses addresses.Patcher.thread_addresses_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,many,ite_true]
  have four : (1044#u64 - 1040#u64 : Result Std.U64) = ok 4#u64 := by
    obtain ⟨n,run,is,_⟩ := Straight.result (U64.sub_bv_spec (x := 1044#u64) (y := 1040#u64) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (by simpa using is))
  have four' : Std.U64.wrapping_sub 1044#u64 1040#u64 = 4#u64 := by decide +kernel
  have other (i : Nat) (k : Std.Usize) (h : owned.val[i]? = some (0#usize,k)) {s} (at_ : symbols.val[k.val]? = some s) (plain : s.flags.val &&& 256 = 0) (w) :
      addresses.Patcher.thread_addresses_loop.body owning owning.tls_base ⟨owned,i⟩ w = ok (cont (⟨owned,i+1⟩,w)) := by
    simp [addresses.Patcher.thread_addresses_loop.body,next_ i _ h,all,object_,here k s at_,lift,plain]
  refine go (y := ((⟨owned,1⟩ : core.slice.iter.Iter _),alloc.vec.Vec.new _)) ?_ (go (y := ((⟨owned,2⟩ : core.slice.iter.Iter _),alloc.vec.Vec.new _)) ?_
    (go (y := ((⟨owned,3⟩ : core.slice.iter.Iter _),a)) ?_ (go (y := ((⟨owned,4⟩ : core.slice.iter.Iter _),a)) ?_
      (go (y := ((⟨owned,5⟩ : core.slice.iter.Iter _),a)) ?_ (fin ?_)))))
  · exact other 0 _ (by rw [owned_]; rfl) (by rw [symbols_]; rfl) (by decide +kernel) _
  · exact other 1 _ (by rw [owned_]; rfl) (by rw [symbols_]; rfl) (by decide +kernel) _
  · simp only [addresses.Patcher.thread_addresses_loop.body]
    simp [next_ 2 _ (by rw [owned_]; rfl),all,object_,here 3#usize _ (by rw [symbols_]; rfl),lift,home_ (k := (0#usize,3#usize)) (g := 4#u32) (by decide +kernel),
      bald_wasm_object.object.Symbol.undefined,bald_wasm_values.values.SymbolValues.Insts.CoreOpsIndexIndexShared0PairUsizeUsizeU64.index,v3,core.option.Option.expect,
      show owning.tls_base = 1040#u64 from rfl]
    first | rw [four] | rw [four']
    simp [pa]
  · exact other 3 _ (by rw [owned_]; rfl) (by rw [symbols_]; rfl) (by decide +kernel) _
  · exact other 4 _ (by rw [owned_]; rfl) (by rw [symbols_]; rfl) (by decide +kernel) _
  · simp only [addresses.Patcher.thread_addresses_loop.body,next_row,show owned.val[5]? = none by rw [owned_]; rfl,bind_ok,uncurry]

theorem homed (same : Key → Key → Prop) (refl : ∀ k, same k k) : Homed owning same owned.val where
  own := by
    intro k m
    rw [owned_] at m
    unfold outer
    rw [find_ok (other_ k),ite_eq_right (by rintro rfl; simp at m)]; rfl
  there := by
    intro k g h o
    refine ⟨k,?_,h⟩
    rw [find_ok (got_ k)] at h
    obtain ⟨x,found,_⟩ := Option.map_eq_some_iff.mp h
    have m := List.mem_of_find?_eq_some found
    have e : x.1 = k := by simpa using List.find?_some found
    subst e
    unfold outer at o
    rw [find_ok (other_ _)] at o
    rw [owned_]
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> first | decide +kernel | simp at o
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
  order := by
    have : owned.val.Pairwise fun a b => ∀ g h, (rows.find? (·.1 = a)).map (·.2) = some g → (rows.find? (·.1 = b)).map (·.2) = some h → g.val < h.val := by
      rw [owned_]
      have facts : [(0#usize,1#usize),(0#usize,2#usize),(0#usize,3#usize),(0#usize,0#usize),(0#usize,4#usize)].Pairwise fun a b : Key =>
          ((rows.find? (·.1 = a)).map (·.2.val)).getD 0 < ((rows.find? (·.1 = b)).map (·.2.val)).getD 0 := by decide +kernel
      refine facts.imp fun {a b} lt g h ga hb => ?_
      obtain ⟨x,fx,rfl⟩ := Option.map_eq_some_iff.mp ga
      obtain ⟨y,fy,rfl⟩ := Option.map_eq_some_iff.mp hb
      simpa [fx,fy] using lt
    refine this.imp fun {a b} h g g' ga gb => h g g' ?_ ?_
    · rwa [find_ok (got_ _)] at ga
    · rwa [find_ok (got_ _)] at gb

theorem limit : WasmField.Limit false owning.address_limit := rfl

/-- **Each global is once in the list.** -/
theorem once : ∃ out, addresses.Patcher.global_addresses owning bases owned = ok (.Ok out) ∧ (out.val.map sight).Pairwise fun a b => a.1 < b.1 := by
  obtain ⟨out,run,is⟩ := globals_
  exact ⟨out,run,once_ok limit (homed Eq fun _ => rfl) run⟩

/-- **The lists are complete.** The start function also sets global 20, for another reason. -/
theorem lists : ∃ out places, addresses.Patcher.global_addresses owning bases owned = ok (.Ok out) ∧ addresses.Patcher.thread_addresses owning owned = ok places ∧
    (records owning id).Sets (loader owning bases) (fun t => ∃ k ∈ owned.val, t = row k) ((20,.absolute 0) :: out.val.map sight) (places.val.map fun x => (x.1.val,x.2.val)) := by
  obtain ⟨out,run,is⟩ := globals_
  obtain ⟨places,run',is'⟩ := places_
  refine ⟨out,places,run,run',lists_ok (front := [(20,.absolute 0)]) limit (homed _ fun k => ?_) ?_ run' ?_ ?_ ?_⟩
  · exact .inl rfl
  · have pic : (records owning id).pic = true := by
      show (look (bald_wasm_output_kind.OutputKind.pic .Shared)).getD false = true
      simp [bald_wasm_output_kind.OutputKind.pic,bald_wasm_output_kind.OutputKind.shared]
    rw [pic]
    exact ⟨out,run,rfl⟩
  · rintro t ⟨k,_,rfl⟩; exact ⟨k,rfl⟩
  · intro x m k g h _
    simp only [List.mem_singleton] at m
    subst m
    rw [find_ok (got_ k)] at h
    obtain ⟨y,found,rfl⟩ := Option.map_eq_some_iff.mp h
    have : ∀ y ∈ rows, y.2.val ≠ 20 := by decide +kernel
    exact this y (List.mem_of_find?_eq_some found)
  · intro k m own n is
    rw [owned_] at m
    have plain {t} (h : ((records owning id).symbol (row t)).marked = false) (own : Own owning id t = true) : False := by
      simp [Own,WasmLink.Meaning.Records.apart,h] at own
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl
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

/-! ## Names of custom sections -/

/-- With `--strip-debug`, this one goes. -/
theorem keeps_debug : ∃ b, bald_wasm_options.Options.keep_custom {options with sections := .StripDebug false} (toStr ".debug_info") = ok b ∧
    b = !(".debug_info" == ".llvmbc" || ".debug_info" == ".llvmcmd" || (WasmLink.Strip.debug != .nothing && ".debug_info".startsWith ".debug_")) := by
  have strips : bald_wasm_output_kind.link.Sections.strips_debug (.StripDebug false) = ok true := by
    simp [bald_wasm_output_kind.link.Sections.strips_debug,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_wasm_output_kind.link.Sections.Insts.CoreCmpPartialEqSections.eq,Discriminant.read_discriminant,
      bald_wasm_output_kind.link.Sections.read_discriminant]
  have named : WasmCustomNames.Named ".debug_info" (toStr ".debug_info") := by
    unfold WasmCustomNames.Named
    rw [WasmCustomNames.literal_utf8]
    decide +kernel
  have run : ∃ b, bald_wasm_options.Options.keep_custom {options with sections := .StripDebug false} (toStr ".debug_info") = ok b := by
    simp [bald_wasm_options.Options.keep_custom,strips,named.starts (k := ".debug_") (by decide +kernel)]
    split_ifs <;> simp
  obtain ⟨b,run⟩ := run
  exact ⟨b,run,WasmPatchKeep.keep_ok (strip := .debug) named strips run⟩

#print axioms once
#print axioms lists
#print axioms keeps_debug
end WasmAddressesExample
