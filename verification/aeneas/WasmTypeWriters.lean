import WasmTypeMerge

/-! Table types, a file's whole type section with every index moved, and the
order in which the output's types are written. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_types LinkBytes WasmTypeKeys WasmTypeGroups WasmTypeMerge
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator.Yields.ofSlice)
namespace WasmTypeWriters

/-! ### Table types -/

/-- The reference's type of a table. Bald's tables are never shared. -/
def table (t : table_type.TableType) : WasmLink.TableType where
  element := WasmValues.value t.element
  limits := { min := t.minimum.val, max := t.maximum.map (·.val), shared := false, wide := t.wide, page := none }

private theorem unsigned_same : @bald_wasm_types.bald_binary_write.write_uleb128 = @_root_.bald_binary_write.write_uleb128 := rfl

private theorem element_same : @bald_wasm_types.bald_wasm_value_types.write_value = @_root_.bald_wasm_value_types.write_value := rfl

theorem table_type_put (out : Buffer) (t : table_type.TableType) (packed : WasmValues.Packed t.element) :
    Puts out (WasmLink.Tables.tableType.put (table t)) (table_type.TableType.write t out) := by
  change Puts out (WasmLink.Tables.valType.put (WasmValues.value t.element) ++ WasmLink.Tables.limits.put (table t).limits) _
  refine (WasmValues.write_value_put out t.element packed).bind fun w => ?_
  have number (w : Buffer) (n : Std.U64) : Puts w (CoreLink.putUnsigned n.val) (bald_wasm_types.bald_binary_write.write_uleb128 w n) := by
    rw [unsigned_same]; exact LebPut.write_uleb128_put w n
  have flag (n : Std.U32) (h : n.val < 128) : Puts w (CoreLink.single (.ofNat n.val)) (bald_wasm_types.bald_wasm_binary.binary.uint w n) := by
    have := WasmBytes.uint_put w n
    rwa [show Codec.u32.put n.val = CoreLink.putUnsigned n.val from rfl,CoreLink.putUnsigned,ite_eq_left h] at this
  have flags (a b : Bool) : Puts w (CoreLink.single (.ofNat (a.toNat + 4 * b.toNat))) (bald_wasm_types.bald_wasm_binary.binary.uint w
      (core.convert.num.FromU32Bool.from a ||| (⟨(core.convert.num.FromU32Bool.from b).bv <<< 2⟩ : Std.U32))) := by
    have value : (core.convert.num.FromU32Bool.from a ||| (⟨(core.convert.num.FromU32Bool.from b).bv <<< 2⟩ : Std.U32)).val =
        a.toNat + 4 * b.toNat := by cases a <;> cases b <;> rfl
    have := flag _ (by rw [value]; cases a <;> cases b <;> decide)
    rwa [value] at this
  obtain ⟨element,wide,min,max⟩ := t
  cases max <;> cases wide <;>
    straight [core.option.Option.is_some] <;>
    simp only [table,WasmLink.Tables.limits,Codec.choice,Codec.byte,WasmLink.Tables.Limits.flags,Codec.form,Codec.pair,
      Codec.optional,Codec.const,Codec.u32,Codec.unsigned,Option.map,Option.isSome]
  · simpa using (flags false false).bind fun w => number w min
  · simpa using (flags false true).bind fun w => number w min
  · next max => simpa using (flags true false).bind fun w => (number w min).bind fun w => number w max
  · next max => simpa using (flags true true).bind fun w => (number w min).bind fun w => number w max

/-! ### A type section with moved indices -/

private theorem range_get (base n i j : Nat) (h : ((List.range' base n).toArray)[i]? = some j) : i < n ∧ j = i + base := by
  simp only [List.getElem?_toArray] at h
  obtain ⟨inside,h⟩ := List.getElem?_eq_some_iff.mp h
  simp at inside h
  omega

private theorem moved (base n : Nat) (is js : List Nat)
    (found : is.map ((List.range' base n).toArray[·]?) = js.map some) : js = is.map (· + base) ∧ ∀ i ∈ is, i < n := by
  induction is generalizing js with
  | nil => cases js <;> [simp; cases found]
  | cons i is ih =>
    cases js with
    | nil => cases found
    | cons j js =>
      simp only [List.map_cons,List.cons.injEq] at found
      obtain ⟨a,b⟩ := range_get _ _ _ _ found.1
      obtain ⟨c,d⟩ := ih js found.2
      exact ⟨by rw [c,b]; rfl,by simpa using ⟨a,d⟩⟩

private theorem section_loop (base : Std.U32) (all_ : Nat) (few : base.val + all_ ≤ 2 ^ 32) (ts us : List WasmLink.FuncType) (gs : List types.Group)
    (iter : core.slice.iter.Iter types.Group) (run : (core.iter.traits.iterator.IteratorSliceIter types.Group).Yields iter gs)
    (n : gs.length = ts.length)
    (holds : ∀ (i : Nat) (g : types.Group) (t : WasmLink.FuncType), gs[i]? = some g → ts[i]? = some t → ∃ k, Holds g k t)
    (renamed : ts.mapM (WasmLink.Tables.rename (List.range' base.val all_).toArray) = .ok us) (out : Buffer)
    (room : out.val.length + (putAll WasmLink.Tables.funcType.put us).size ≤ Std.Usize.max) :
    ∃ w, types.InputTypes.shifted_section_loop iter base out = ok (.Ok w) ∧
      bytes w.val = bytes out.val ++ putAll WasmLink.Tables.funcType.put us := by
  induction ts generalizing us gs iter out with
  | nil =>
    cases gs <;> [skip; cases n]
    cases run with | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    cases renamed
    refine ⟨out,?_,by simp⟩
    unfold types.InputTypes.shifted_section_loop
    rw [loop.eq_def]
    simp only [types.InputTypes.shifted_section_loop.body,stop,bind_ok,uncurry]
  | cons t ts ih =>
    cases gs with
    | nil => cases n
    | cons g gs =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [List.mapM_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at renamed
    split at renamed
    · cases renamed
    next u first =>
    split at renamed
    · cases renamed
    next us others =>
    cases renamed
    obtain ⟨k,hold⟩ := holds 0 g t rfl rfl
    obtain ⟨js,found,rfl⟩ := rename_shape _ _ _ first
    obtain ⟨rfl,below⟩ := moved _ _ _ _ found
    rw [CoreLink.putAll_cons,ByteArray.size_append] at room
    suffices ∃ w, types.InputTypes.shifted_section_loop.body base iter out = ok (.cont (after,w)) ∧
        bytes w.val = bytes out.val ++ WasmLink.Tables.funcType.put (shape t ((refs (all t)).map (· + base.val))) by
      obtain ⟨w,body,wrote⟩ := this
      obtain ⟨z,more,end_⟩ := ih us gs after rest (by simpa using n) (fun i g t a b => holds (i + 1) g t a b) others w
        (by have := grown wrote; omega)
      refine ⟨z,?_,by rw [end_,wrote,CoreLink.putAll_cons,ByteArray.append_assoc]⟩
      unfold types.InputTypes.shifted_section_loop
      rw [loop.eq_def]
      exact (Straight.pass body _).trans more
    cases moves : g.relocates with
    | false =>
      have flat : refs (all t) = [] := by simpa using hold.relocates.symm.trans moves
      have code : bytes (alloc.vec.Vec.deref g.shape).val = WasmLink.Tables.funcType.put (shape t ((refs (all t)).map (· + base.val))) := by
        rw [deref_val,hold.shape,outline,flat]; rfl
      obtain ⟨w,put,wrote⟩ := Puts.extend out (alloc.vec.Vec.deref g.shape) (by rw [code]; omega)
      refine ⟨w,?_,by rw [wrote,code]⟩
      simp only [types.InputTypes.shifted_section_loop.body,step,bind_ok,uncurry,moves,Bool.false_eq_true,ite_false,put]
    | true =>
      obtain ⟨f,one,good,ft⟩ := hold.member
      have names := names_shifted (refs (all t)) base fun i m => by have := below i m; omega
      obtain ⟨v,encode,code⟩ := encode_group_put _ (alloc.vec.Vec.deref g.members) f ((deref_val _).trans one) good _ _ _
        (by rw [ft]; exact names) (by
          intro j m
          obtain ⟨i,at_,rfl⟩ := List.mem_map.mp m
          have := below i at_
          omega)
      rw [ft] at code
      have fits : (out.val ++ v.val).length ≤ Std.Usize.max := by
        rw [List.length_append,← bytes_size v.val,code]; omega
      refine ⟨alloc.vec.Vec.from (out.val ++ v.val) fits,?_,by rw [alloc.vec.Vec.from_val,bytes_append,code]⟩
      · simp only [types.InputTypes.shifted_section_loop.body,step,bind_ok,uncurry,moves,ite_true,encode,
          core.result.Result.Insts.CoreOpsTry.branch,alloc.vec.Vec.extend_vec out v fits]

/-- The type section of a file whose types all move up by `base`. -/
theorem shifted_section_put (input : types.InputTypes) (file us : List WasmLink.FuncType) (reads : Reads input file)
    (base : Std.U32) (few : base.val + file.length ≤ 2 ^ 32) (small : file.length < 2 ^ 32)
    (renamed : file.mapM (WasmLink.Tables.rename (List.range' base.val file.length).toArray) = .ok us)
    (room : (WasmLink.Tables.funcType.vec.put us.toArray).size ≤ Std.Usize.max) :
    ∃ w, types.InputTypes.shifted_section input base = ok (.Ok w) ∧ bytes w.val = WasmLink.Tables.funcType.vec.put us.toArray := by
  have same : us.length = file.length := by
    clear * - renamed
    generalize (List.range' base.val file.length).toArray = p at renamed
    induction file generalizing us with
    | nil => cases renamed; rfl
    | cons t ts ih =>
      simp only [List.mapM_cons,Bind.bind,Except.bind,Pure.pure,Except.pure] at renamed
      split at renamed
      · cases renamed
      split at renamed
      · cases renamed
      next us others => cases renamed; simp [ih us others]
  have put : WasmLink.Tables.funcType.vec.put us.toArray = Codec.u32.put us.length ++ putAll WasmLink.Tables.funcType.put us := by
    simp [Codec.vec,Codec.u32,Codec.unsigned]
  rw [put] at room ⊢
  rw [ByteArray.size_append] at room
  have count : (UScalar.cast .U32 (alloc.vec.Vec.len input.groups)).val = us.length := by
    rw [UScalar.cast_val_eq,same,← reads.1]
    exact Nat.mod_eq_of_lt (by change input.groups.val.length < 2 ^ 32; rw [reads.1]; exact small)
  obtain ⟨i,each,yields⟩ := shared input.groups
  obtain ⟨w,first,wrote⟩ := WasmBytes.uint_put (alloc.vec.Vec.new Std.U8) (UScalar.cast .U32 (alloc.vec.Vec.len input.groups))
    (by rw [count]; change 0 + _ ≤ _; omega)
  rw [count] at wrote
  have wrote : bytes w.val = Codec.u32.put us.length := wrote.trans ByteArray.empty_append
  obtain ⟨z,run,rest⟩ := section_loop base file.length few file us input.groups.val i yields reads.1
    (fun i g t a b => ⟨i,reads.2 i g t a b⟩) renamed w (by rw [← bytes_size w.val,wrote]; omega)
  refine ⟨z,?_,by rw [rest,wrote]⟩
  simp only [types.InputTypes.shifted_section,lift,bind_ok,uint_same,first,each]
  exact run

/-! ### The order of the output's types -/

/-- The mark of a type that has no place yet. -/
def Free (n : Std.U32) : Prop := n.val = 2 ^ 32 - 1

instance : DecidablePred Free := fun _ => inferInstanceAs (Decidable (_ = _))

/-- `inverse` says where each type stands in `order`. -/
structure Ordered (o : types.FlatOrder) : Prop where
  few : o.inverse.val.length < 2 ^ 32
  placed : ∀ (t : Nat) (k : Std.U32), o.inverse.val[t]? = some k → ¬Free k → (o.order.val[k.val]?).map (·.val) = some t
  known : ∀ (k : Nat) (t : Std.U32), o.order.val[k]? = some t → ∃ i, o.inverse.val[t.val]? = some i ∧ i.val = k ∧ ¬Free i
  count : o.order.val.length + o.inverse.val.countP (fun k => decide (Free k)) = o.inverse.val.length

theorem flat_order_ordered (g : types.TypeGroups) (few : (show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g).val.length < 2 ^ 32) :
    ∃ o, types.TypeGroups.flat_order g = ok o ∧ Ordered o ∧ o.order.val = [] ∧
      o.inverse.val.length = (show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g).val.length := by
  obtain ⟨v,run,all_,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU32 core.num.U32.MAX
    (alloc.vec.Vec.len (show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g)) rfl)
  have size : v.val.length = (show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g).val.length := by rw [all_]; simp
  have free (k : Std.U32) (m : k ∈ v.val) : Free k := by rw [all_] at m; rw [List.eq_of_mem_replicate m]; rfl
  refine ⟨⟨alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len (show alloc.vec.Vec (alloc.vec.Vec Std.U8) from g)),v⟩,
    Straight.pass run _,⟨by rw [size]; exact few,fun t k at_ no => absurd (free k (List.mem_of_getElem? at_)) no,
      fun k t at_ => ?_,?_⟩,rfl,size⟩
  · cases at_
  · change 0 + _ = _
    rw [Nat.zero_add,List.countP_eq_length]
    exact fun k m => decide_eq_true (free k m)

/-- A type gets the next place, unless it has one. -/
theorem register_ordered (o : types.FlatOrder) (h : Ordered o) (t : Std.U32) (inside : t.val < o.inverse.val.length) :
    ∃ o', types.FlatOrder.register o t = ok o' ∧ Ordered o' ∧ o'.inverse.val.length = o.inverse.val.length ∧
      o'.order.val = if t ∈ o.order.val then o.order.val else o.order.val ++ [t] := by
  have cap := room32
  have wide := width t
  obtain ⟨⟨slot,back⟩,run,at_,put⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec o.inverse (UScalar.cast .Usize t)
    (by change _ < o.inverse.val.length; omega))
  have at_ : o.inverse.val[t.val]? = some slot := by
    rw [at_]; simp only [wide]; exact List.getElem?_eq_getElem inside
  have put (x : Std.U32) : (back x).val = o.inverse.val.set t.val x := by rw [put]; simp [wide]
  unfold types.FlatOrder.register
  simp only [lift,bind_ok,alloc.vec.Vec.index_mut_slice_index,run,uncurry]
  have max : core.num.U32.MAX.val = 2 ^ 32 - 1 := rfl
  by_cases free : Free slot
  · have new : slot = core.num.U32.MAX := UScalar.eq_of_val_eq (by rw [max]; exact free)
    have some_ : 0 < o.inverse.val.countP (fun k => decide (Free k)) :=
      List.countP_pos_iff.mpr ⟨slot,List.mem_of_getElem? at_,decide_eq_true free⟩
    have count := h.count
    have few := h.few
    obtain ⟨v,push,grew⟩ := Straight.result (alloc.vec.Vec.push_spec o.order t (by omega))
    have last : (UScalar.cast .U32 (alloc.vec.Vec.len o.order)).val = o.order.val.length := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by change o.order.val.length < 2 ^ 32; omega)
    have used : ¬Free (UScalar.cast .U32 (alloc.vec.Vec.len o.order)) := by unfold Free; rw [last]; omega
    have absent : t ∉ o.order.val := fun m => by
      obtain ⟨k,m⟩ := List.mem_iff_getElem?.mp m
      obtain ⟨i,a,-,b⟩ := h.known k t m
      rw [at_] at a
      cases a
      exact b free
    simp only [new,ite_true,push,bind_ok]
    refine ⟨_,rfl,⟨?_,?_,?_,?_⟩,?_,?_⟩
    · simp only [put,List.length_set]; exact few
    · intro u k a b
      simp only [put,List.getElem?_set] at a
      split at a
      · next e =>
        subst e
        cases a
        simp [grew,last]
      · have := h.placed u k a b
        obtain ⟨x,y,z⟩ := Option.map_eq_some_iff.mp this
        have := (List.getElem?_eq_some_iff.mp y).1
        simp only [grew]
        rw [List.getElem?_append_left this,y]
        exact congrArg some z
    · intro k u a
      simp only [grew] at a
      rw [List.getElem?_append] at a
      split at a
      · next inner =>
        obtain ⟨i,x,y,z⟩ := h.known k u a
        refine ⟨i,?_,y,z⟩
        simp only [put,List.getElem?_set]
        rw [ite_eq_right (fun e => absent (by
          have : u = t := UScalar.eq_of_val_eq e.symm
          rw [← this]; exact List.mem_of_getElem? a))]
        exact x
      · next outer =>
        obtain ⟨e,f⟩ := List.getElem?_eq_some_iff.mp a
        simp at e f
        subst f
        exact ⟨_,by simp [put,inside],by rw [last]; omega,used⟩
    · simp only [put,grew,List.length_append,List.length_set,List.length_singleton]
      have := List.countP_set (p := fun k => decide (Free k)) (l := o.inverse.val) (i := t.val)
        (a := UScalar.cast .U32 (alloc.vec.Vec.len o.order)) inside
      rw [this,(List.getElem?_eq_some_iff.mp at_).2]
      simp only [free,used,decide_true,decide_false,ite_true]
      simp
      omega
    · simp only [put,List.length_set]
    · rw [ite_eq_right absent]; exact grew
  · have old : ¬slot = core.num.U32.MAX := fun e => free (by rw [e]; exact max)
    obtain ⟨x,y,z⟩ := Option.map_eq_some_iff.mp (h.placed t.val slot at_ free)
    have : x = t := UScalar.eq_of_val_eq z
    subst this
    have same : back slot = o.inverse := alloc.vec.Vec.ext _ _ (by
      rw [put]
      obtain ⟨i,e⟩ := List.getElem?_eq_some_iff.mp at_
      rw [← e]; exact List.set_getElem_self i)
    simp only [old,ite_false,same]
    exact ⟨_,rfl,h,rfl,(ite_eq_left (List.mem_of_getElem? y)).symm⟩

private theorem complete_loop (xs : List Std.Usize) (iter : core.ops.range.Range Std.Usize)
    (run : (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize).Yields iter xs) (o : types.FlatOrder) (h : Ordered o)
    (inside : ∀ x ∈ xs, x.val < o.inverse.val.length) :
    ∃ o', types.FlatOrder.complete_loop iter o = ok o' ∧ Ordered o' ∧ o'.inverse.val.length = o.inverse.val.length ∧
      o.order.val <+: o'.order.val ∧ ∀ x ∈ xs, ∃ t ∈ o'.order.val, t.val = x.val := by
  induction xs generalizing iter o with
  | nil =>
    cases run with | nil stop =>
    have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = _ := stop
    refine ⟨o,?_,h,rfl,List.prefix_rfl,by simp⟩
    unfold types.FlatOrder.complete_loop
    rw [loop.eq_def]
    simp only [types.FlatOrder.complete_loop.body,stop,bind_ok,uncurry]
  | cons x xs ih =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.iter.range.IteratorRange.next core.iter.range.StepUsize iter = _ := step
    simp only [List.mem_cons,forall_eq_or_imp] at inside
    have few := h.few
    have same : (UScalar.cast .U32 x).val = x.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)
    obtain ⟨m,one,hm,size,order⟩ := register_ordered o h (UScalar.cast .U32 x) (by rw [same]; exact inside.1)
    obtain ⟨o',more,ho,size',before,others⟩ := ih _ rest m hm (by rw [size]; exact inside.2)
    have mine : o.order.val <+: m.order.val ∧ UScalar.cast .U32 x ∈ m.order.val := by
      rw [order]; split
      · next old => exact ⟨List.prefix_rfl,old⟩
      · exact ⟨List.prefix_append _ _,by simp⟩
    refine ⟨o',?_,ho,size'.trans size,mine.1.trans before,?_⟩
    · unfold types.FlatOrder.complete_loop at more ⊢
      rw [loop.eq_def]
      have body : types.FlatOrder.complete_loop.body iter o = ok (.cont (after,m)) := by
        simp only [types.FlatOrder.complete_loop.body,step,bind_ok,uncurry,lift,one]
      exact (Straight.pass body _).trans more
    · simp only [List.mem_cons,forall_eq_or_imp]
      exact ⟨⟨_,before.subset mine.2,same⟩,others⟩

/-- Every type without a place gets one after those that have one. -/
theorem complete_ordered (o : types.FlatOrder) (h : Ordered o) :
    ∃ o', types.FlatOrder.complete o = ok o' ∧ Ordered o' ∧ o'.inverse.val.length = o.inverse.val.length ∧
      o.order.val <+: o'.order.val ∧ ∀ t < o.inverse.val.length, ∃ u ∈ o'.order.val, u.val = t := by
  obtain ⟨xs,run,values⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize (alloc.vec.Vec.len o.inverse)
  have values : xs.map (·.val) = List.range' 0 o.inverse.val.length := values
  have inside (x : Std.Usize) (m : x ∈ xs) : x.val < o.inverse.val.length := by
    have : x.val ∈ xs.map (·.val) := List.mem_map_of_mem m
    rw [values] at this
    simpa using this
  obtain ⟨o',a,b,c,d,e⟩ := complete_loop xs _ run o h inside
  refine ⟨o',a,b,c,d,fun t less => ?_⟩
  have : t ∈ xs.map (·.val) := by rw [values]; simpa using less
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp this
  exact e x m

private theorem Ordered.nodup {o : types.FlatOrder} (h : Ordered o) : o.order.val.Nodup := by
  refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i j less inside same => ?_
  have some_ := List.getElem?_eq_getElem (l := o.order.val) (by omega : i < o.order.val.length)
  obtain ⟨a,x,y,-⟩ := h.known i _ some_
  obtain ⟨b,u,v,-⟩ := h.known j _ (same.symm.trans some_)
  rw [x] at u
  cases u
  omega

private theorem moves (gs : List (alloc.vec.Vec Std.U8)) (xs : List Std.U32) (unique : xs.Nodup)
    (iter : core.slice.iter.Iter Std.U32) (run : (core.iter.traits.iterator.IteratorSliceIter Std.U32).Yields iter xs)
    (now : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (inside : ∀ x ∈ xs, x.val < now.val.length) (same : ∀ x ∈ xs, now.val[x.val]? = gs[x.val]?) :
    ∃ ys, (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter Std.U32)
        types.TypeGroups.retain_in_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32VecU8).Yields ⟨iter,now⟩ ys ∧
      ys.map some = xs.map fun x => gs[x.val]? := by
  induction xs generalizing iter now with
  | nil =>
    cases run with | @nil _ after stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    refine ⟨[],.nil (t := ⟨after,now⟩) ?_,rfl⟩
    simp [core.iter.adapters.map.Map.next,stop]
  | cons x xs ih =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [List.mem_cons,forall_eq_or_imp] at inside same
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp unique
    have wide := width x
    obtain ⟨⟨v,back⟩,read,at_,put⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec now (UScalar.cast .Usize x)
      (by change _ < now.val.length; omega))
    have at_ : now.val[x.val]? = some v := by rw [at_]; simp only [wide]; exact List.getElem?_eq_getElem inside.1
    have put (y : alloc.vec.Vec Std.U8) : (back y).val = now.val.set x.val y := by rw [put]; simp [wide]
    have call : core.ops.function.FnMut.dropBack
        types.TypeGroups.retain_in_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32VecU8.call_mut now x =
        ok (v,back (alloc.vec.Vec.new Std.U8)) := by
      have take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) v = ok (v,alloc.vec.Vec.new Std.U8) :=
        Straight.pass rfl _
      simp only [core.ops.function.FnMut.dropBack,
        types.TypeGroups.retain_in_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1U32VecU8.call_mut,
        lift,bind_ok,alloc.vec.Vec.index_mut_slice_index,read,uncurry,take]
      exact Straight.pass rfl _
    have other (y : Std.U32) (m : y ∈ xs) : x.val ≠ y.val := fun e => fresh (UScalar.eq_of_val_eq e ▸ m)
    obtain ⟨ys,more,all_⟩ := ih unique after rest (back (alloc.vec.Vec.new Std.U8))
      (fun y m => by rw [put,List.length_set]; exact inside.2 y m)
      (fun y m => by rw [put,List.getElem?_set_ne (other y m)]; exact same.2 y m)
    refine ⟨v :: ys,.cons ?_ more,by simp only [List.map_cons,all_,← same.1,at_]⟩
    simp [core.iter.adapters.map.Map.next,step,call]

private theorem counted (xs : List Std.U32) (iter : core.slice.iter.Iter Std.U32)
    (run : (core.iter.traits.iterator.IteratorSliceIter Std.U32).Yields iter xs) (n : Std.Usize) (few : n.val + xs.length ≤ Std.Usize.max) :
    ∃ ps, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U32)).Yields ⟨iter,n⟩ ps ∧
      ps.map (fun p => (p.2,p.1.val)) = xs.zipIdx n.val := by
  induction xs generalizing iter n with
  | nil =>
    cases run with | @nil _ after stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    refine ⟨[],.nil (t := ⟨after,n⟩) ?_,rfl⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,stop]
  | cons x xs ih =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [List.length_cons] at few
    obtain ⟨m,add,-,next⟩ := Straight.plusSize n 1#usize (by change _ + 1 ≤ _; omega)
    have next : m.val = n.val + 1 := next
    obtain ⟨ps,more,all_⟩ := ih after rest m (by omega)
    refine ⟨(n,x) :: ps,.cons (t := ⟨after,m⟩) ?_ more,by simp only [List.map_cons,all_,List.zipIdx_cons,next]⟩
    change core.iter.adapters.enumerate.IteratorEnumerate.next _ _ = _
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,add]

/-- The types that have a place move there and the others go. The result
says how the indices changed, or nothing if they did not. -/
theorem retain_in_order_moves (g : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (o : types.FlatOrder) (h : Ordered o)
    (size : o.inverse.val.length = g.val.length) :
    ∃ r, ∃ g' : alloc.vec.Vec (alloc.vec.Vec Std.U8), types.TypeGroups.retain_in_order g o = ok (r,g') ∧
      g'.val.length = o.order.val.length ∧
      (∀ (t : Nat) (k : Std.U32), o.inverse.val[t]? = some k → ¬Free k → g'.val[k.val]? = g.val[t]?) ∧
      match r with
      | some map => map = o.inverse
      | none => ∀ (t : Nat) (k : Std.U32), o.inverse.val[t]? = some k → k.val = t := by
  have few := h.few
  have cap := room32
  have count := h.count
  have at_most : o.order.val.length ≤ g.val.length := by omega
  obtain ⟨i,each,yields⟩ : ∃ i, core.slice.Slice.iter (alloc.vec.Vec.deref o.order) = ok i ∧
      (core.iter.traits.iterator.IteratorSliceIter Std.U32).Yields i o.order.val := shared o.order
  have within (x : Std.U32) (m : x ∈ o.order.val) : x.val < g.val.length := by
    obtain ⟨k,m⟩ := List.mem_iff_getElem?.mp m
    obtain ⟨j,a,-⟩ := h.known k x m
    have := (List.getElem?_eq_some_iff.mp a).1
    omega
  obtain ⟨ys,moved_,all_⟩ := moves g.val o.order.val h.nodup i yields g within fun _ _ => rfl
  have length : ys.length = o.order.val.length := by simpa using congrArg List.length all_
  obtain ⟨v,collect,cv⟩ := moved_.collect (by omega)
  have same : (alloc.vec.Vec.len o.inverse) = alloc.vec.Vec.len g := UScalar.eq_of_val_eq size
  have take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault (alloc.vec.Vec Std.U8)) g = ok (g,alloc.vec.Vec.new _) := Straight.pass rfl _
  have result : v.val.length = o.order.val.length ∧
      (∀ (t : Nat) (k : Std.U32), o.inverse.val[t]? = some k → ¬Free k → v.val[k.val]? = g.val[t]?) := by
    refine ⟨by rw [cv,length],fun t k a b => ?_⟩
    obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp (h.placed t k a b)
    have here := congrArg (·[k.val]?) all_
    simp only [List.getElem?_map,at_,Option.map_some] at here
    rw [cv]
    obtain ⟨y,c,d⟩ := Option.map_eq_some_iff.mp here
    rw [c,d]
  unfold types.TypeGroups.retain_in_order
  simp only [same,massert,ite_true,bind_ok]
  by_cases full : alloc.vec.Vec.len o.order = alloc.vec.Vec.len g
  · have full_ : o.order.val.length = g.val.length := congrArg UScalar.val full
    obtain ⟨e,start,ei,en⟩ := Straight.result (core.iter.traits.iterator.Iterator.enumerate.trait_default.spec
      (core.iter.traits.iterator.IteratorSliceIter Std.U32) i)
    obtain ⟨ps,pairs,numbered⟩ := counted o.order.val i yields 0#usize (by change 0 + _ ≤ _; omega)
    have begin_ : e = ⟨i,0#usize⟩ := by cases e; simp only at ei en; rw [ei,en]
    let good (p : Std.Usize × Std.U32) : Bool := decide (p.2 = UScalar.cast .U32 p.1)
    obtain ⟨j,search,-⟩ := pairs.find (core.ops.function.FnMut.negate
      types.TypeGroups.retain_in_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U32Bool) () (fun p => !good p) (fun ⟨_,_⟩ _ => by
        simp [core.ops.function.FnMut.negate,
          types.TypeGroups.retain_in_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U32Bool.call_mut,lift,good])
    have every : core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorEnumerate
        (core.iter.traits.iterator.IteratorSliceIter Std.U32))
        types.TypeGroups.retain_in_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U32Bool e () =
        ok ((ps.find? fun p => !good p).isNone,j) := by
      rw [begin_]; exact Straight.pass search _
    simp only [full,ite_true,each,bind_ok,start,every,uncurry]
    cases none_ : (ps.find? fun p => !good p).isNone with
    | true =>
      have all_good : ∀ p ∈ ps, good p = true := by simpa using none_
      have straight_ (k : Nat) (x : Std.U32) (at_ : o.order.val[k]? = some x) : x.val = k := by
        have : (x,k) ∈ o.order.val.zipIdx 0 := by
          rw [List.mk_mem_zipIdx_iff_getElem?]; exact at_
        have : (x,k) ∈ ps.map (fun p => (p.2,p.1.val)) := by rw [numbered]; exact this
        obtain ⟨p,m,e⟩ := List.mem_map.mp this
        cases e
        have := of_decide_eq_true (all_good p m)
        rw [this,UScalar.cast_val_eq]
        have := (List.getElem?_eq_some_iff.mp at_).1
        exact Nat.mod_eq_of_lt (by change _ < 2 ^ 32; omega)
      have all_placed (t : Nat) (k : Std.U32) (a : o.inverse.val[t]? = some k) : k.val = t := by
        have used : ¬Free k := fun f => by
          have : 0 < o.inverse.val.countP (fun k => decide (Free k)) :=
            List.countP_pos_iff.mpr ⟨k,List.mem_of_getElem? a,decide_eq_true f⟩
          omega
        obtain ⟨x,at_,rfl⟩ := Option.map_eq_some_iff.mp (h.placed t k a used)
        exact (straight_ k.val x at_).symm
      exact ⟨none,g,rfl,full_.symm,fun t k a _ => by rw [all_placed t k a],all_placed⟩
    | false =>
      refine ⟨some o.inverse,v,?_,result.1,result.2,rfl⟩
      simp only [Bool.false_eq_true,ite_false,take,bind_ok,uncurry]
      exact (Straight.pass rfl _).trans (Straight.pass collect _)
  · refine ⟨some o.inverse,v,?_,result.1,result.2,rfl⟩
    simp only [full,ite_false,take,bind_ok,uncurry,each]
    exact (Straight.pass rfl _).trans (Straight.pass collect _)

#print axioms table_type_put
#print axioms shifted_section_put
#print axioms flat_order_ordered
#print axioms register_ordered
#print axioms complete_ordered
#print axioms retain_in_order_moves

end WasmTypeWriters
