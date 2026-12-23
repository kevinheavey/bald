import WasmTypeGroups

/-! The types of one file, found in the output or added to it. -/
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result bald_wasm_types LinkBytes WasmTypeKeys WasmTypeGroups
open CoreLink (Codec putAll)
open Aeneas.Std.core.iter.traits.iterator (Iterator.Yields.ofSlice)
namespace WasmTypeMerge

theorem width (i : Std.U32) : (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq]
  have : i.val < 2 ^ 32 := by scalar_tac
  have : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  exact Nat.mod_eq_of_lt (by omega)

private theorem top32 : 1000000 ≤ Std.U32.max := by scalar_tac

theorem room32 : 2 ^ 32 - 1 ≤ Std.Usize.max := by scalar_tac

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem shared {α : Type} (v : alloc.vec.Vec α) : ∃ i, alloc.vec.IntoIteratorSharedVec.into_iter v = ok i ∧
    (core.iter.traits.iterator.IteratorSliceIter α).Yields i v.val := by
  refine ⟨⟨alloc.vec.Vec.deref v,0⟩,rfl,?_⟩
  have := Iterator.Yields.ofSlice (alloc.vec.Vec.deref v) 0
  rwa [deref_val] at this

/-! ### New indices -/

private theorem names_relative (is : List Nat) (s : types.Relative) (below : ∀ i ∈ is, i < s.start.val)
    (few : s.dependencies.val.length + is.length < 2 ^ 32) :
    ∃ s' : types.Relative, Names types.Relative.Insts.Bald_wasm_rec_typesRemap s is
        (List.range' s.dependencies.val.length is.length) s' ∧
      s'.dependencies.val.map (·.val) = s.dependencies.val.map (·.val) ++ is ∧
      s'.relocates = (s.relocates || !is.isEmpty) := by
  induction is generalizing s with
  | nil => exact ⟨s,rfl,by simp,by simp⟩
  | cons i is ih =>
    simp only [List.mem_cons,forall_eq_or_imp,List.length_cons] at below few
    let n : Std.U32 := UScalar.ofNatCore i (by
      have := below.1
      have : s.start.val < 2 ^ 32 := by scalar_tac
      change i < 2 ^ 32
      omega)
    have nv : n.val = i := UScalar.ofNatCore_val_eq _
    have cap := room32
    obtain ⟨d,push,grew⟩ := Straight.result (alloc.vec.Vec.push_spec s.dependencies n (by omega))
    have size : d.val.length = s.dependencies.val.length + 1 := by rw [grew]; simp
    obtain ⟨s',names,deps,moved⟩ := ih { s with dependencies := d, relocates := true } below.2 (by simp only [size]; omega)
    refine ⟨s',?_,?_,by rw [moved]; simp⟩
    · rw [List.length_cons,List.range'_succ]
      refine ⟨_,UScalar.cast .U32 (alloc.vec.Vec.len s.dependencies),?_,?_,by simpa only [size] using names⟩
      · rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by change s.dependencies.val.length < 2 ^ 32; omega)
      · intro x h
        have same : x = n := UScalar.eq_of_val_eq (h.trans nv.symm)
        subst same
        have less : n < s.start := by change n.val < s.start.val; rw [nv]; exact below.1
        change types.Relative.Insts.Bald_wasm_rec_typesRemap.remap s n = _
        simp only [types.Relative.Insts.Bald_wasm_rec_typesRemap.remap,less,ite_true,lift,bind_ok,push]
    · rw [deps]
      simp only [grew,List.map_append,List.map_cons,List.map_nil,nv,List.append_assoc,List.singleton_append]

theorem names_shifted (is : List Nat) (base : Std.U32) (below : ∀ i ∈ is, i + base.val < 2 ^ 32) :
    Names types.Shifted.Insts.Bald_wasm_rec_typesRemap base is (is.map (· + base.val)) base := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons,forall_eq_or_imp] at below
    let y : Std.U32 := UScalar.ofNatCore (i + base.val) below.1
    refine ⟨base,y,UScalar.ofNatCore_val_eq _,fun x h => ?_,ih below.2⟩
    have sum : Std.U32.checked_add x base = some y := by
      have := Std.U32.checked_add_bv_spec x base
      split at this
      · next z e => rw [e]; exact congrArg some (UScalar.eq_of_val_eq (by rw [this.2.1,h]; exact (UScalar.ofNatCore_val_eq _).symm))
      · have : ¬x.val + base.val ≤ UScalar.max .U32 := by simpa using this
        have : x.val + base.val < 2 ^ 32 := by rw [h]; exact below.1
        scalar_tac
    change types.Shifted.Insts.Bald_wasm_rec_typesRemap.remap base x = _
    simp only [types.Shifted.Insts.Bald_wasm_rec_typesRemap.remap,lift,bind_ok,sum,
      core.option.Option.Insts.AnyhowContextTNever.context]

private theorem names_placed (is js : List Nat) (p : types.Placed) (whole : p.map.val.length = p.start.val)
    (found : is.map ((WasmValues.places p.map)[·]?) = js.map some) :
    Names types.Placed.Insts.Bald_wasm_rec_typesRemap p is js p := by
  induction is generalizing js with
  | nil => cases js <;> [rfl; cases found]
  | cons i is ih =>
    cases js with
    | nil => cases found
    | cons j js =>
      simp only [List.map_cons,List.cons.injEq] at found
      have here : (p.map.val[i]?).map (·.val) = some j := by simpa [WasmValues.places] using found.1
      obtain ⟨y,at_,yv⟩ := Option.map_eq_some_iff.mp here
      obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp at_
      refine ⟨p,y,yv,fun x h => ?_,ih js found.2⟩
      have less : x < p.start := by change x.val < p.start.val; omega
      have wide := width x
      obtain ⟨z,read,same⟩ := Straight.result (Slice.index_usize_spec p.map (UScalar.cast .Usize x) (by
        change _ < p.map.val.length; omega))
      have same : z = y := by
        rw [same,← at_]
        simp only [wide,h]
      change types.Placed.Insts.Bald_wasm_rec_typesRemap.remap p x = _
      simp only [types.Placed.Insts.Bald_wasm_rec_typesRemap.remap,less,ite_true,lift,bind_ok,read,same]

/-! ### One type of a file -/

/-- `g` holds the type `t`, which is number `start` in its file. -/
structure Holds (g : types.Group) (start : Nat) (t : WasmLink.FuncType) : Prop where
  member : ∃ f, g.members.val = [alone f] ∧ Good f ∧ func f = t
  start : g.start.val = start
  shape : bytes g.shape.val = WasmLink.Tables.funcType.put (outline t)
  dependencies : g.dependencies.val.map (·.val) = refs (all t)
  relocates : g.relocates = !(refs (all t)).isEmpty

theorem Holds.small {g : types.Group} {start : Nat} {t : WasmLink.FuncType} (h : Holds g start t) : Small t := by
  obtain ⟨f,-,good,rfl⟩ := h.member
  exact good.small

private theorem few_refs {t : WasmLink.FuncType} (h : Small t) : (refs (all t)).length ≤ 2000 := by
  have := (refs_small _ h.2.2).1
  have := h.1
  have := h.2.1
  have : (all t).length = t.params.length + t.results.length := by simp [all]
  omega

/-- The reader's group for a function type that refers to earlier types only. -/
theorem group_new_holds (start : Std.U32) (members : alloc.vec.Vec bald_wasm_rec_types.SubType)
    (f : bald_wasm_rec_types.FuncType) (one : members.val = [alone f]) (good : Good f)
    (below : ∀ r ∈ refs (all (func f)), r < start.val) :
    ∃ g, types.Group.new start members = ok (.Ok g) ∧ Holds g start.val (func f) := by
  have few := few_refs good.small
  obtain ⟨s,names,deps,moved⟩ := names_relative (refs (all (func f)))
    ⟨start,UScalar.cast .U32 (alloc.vec.Vec.len members),alloc.vec.Vec.new Std.U32,false⟩ below
    (by change 0 + _ < _; omega)
  obtain ⟨w,run,wrote⟩ := encode_group_put _ (alloc.vec.Vec.deref members) f ((deref_val _).trans one) good _ s _ names (fun j m => by
    have : j < 0 + 1 * (refs (all (func f))).length := by simpa using (List.mem_range'.mp m)
    omega)
  refine ⟨⟨start,members,w,s.dependencies,s.relocates⟩,?_,⟨f,one,good,rfl⟩,rfl,?_,?_,?_⟩
  · simp only [types.Group.new,lift,bind_ok,run,core.result.Result.Insts.CoreOpsTry.branch,uncurry]
  · rw [wrote,outline,List.range_eq_range']; rfl
  · simpa using deps
  · simpa using moved

private theorem key_loop (ids : Slice Std.U32) (ds : List Std.U32) (js : List Nat)
    (found : (ds.map (·.val)).map ((WasmValues.places ids)[·]?) = js.map some)
    (iter : core.slice.iter.Iter Std.U32) (run : (core.iter.traits.iterator.IteratorSliceIter Std.U32).Yields iter ds)
    (out : Buffer) : Puts out (putAll Codec.u32.put js) (types.Group.write_key_loop iter ids out) := by
  induction ds generalizing iter out js with
  | nil =>
    cases js <;> [skip; cases found]
    cases run with | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    refine (Puts.done out).as ?_
    unfold types.Group.write_key_loop
    rw [loop.eq_def]
    simp only [types.Group.write_key_loop.body,stop,bind_ok,uncurry]
  | cons d ds ih =>
    cases js with
    | nil => cases found
    | cons j js =>
    cases run with | cons step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    simp only [List.map_cons,List.cons.injEq] at found
    have here : (ids.val[d.val]?).map (·.val) = some j := by simpa [WasmValues.places] using found.1
    obtain ⟨y,at_,yv⟩ := Option.map_eq_some_iff.mp here
    obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp at_
    have wide := width d
    obtain ⟨z,read,same⟩ := Straight.result (Slice.index_usize_spec ids (UScalar.cast .Usize d) (by
      change _ < ids.val.length; omega))
    have same : z = y := by
      rw [same,← at_]
      simp only [wide]
    subst same
    rw [CoreLink.putAll_cons,← yv]
    intro room
    rw [ByteArray.size_append] at room
    obtain ⟨w,put,wrote⟩ := WasmBytes.uint_put out z (by omega)
    obtain ⟨x,more,after⟩ := ih js found.2 _ rest w (by have := grown wrote; omega)
    refine ⟨x,?_,by rw [after,wrote,ByteArray.append_assoc]⟩
    unfold types.Group.write_key_loop at more ⊢
    rw [loop.eq_def]
    simp only [types.Group.write_key_loop.body,step,bind_ok,uncurry,lift,read,uint_same,put]
    simp only [types.Group.write_key_loop.body,uncurry,lift,bind_ok,uint_same] at more
    exact more

/-- The key that is looked up is that of the type with its new indices. -/
theorem write_key_put (g : types.Group) (start : Nat) (t : WasmLink.FuncType) (holds : Holds g start t)
    (ids : Slice Std.U32) (js : List Nat) (found : (refs (all t)).map ((WasmValues.places ids)[·]?) = js.map some) (old : Buffer) :
    ∃ w, types.Group.write_key g ids old = ok w ∧ bytes w.val = key (shape t js) := by
  have n : js.length = (refs (all t)).length := by simpa using (congrArg List.length found).symm
  have small := holds.small
  have few := few_refs small
  have outlined := put_size _ (small.shape (List.range (refs (all t)).length) fun j m => by have := List.mem_range.mp m; omega)
  have cap := room32
  obtain ⟨e,clear,empty⟩ := Straight.result (alloc.vec.Vec.clear_spec old)
  have blob := WasmBytes.blob_put e (alloc.vec.Vec.deref g.shape) (by
    have := congrArg ByteArray.size holds.shape
    rw [bytes_size] at this
    rw [deref_val,this]
    exact Nat.lt_of_le_of_lt outlined (by decide))
  have size (l : List Nat) (h : ∀ j ∈ l, j < 2 ^ 32) : (putAll Codec.u32.put l).size ≤ 5 * l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.mem_cons,forall_eq_or_imp] at h
      have := count_size j h.1
      have := ih h.2
      simp only [CoreLink.putAll_cons,ByteArray.size_append,List.length_cons]
      omega
  have bound (j : Nat) (m : j ∈ js) : j < 2 ^ 32 := by
    have : some j ∈ (refs (all t)).map ((WasmValues.places ids)[·]?) := by rw [found]; exact List.mem_map_of_mem m
    obtain ⟨i,-,at_⟩ := List.mem_map.mp this
    have : (ids.val[i]?).map (·.val) = some j := by simpa [WasmValues.places] using at_
    obtain ⟨y,-,rfl⟩ := Option.map_eq_some_iff.mp this
    scalar_tac
  have total := size js bound
  have shape : bytes (alloc.vec.Vec.deref g.shape).val = _ := (congrArg bytes (deref_val _)).trans holds.shape
  rw [shape] at blob
  obtain ⟨i,each,yields⟩ := shared g.dependencies
  obtain ⟨w,run,wrote⟩ := (blob.bind fun w => key_loop ids g.dependencies.val js (by rw [holds.dependencies]; exact found)
    i yields w) (by
      have head := count_size (WasmLink.Tables.funcType.put (outline t)).size (Nat.lt_of_le_of_lt outlined (by decide))
      have : (WasmLink.Tables.funcType.put (outline t)).size ≤ 13000 := outlined
      rw [empty,ByteArray.size_append]
      change 0 + ((CoreLink.putUnsigned _ ++ _).size + _) ≤ _
      rw [ByteArray.size_append]
      change (CoreLink.putUnsigned _).size ≤ 5 at head
      omega)
  refine ⟨w,?_,?_⟩
  · simp only [types.Group.write_key,clear,bind_ok,blob_same,each]
    exact run
  · rw [wrote,empty,key_shape t js n]
    exact ByteArray.empty_append

/-! ### The table -/

theorem bytes_inj {a b : List Std.U8} (h : bytes a = bytes b) : a = b := by
  have h : a.map raw = b.map raw := by simpa [bytes] using congrArg (fun x : ByteArray => x.data.toList) h
  refine List.map_injective_iff.mpr (fun x y e => ?_) h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg UInt8.toBitVec e)

private theorem vec_eq (a b : alloc.vec.Vec Std.U8) :
    alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqU8 a b = ok (decide (a = b)) := by
  have lists (x y : List Std.U8) (n : x.length = y.length) :
      List.allM (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (List.zip x y) = ok (decide (x = y)) := by
    induction x generalizing y with
    | nil => cases y <;> [rfl; cases n]
    | cons c x ih =>
      cases y with
      | nil => cases n
      | cons d y =>
        have one : core.cmp.PartialEqU8.eq c d = ok (decide (c = d)) := rfl
        simp only [List.zip_cons_cons,List.allM,one,ih y (by simpa using n)]
        by_cases e : c = d
        · simp [e]
        · simp [e]; rfl
  have same : a = b ↔ a.val = b.val := ⟨fun h => h ▸ rfl,fun h => alloc.vec.Vec.ext _ _ h⟩
  unfold alloc.vec.partial_eq.PartialEqVec.eq
  split
  · next n => rw [decide_eq_decide.mpr same]; exact lists a.val b.val n
  · next n => rw [decide_eq_false]; rintro rfl; exact n rfl

abbrev Table := List (alloc.vec.Vec Std.U8 × Std.U32)

/-- The first entry of a key. -/
def lookup (m : Table) (k : alloc.vec.Vec Std.U8) : Option Std.U32 := (m.find? fun e => k = e.1).map (·.2)

private theorem get_lookup (m : Table) (k : alloc.vec.Vec Std.U8) :
    hashbrown_1.map.HashMap.get (alloc.vec.Vec.Insts.CoreCmpEq
      alloc.alloc.Global core.cmp.EqU8) (alloc.vec.Vec.Insts.CoreHashHash
      alloc.alloc.Global U8.Insts.CoreHashHash)
      foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
      (alloc.vec.Vec.Insts.CoreHashHash alloc.alloc.Global
      U8.Insts.CoreHashHash) (equivalent.Equivalent.Blanket
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8)
      (core.borrow.Borrow.Blanket (alloc.vec.Vec Std.U8))) m k = ok (lookup m k) := by
  unfold hashbrown_1.map.HashMap.get
  induction m with
  | nil => rfl
  | cons e m ih =>
    rw [List.foldr_cons,ih]
    have eq : equivalent.Equivalent.Blanket.equivalent (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8)
        (core.borrow.Borrow.Blanket (alloc.vec.Vec Std.U8)) k e.1 = ok (decide (k = e.1)) := by
      simp only [equivalent.Equivalent.Blanket.equivalent]
      exact (Straight.pass rfl _).trans (vec_eq k e.1)
    simp only [equivalent.Equivalent.Blanket,eq,bind_ok,lookup,List.find?_cons]
    by_cases h : k = e.1 <;> simp [h]

private theorem insert_cons (m : Table) (k : alloc.vec.Vec Std.U8) (v : Std.U32) :
    ∃ o, hashbrown_1.map.HashMap.insert (S := foldhash.fast.RandomState) (alloc.vec.Vec.Insts.CoreCmpEq
      alloc.alloc.Global core.cmp.EqU8) (alloc.vec.Vec.Insts.CoreHashHash
      alloc.alloc.Global U8.Insts.CoreHashHash)
      foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
      allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m k v = ok (o,(k,v) :: m) := by
  have found (l : Table) : ∃ o, l.foldr (fun (l, w) rest => do
      let same ← (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8).partialEqInst.eq k l
      if same then ok (some w) else rest) (ok none) = ok o := by
    induction l with
    | nil => exact ⟨_,rfl⟩
    | cons e l ih =>
      obtain ⟨o,ih⟩ := ih
      rw [List.foldr_cons,ih]
      have : (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8).partialEqInst.eq k e.1 = ok (decide (k = e.1)) := vec_eq k e.1
      simp only [this,bind_ok]
      rw [vec_eq,bind_ok]
      by_cases h : k = e.1 <;> simp [h]
  obtain ⟨o,run⟩ := found m
  exact ⟨o,by unfold hashbrown_1.map.HashMap.insert; exact Straight.pass run _⟩

/-- `T` holds the types of the reference's table `s`: their encodings in
order, and the index of each under its key. -/
structure Stands (T : types.Types) (s : WasmLink.Tables.Interned) : Prop where
  valid : s.Valid
  small : ∀ t ∈ s.types, Small t
  count : T.count.val = s.types.size
  values : T.values.val.map (fun v => bytes v.val) = s.types.toList.map WasmLink.Tables.funcType.put
  table : ∀ k i, (k,i) ∈ (T.table : Table) → ∃ t, s.types[i.val]? = some t ∧ bytes k.val = key t
  whole : ∀ (i : Nat) (t : WasmLink.FuncType), s.types[i]? = some t →
    ∃ k j, (k,j) ∈ (T.table : Table) ∧ j.val = i ∧ bytes k.val = key t

theorem Stands.lookup {T : types.Types} {s : WasmLink.Tables.Interned} (h : Stands T s) (k : alloc.vec.Vec Std.U8)
    (t : WasmLink.FuncType) (small : Small t) (is : bytes k.val = key t) :
    (WasmTypeMerge.lookup T.table k).map (·.val) = s.index[t]? := by
  unfold WasmTypeMerge.lookup
  cases found : List.find? (fun e => decide (k = e.1)) (T.table : Table) with
  | some e =>
    have at_ := of_decide_eq_true (List.find?_some (p := fun e : alloc.vec.Vec Std.U8 × Std.U32 => decide (k = e.1)) found)
    obtain ⟨u,there,same⟩ := h.table e.1 e.2 (List.mem_of_find?_eq_some found)
    have : u = t := key_inj (h.small u (Array.mem_of_getElem? there)).fits small.fits (by rw [← same,← is,at_])
    subst this
    exact ((h.valid u e.2.val).mpr there).symm
  | none =>
    cases other : s.index[t]? with
    | none => rfl
    | some i =>
      obtain ⟨l,j,mem,-,same⟩ := h.whole i t ((h.valid t i).mp other)
      have : k = l := alloc.vec.Vec.ext _ _ (bytes_inj (by rw [is,same]))
      have := List.find?_eq_none.mp found _ mem
      simp_all

/-- Adding a type that is not there yet. -/
theorem Stands.push {T : types.Types} {s : WasmLink.Tables.Interned} (h : Stands T s) (k v : alloc.vec.Vec Std.U8)
    (vs : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (n : Std.U32)
    (t : WasmLink.FuncType) (small : Small t) (is : bytes k.val = key t) (code : bytes v.val = WasmLink.Tables.funcType.put t)
    (new : s.index[t]? = none) (grew : vs.val = T.values.val ++ [v]) (count : n.val = T.count.val + 1) :
    Stands ⟨((k,T.count) :: (T.table : Table) : Table),vs,n⟩ (WasmLink.Tables.intern s t).1 := by
  have here : (WasmLink.Tables.intern s t).1.types = s.types.push t := by simp only [WasmLink.Tables.intern,new]
  have old (i : Nat) (u : WasmLink.FuncType) (g : s.types[i]? = some u) : (s.types.push t)[i]? = some u := by
    have := (Array.getElem?_eq_some_iff.mp g).1
    rw [Array.getElem?_push,ite_eq_right (by omega)]; exact g
  refine ⟨(WasmLink.Tables.intern_exact s t h.valid).1,?_,?_,?_,?_,?_⟩ <;> rw [here]
  · intro u m
    rcases Array.mem_push.mp m with m | rfl
    exacts [h.small u m,small]
  · rw [Array.size_push,count,h.count]
  · simp only [grew,List.map_append,h.values,Array.toList_push,List.map_cons,List.map_nil,code]
  · intro l i m
    rcases List.mem_cons.mp m with e | m
    · cases e
      exact ⟨t,by rw [h.count]; simp,is⟩
    · obtain ⟨u,at_,same⟩ := h.table l i m
      exact ⟨u,old _ _ at_,same⟩
  · intro i u at_
    rw [Array.getElem?_push] at at_
    split at at_
    · next last =>
      cases at_
      exact ⟨k,T.count,List.mem_cons_self,by rw [h.count,last],is⟩
    · obtain ⟨l,j,m,same⟩ := h.whole i u at_
      exact ⟨l,j,List.mem_cons_of_mem _ m,same⟩

/-- A new table stands for the reference's empty one. -/
theorem stands_empty : Stands ⟨([] : Table),alloc.vec.Vec.new _,0#u32⟩ {} :=
  ⟨by intro t i; simp,by simp,rfl,rfl,by simp,by simp⟩

/-! ### Interning -/

private theorem copied (s : Slice Std.U8) : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧ v.val = s.val := by
  obtain ⟨v,run,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s fun _ _ => rfl)
  exact ⟨v,run,by rw [same]; rfl⟩

private theorem cloned (s : alloc.vec.Vec Std.U8) : ∃ v, alloc.vec.CloneVec.clone core.clone.CloneU8 s = ok v ∧ v.val = s.val := by
  obtain ⟨v,run,same⟩ := Straight.result (Slice.clone_spec (s := s.slice) (clone := core.clone.CloneU8.clone) fun _ _ => rfl)
  exact ⟨⟨v⟩,Straight.pass run _,by rw [← same]⟩

private theorem limit : (1000000#u32).val = 1000000 := rfl

/-- A type that the linker makes itself, which refers to no other. It fails
only for a new type when there are a million. -/
theorem intern_stands (T : types.Types) (s : WasmLink.Tables.Interned) (h : Stands T s) (signature : Slice Std.U8)
    (t : WasmLink.FuncType) (small : Small t) (flat : refs (all t) = [])
    (code : bytes signature.val = WasmLink.Tables.funcType.put t) :
    ∃ r T', types.Types.intern T signature = ok (r,T') ∧ match r with
      | .Ok i => i.val = (WasmLink.Tables.intern s t).2 ∧ Stands T' (WasmLink.Tables.intern s t).1
      | .Err _ => T' = T ∧ s.index[t]? = none ∧ 1000000 ≤ s.types.size := by
  have cap := room32
  have size := put_size t small
  have same : key t = Codec.blob.put (bytes signature.val) := by
    have : outline t = t := by
      have := shape_self t
      rw [flat] at this
      rw [outline,flat]; exact this
    rw [key,this,flat,code]
    simp [Codec.all]
  have length : signature.val.length ≤ 13000 := by rw [← bytes_size,code]; exact size
  obtain ⟨k,put,wrote⟩ := WasmBytes.blob_put (alloc.vec.Vec.new Std.U8) signature (by omega) (by
    have := count_size signature.val.length (by omega)
    change 0 + (CoreLink.putUnsigned _ ++ _).size ≤ _
    rw [ByteArray.size_append,bytes_size]
    change (CoreLink.putUnsigned _).size ≤ 5 at this
    omega)
  have is : bytes k.val = key t := by rw [wrote,same]; exact ByteArray.empty_append
  have look := h.lookup k t small is
  unfold types.Types.intern
  simp only [blob_same,put,bind_ok,get_lookup]
  cases found : lookup T.table k with
  | some i =>
    rw [found] at look
    refine ⟨.Ok i,T,rfl,?_⟩
    simp only [WasmLink.Tables.intern,← look,Option.map_some]
    exact ⟨trivial,h⟩
  | none =>
    rw [found] at look
    by_cases few : s.types.size < 1000000
    · have less : T.count < 1000000#u32 := by change T.count.val < 1000000; rw [h.count]; exact few
      obtain ⟨n,add,wrap,sum⟩ := Straight.plus32 T.count 1#u32 (by
        have := top32
        change T.count.val + 1 ≤ _
        rw [h.count]
        omega)
      obtain ⟨v,copy,cv⟩ := copied signature
      have rows : T.values.val.length = s.types.size := by simpa using congrArg List.length h.values
      obtain ⟨vs,push,grew⟩ := Straight.result (alloc.vec.Vec.push_spec T.values v (by omega))
      obtain ⟨o,insert⟩ := insert_cons T.table k T.count
      refine ⟨.Ok T.count,_,?_,by simp only [WasmLink.Tables.intern,← look,Option.map_none]; exact h.count,
        h.push k v vs n t small is (by rw [cv,code]) look.symm grew sum⟩
      simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,decide_eq_true less,Bool.not_true,bind_ok]
      simp only [add,wrap,lift,bind_ok,copy,push,insert,uncurry,Bool.false_eq_true,ite_false]
    · have less : ¬T.count < 1000000#u32 := by change ¬T.count.val < 1000000; rw [h.count]; exact few
      refine ⟨.Err (),T,?_,rfl,look.symm,by omega⟩
      simp only [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,decide_eq_false less,Bool.not_false,bind_ok,ite_true,
        core.fmt.Arguments.from_str,anyhow.__private.format_err]
      exact Straight.pass rfl _

private theorem extend_one (fn : core.ops.function.FnMut Std.U32 Std.U32 Std.U32) (base : Std.U32)
    (call : fn.call_mut base 0#u32 = ok (base,base)) (n : Std.U32) (one : n.val = 1) (map : alloc.vec.Vec Std.U32)
    (room : map.val.length + 1 ≤ Std.Usize.max) :
    ∃ m, core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32) fn
        ⟨0#u32,n⟩ base = ok m ∧ ∃ w, alloc.vec.Vec.extend (core.iter.traits.collect.IntoIterator.Blanket
          (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32) fn)) map m = ok w ∧
        w.val = map.val ++ [base] := by
  have n1 : n = 1#u32 := UScalar.eq_of_val_eq one
  subst n1
  have range : (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32).Yields ⟨0#u32,1#u32⟩ [0#u32] := by
    refine .cons (t := ⟨1#u32,1#u32⟩) ?_ (.nil (t := ⟨1#u32,1#u32⟩) ?_)
    · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,
        core.iter.range.UScalarStep.forward_checked]
      refine (Straight.pass (dite_eq_left (show 0 < Std.U32.max by scalar_tac)) _).trans rfl
    · simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt]
  have run := range.map fn base (fun _ => base) (by simpa using call)
  refine ⟨_,rfl,_,alloc.vec.Vec.extend_eq _ map _ rfl run (by simpa using room),by simp⟩

private theorem merge_size (ts : List WasmLink.FuncType) (s s' : WasmLink.Tables.Interned) (places out : Array Nat)
    (h : WasmLink.Tables.mergeFile s places ts = .ok (s',out)) : s.types.size ≤ s'.types.size := by
  induction ts generalizing s places with
  | nil => cases h; exact Nat.le_refl _
  | cons t ts ih =>
    simp only [WasmLink.Tables.mergeFile,Bind.bind,Except.bind] at h
    split at h
    · cases h
    next u _ =>
    refine Nat.le_trans ?_ (ih _ _ h)
    unfold WasmLink.Tables.intern
    split <;> simp

private theorem merge_loop (ts : List WasmLink.FuncType) (gs : List types.Group)
    (iter : core.slice.iter.Iter types.Group) (run : (core.iter.traits.iterator.IteratorSliceIter types.Group).Yields iter gs)
    (T : types.Types) (s s' : WasmLink.Tables.Interned) (h : Stands T s) (old : Buffer) (map : alloc.vec.Vec Std.U32) (out : Array Nat)
    (n : gs.length = ts.length)
    (holds : ∀ (i : Nat) (g : types.Group) (t : WasmLink.FuncType), gs[i]? = some g → ts[i]? = some t → Holds g (map.val.length + i) t)
    (few : map.val.length + ts.length ≤ 1000000)
    (merged : WasmLink.Tables.mergeFile s (WasmValues.places (alloc.vec.Vec.deref map)) ts = .ok (s',out)) (fits : s'.types.size ≤ 1000000) :
    ∃ m T', types.Types.intern_input_loop iter T old map = ok (.Ok m,T') ∧
      WasmValues.places (alloc.vec.Vec.deref m) = out ∧ Stands T' s' := by
  induction ts generalizing gs iter T s old map with
  | nil =>
    cases gs <;> [skip; cases n]
    cases run with | nil stop =>
    have stop : core.slice.iter.IteratorSliceIter.next iter = _ := stop
    cases merged
    refine ⟨map,T,?_,rfl,h⟩
    unfold types.Types.intern_input_loop
    rw [loop.eq_def]
    simp only [types.Types.intern_input_loop.body,stop,bind_ok,uncurry]
  | cons t ts ih =>
    cases gs with
    | nil => cases n
    | cons g gs =>
    cases run with | @cons _ after _ _ step rest =>
    have step : core.slice.iter.IteratorSliceIter.next iter = _ := step
    have cap := room32
    have hold : Holds g map.val.length t := holds 0 g t rfl rfl
    simp only [WasmLink.Tables.mergeFile,Bind.bind,Except.bind] at merged
    split at merged
    · cases merged
    next u renamed =>
    have grown := merge_size _ _ _ _ _ merged
    obtain ⟨js,found,rfl⟩ := rename_shape _ _ _ renamed
    have bound (j : Nat) (m : j ∈ js) : j < 2 ^ 32 := by
      have : some j ∈ (refs (all t)).map ((WasmValues.places (alloc.vec.Vec.deref map))[·]?) := by
        rw [found]; exact List.mem_map_of_mem m
      obtain ⟨i,-,at_⟩ := List.mem_map.mp this
      have : (map.val[i]?).map (·.val) = some j := by simpa [WasmValues.places,deref_val] using at_
      obtain ⟨y,-,rfl⟩ := Option.map_eq_some_iff.mp this
      scalar_tac
    have small := hold.small.shape js bound
    obtain ⟨k,write,is⟩ := write_key_put g _ t hold (alloc.vec.Vec.deref map) js found old
    have look := h.lookup k _ small is
    obtain ⟨f,one,good,ft⟩ := hold.member
    have members : (UScalar.cast .U32 (alloc.vec.Vec.len g.members)).val = 1 := by
      have : (alloc.vec.Vec.len g.members).val = 1 := by change g.members.val.length = 1; rw [one]; rfl
      rw [UScalar.cast_val_eq,this]; rfl
    simp only [List.length_cons] at few n
    -- What remains is the same whatever the table held.
    have finish (T' : types.Types) (base : Std.U32) (key' : Buffer) (map' : alloc.vec.Vec Std.U32)
        (st : Stands T' (WasmLink.Tables.intern s (shape t js)).1) (at_ : base.val = (WasmLink.Tables.intern s (shape t js)).2)
        (grew : map'.val = map.val ++ [base])
        (body : types.Types.intern_input_loop.body iter T old map = ok (.cont (after,T',key',map'))) :
        ∃ m T'', types.Types.intern_input_loop iter T old map = ok (.Ok m,T'') ∧
          WasmValues.places (alloc.vec.Vec.deref m) = out ∧ Stands T'' s' := by
      have size : map'.val.length = map.val.length + 1 := by rw [grew]; simp
      suffices ∃ m T'', types.Types.intern_input_loop after T' key' map' = ok (.Ok m,T'') ∧
          WasmValues.places (alloc.vec.Vec.deref m) = out ∧ Stands T'' s' by
        obtain ⟨m,T'',run,made⟩ := this
        refine ⟨m,T'',?_,made⟩
        unfold types.Types.intern_input_loop
        rw [loop.eq_def]
        exact (Straight.pass body _).trans run
      refine ih gs after rest T' _ st key' map' (by omega) (fun i g t a b => ?_) (by omega) ?_
      · have := holds (i + 1) g t a b
        rw [size]
        rwa [show map.val.length + 1 + i = map.val.length + (i + 1) by omega]
      · have : WasmValues.places (alloc.vec.Vec.deref map') =
            (WasmValues.places (alloc.vec.Vec.deref map)).push (WasmLink.Tables.intern s (shape t js)).2 := by
          simp [WasmValues.places,deref_val,grew,at_]
        rw [this]; exact merged
    have zero (base : Std.U32) : base + 0#u32 = ok base ∧ Std.U32.wrapping_add base 0#u32 = base := by
      obtain ⟨z,a,b,c⟩ := Straight.plus32 base 0#u32 (by change base.val + 0 ≤ _; scalar_tac)
      have : z = base := UScalar.eq_of_val_eq c
      subst this; exact ⟨a,b⟩
    cases hit : lookup T.table k with
    | some base =>
      rw [hit] at look
      obtain ⟨m,start,map',extend,grew⟩ := extend_one
        types.Types.intern_input.closure.Insts.CoreOpsFunctionFnMutTupleU32U32 base
        (by simp only [types.Types.intern_input.closure.Insts.CoreOpsFunctionFnMutTupleU32U32,
              types.Types.intern_input.closure.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut,zero base,lift,bind_ok]) _ members map (by omega)
      have there : WasmLink.Tables.intern s (shape t js) = (s,base.val) := by
        simp only [WasmLink.Tables.intern,← look,Option.map_some]
      refine finish T base k map' (by rw [there]; exact h) (by rw [there]) grew ?_
      simp only [types.Types.intern_input_loop.body,step,bind_ok,uncurry,write,get_lookup,hit,lift,start,extend]
    | none =>
      rw [hit] at look
      have new : (WasmLink.Tables.intern s (shape t js)).2 = s.types.size := by
        simp only [WasmLink.Tables.intern,← look,Option.map_none]
      have larger : (WasmLink.Tables.intern s (shape t js)).1.types.size = s.types.size + 1 := by
        simp only [WasmLink.Tables.intern,← look,Option.map_none,Array.size_push]
      have count := h.count
      obtain ⟨c,sum,cv⟩ : ∃ c, Std.U32.checked_add T.count (UScalar.cast .U32 (alloc.vec.Vec.len g.members)) = some c ∧
          c.val = T.count.val + 1 := by
        have := Std.U32.checked_add_bv_spec T.count (UScalar.cast .U32 (alloc.vec.Vec.len g.members))
        split at this
        · next z e => exact ⟨z,e,by rw [this.2.1,members]⟩
        · scalar_tac
      have less : c ≤ 1000000#u32 := by change c.val ≤ 1000000; omega
      obtain ⟨m,start,map',extend,grew⟩ := extend_one
        types.Types.intern_input.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32 T.count
        (by simp only [types.Types.intern_input.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32,
              types.Types.intern_input.closure_1.Insts.CoreOpsFunctionFnMutTupleU32U32.call_mut,zero T.count,lift,bind_ok]) _ members map (by omega)
      have rows : T.values.val.length = s.types.size := by simpa using congrArg List.length h.values
      obtain ⟨o,insert⟩ := insert_cons T.table k T.count
      have take : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8) k = ok (k,alloc.vec.Vec.new Std.U8) :=
        Straight.pass rfl _
      cases moves : g.relocates with
      | false =>
        obtain ⟨v,clone,vv⟩ := cloned g.shape
        obtain ⟨vs,push,longer⟩ := Straight.result (alloc.vec.Vec.push_spec T.values v (by omega))
        have flat : refs (all t) = [] := by simpa using hold.relocates.symm.trans moves
        have none_ : js = [] := by rw [flat] at found; cases js <;> [rfl; cases found]
        have code : bytes v.val = WasmLink.Tables.funcType.put (shape t js) := by
          rw [vv,hold.shape,outline,flat,none_]; rfl
        refine finish _ T.count (alloc.vec.Vec.new Std.U8) map' (h.push k v vs c _ small is code look.symm longer cv) (by rw [new,count]) grew ?_
        simp only [types.Types.intern_input_loop.body,step,bind_ok,uncurry,write,get_lookup,hit,lift,sum,
          core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
          anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,decide_eq_true less,Bool.not_true,Bool.false_eq_true,ite_false,
          moves,ite_true,clone,push,take,insert,start,extend]
      | true =>
        have names := names_placed (refs (all t)) js ⟨alloc.vec.Vec.deref map,g.start,T.count⟩
          (by rw [hold.start]; exact congrArg List.length (deref_val map)) found
        obtain ⟨v,encode,code⟩ := encode_group_put _ (alloc.vec.Vec.deref g.members) f ((deref_val _).trans one) good _ _ js
          (by rw [ft]; exact names) bound
        rw [ft] at code
        obtain ⟨vs,push,longer⟩ := Straight.result (alloc.vec.Vec.push_spec T.values v (by omega))
        refine finish _ T.count (alloc.vec.Vec.new Std.U8) map' (h.push k v vs c _ small is code look.symm longer cv) (by rw [new,count]) grew ?_
        simp only [types.Types.intern_input_loop.body,step,bind_ok,uncurry,write,get_lookup,hit,lift,sum,
          core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
          anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,decide_eq_true less,Bool.not_true,Bool.false_eq_true,ite_false,
          moves,ite_true,encode,push,take,insert,start,extend]

/-- The types that Bald's reader makes of a file with these function types. -/
def Reads (input : types.InputTypes) (file : List WasmLink.FuncType) : Prop :=
  input.groups.val.length = file.length ∧ ∀ (i : Nat) (g : types.Group) (t : WasmLink.FuncType),
    input.groups.val[i]? = some g → file[i]? = some t → Holds g i t

/-- Merging a file's types does what the reference does: the same types in
the same order, and the same new index for each. -/
theorem intern_input_merges (T : types.Types) (s s' : WasmLink.Tables.Interned) (h : Stands T s) (input : types.InputTypes)
    (file : List WasmLink.FuncType) (reads : Reads input file) (few : file.length ≤ 1000000) (out : Array Nat)
    (merged : WasmLink.Tables.mergeFile s #[] file = .ok (s',out)) (fits : s'.types.size ≤ 1000000) :
    ∃ m T', types.Types.intern_input T input = ok (.Ok m,T') ∧
      WasmValues.places (alloc.vec.Vec.deref m) = out ∧ Stands T' s' := by
  obtain ⟨i,each,yields⟩ := shared input.groups
  have empty : (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len input.positions)).val = [] := rfl
  obtain ⟨m,T',run,done⟩ := merge_loop file input.groups.val i yields T s s' h (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.with_capacity Std.U32 (alloc.vec.Vec.len input.positions)) out reads.1
    (fun i g t a b => by simpa [empty] using reads.2 i g t a b) (by simpa [empty] using few) (by simpa [WasmValues.places,deref_val,empty] using merged) fits
  exact ⟨m,T',by simp only [types.Types.intern_input,each,bind_ok]; exact run,done⟩

#print axioms names_shifted
#print axioms group_new_holds
#print axioms write_key_put
#print axioms intern_stands
#print axioms intern_input_merges

end WasmTypeMerge
