import MergeRoute
import MergeProbe

/-! `dedup_in_batches` from its checks to its result. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_merge_types bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

private theorem small_word (x : Std.Usize) : x.val < 2^64 := by
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp_all [UScalarTy.numBits]
  omega

theorem bytes_of {files : Slice (bald_input_types.ObjectFile (σ := σ))} {ids : Slice bald_input_types.InputSectionId} {inputs : Inputs}
    {scans : Nat → List FragStage} {size : Nat → Nat} (m : Merging files ids inputs scans size) {start n : Nat} (within : start + n ≤ ids.val.length) :
    (((inputs.data.val.drop start).take n).map fun s => s.val.length).sum = bytesFrom size start n := by
  unfold bytesFrom
  congr 1
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : j < n
  · obtain ⟨_,data,_,_,_,hd,_,len,_⟩ := m.known (start + j) (by omega)
    rw [part_at lt,hd,List.getElem?_range lt]
    simp [len]
  · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by simp; omega)]
    rfl

/-- The batches one after the other. -/
theorem place_batches_sound (hashable : Hashable (σ := σ)) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage)
    (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : Slice bald_input_types.InputSectionId) (inputs : Inputs) (shards : Slice Shard)
    (scans : Nat → List FragStage) (size : Nat → Nat) (m : Merging files ids inputs scans size) {most : Nat} (limit : ∀ al ∈ inputs.align.val, al.val ≤ most)
    (all : Bounded (bytesFrom size 0 ids.val.length) (bytesFrom size 0 ids.val.length) most) {names : Nat} (fresh_ : Shelved inputs scans [] [] shards.val 0 0 names) :
    Gives (place_batches par storage files ids inputs shards) fun r => ∀ tables, r.1 = .Ok (some tables) →
      ∃ batches, Shelved inputs scans batches tables.val r.2.val ids.val.length (bytesFrom size 0 ids.val.length * (1 + most)) names := by
  have room : bytesFrom size 0 ids.val.length ≤ Std.Usize.max := by have := all.few; omega
  have len : (Slice.len ids).val = ids.val.length := by simp
  unfold place_batches place_batches_loop
  refine Gives.loops (fun x : (alloc.vec.Vec (Slice MergeFrag) → alloc.vec.Vec (Slice MergeFrag)) × Slice Shard × alloc.vec.Vec (Slice MergeFrag) ×
      alloc.vec.Vec (alloc.vec.Vec Rec) × Std.Usize => x.2.2.2.2.val ≤ ids.val.length ∧
      ∃ batches, Shelved inputs scans batches x.2.2.1.val x.2.1.val x.2.2.2.2.val (bytesFrom size 0 x.2.2.2.2.val * (1 + most)) names) ?_
    ⟨Nat.zero_le _,[],by
      have : bytesFrom size 0 0 * (1 + most) = 0 := by simp [bytesFrom]
      show Shelved inputs scans [] _ shards.val 0 (bytesFrom size 0 0 * (1 + most)) names
      rw [this]
      simpa [alloc.vec.Vec.with_capacity] using fresh_⟩
  rintro ⟨back,shards,tables,spare,start⟩ ⟨within,batches,old⟩
  dsimp only at within old
  dsimp only [uncurry]
  unfold place_batches_loop.body
  dsimp only
  split
  swap
  · rename_i past
    refine Gives.ret fun tables' eq => ?_
    cases eq
    have : start.val = ids.val.length := by
      have : ¬start.val < ids.val.length := by simpa [UScalar.lt_equiv] using past
      omega
    exact ⟨batches,this ▸ old⟩
  rename_i before_
  have before_ : start.val < ids.val.length := by simpa [UScalar.lt_equiv] using before_
  have everything := bytes_of m (start := 0) (n := ids.val.length) (by omega)
  rw [List.drop_zero,List.take_of_length_le (by rw [m.datas])] at everything
  obtain ⟨stop,run,lt,le,few⟩ := batch_end_sound inputs.data start (by rw [m.datas]; exact before_) (by rw [everything]; exact room)
  rw [m.datas] at le
  simp only [run,bind_ok,core.ops.range.CloneRange.clone_usize]
  refine Gives.step fun part cut => ?_
  obtain ⟨_,_,part_⟩ := slice_part part cut
  have count : part.val.length = stop.val - start.val := by rw [part_,List.length_take,List.length_drop]; omega
  have small : bytesFrom size start.val (stop.val - start.val) < 2^32 := by
    have one := bytes_of m (start := start.val) (n := stop.val - 1 - start.val) (by omega)
    rw [← List.drop_take] at one
    have two := bytes_add size start.val (stop.val - 1 - start.val) 1
    rw [show stop.val - 1 - start.val + 1 = stop.val - start.val by omega,show start.val + (stop.val - 1 - start.val) = stop.val - 1 by omega] at two
    have last : bytesFrom size (stop.val - 1) 1 = size (stop.val - 1) := by simp [bytesFrom]
    have := m.small (stop.val - 1) (by omega)
    omega
  have shifted : bytesFrom (fun i => size (start.val + i)) 0 (stop.val - start.val) = bytesFrom size start.val (stop.val - start.val) := by simp [bytesFrom]
  have scanned := scan_reusing_sound hashable par files part spare (fun i => scans (start.val + i)) (fun i => size (start.val + i)) (by rw [count]; have := m.short; omega)
    (fun i lt => by
      rw [count] at lt
      obtain ⟨id,data,strings,unit,a,_,b,c,d⟩ := m.known (start.val + i) (by omega)
      exact ⟨id,data,strings,unit,by rw [part_,part_at lt]; exact a,b,c,d⟩) (by rw [count,shifted]; exact small)
    (fun i s at_ => by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [count] at lt
      rw [part_,part_at lt] at at_
      exact m.headers _ s at_)
  refine Gives.step fun p ran => ?_
  obtain ⟨r1,spare1⟩ := p
  have scanned := scanned _ ran
  dsimp only at scanned ⊢
  dsimp only [uncurry]
  refine Gives.step fun cf branch => ?_
  cases r1 with
  | Err e =>
    obtain rfl := result_same branch
    refine Gives.step fun r2 from_ => Gives.ret fun g no => ?_
    obtain ⟨_,_,from_⟩ := bound from_
    have := result_same from_
    dsimp only at no
    rw [← this] at no
    cases no
  | Ok val =>
    obtain rfl := result_same branch
    cases val with
    | none => exact Gives.ret fun g no => by cases no
    | some grouped =>
      obtain ⟨lists,grouping,sums⟩ := scanned grouped rfl
      rw [count] at grouping
      refine Gives.step fun names cut1 => Gives.step fun aligns cut2 => Gives.step fun datas cut3 => ?_
      have names_ := (slice_part names cut1).2.2
      have aligns_ := (slice_part aligns cut2).2.2
      refine Gives.step fun placed ran => ?_
      obtain ⟨tables1,shards1,back1⟩ := placed
      obtain ⟨b,next⟩ := old.next m limit all (Nat.le_of_lt lt) le (local_ := ⟨names,aligns,datas⟩) names_ aligns_ small grouping sums par storage _ ran
      dsimp only [uncurry] at next ⊢
      refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ⟨le,b :: batches,next⟩

theorem sum_yields {I : Type} {it : core.iter.traits.iterator.Iterator I Std.Usize} {add : Std.Usize → Std.Usize → Result Std.Usize}
    (right : ∀ a b, a.val + b.val ≤ Std.Usize.max → Gives (add a b) fun c => c.val = a.val + b.val) : ∀ {xs : List Std.Usize} {i : I} (acc : Std.Usize),
    core.iter.traits.iterator.Iterator.Yields it i xs → acc.val + (xs.map (·.val)).sum ≤ Std.Usize.max →
    Gives (loop (core.iter.traits.accum.sumStep it add) (i,acc)) fun n => n.val = acc.val + (xs.map (·.val)).sum
  | _, _, acc, .nil stop, _ => by
    rw [loop.eq_1]
    simp only [core.iter.traits.accum.sumStep,stop,bind_ok,uncurry]
    exact Gives.ret (by simp)
  | _, _, acc, .cons (x := x) (xs := xs) step rest, fits => by
    simp only [List.map_cons,List.sum_cons] at fits
    rw [loop.eq_1]
    simp only [core.iter.traits.accum.sumStep,step,bind_ok,uncurry,bind_assoc]
    refine Gives.step fun cf ran => ?_
    obtain ⟨total,added,cont_⟩ := bound ran
    obtain rfl := result_same cont_
    have eq := right acc x (by omega) total added
    dsimp only
    refine (sum_yields right total rest (by omega)).imp fun n h => ?_
    rw [h,eq,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- What a vector has that is collected from calls on each item. -/
theorem collected_each {I T U F : Type} {it : core.iter.traits.iterator.Iterator I T} {fn : core.ops.function.FnMut F T U} {post : U → Prop}
    (call : ∀ f x, Gives (fn.call_mut f x) fun r => post r.1) : ∀ {xs : List T} {i : I} (f : F) (acc : List U), core.iter.traits.iterator.Iterator.Yields it i xs →
    (∀ u ∈ acc, post u) → Gives (alloc.vec.FromIteratorVec.iterToList (core.iter.traits.iterator.IteratorMap it fn) ⟨i,f⟩ acc) fun l =>
      l.length = acc.length + xs.length ∧ ∀ u ∈ l, post u
  | _, _, f, acc, .nil stop, old => by
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    simp only [core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next,stop,bind_ok,uncurry]
    exact Gives.ret ⟨by simp,by simpa using old⟩
  | _, _, f, acc, .cons (x := x) (xs := xs) step rest, old => by
    rw [alloc.vec.FromIteratorVec.iterToList.eq_1]
    simp only [core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next,step,bind_ok,uncurry,bind_assoc]
    refine Gives.step fun r ran => ?_
    obtain ⟨⟨u,f'⟩,called,eq⟩ := bound ran
    obtain rfl := result_same eq
    refine (collected_each call f' (u :: acc) rest fun v mv => ?_).imp fun l ⟨size,all_⟩ => ⟨by simp only [List.length_cons] at size ⊢; omega,all_⟩
    rcases List.mem_cons.mp mv with rfl | mv
    · exact call f x _ called
    · exact old v mv

/-- A new table has no entries, however large it is. -/
theorem table_new (n : Std.Usize) : Gives (Table.with_capacity n) fun t => Among (fun _ => False) t.slots := by
  unfold Table.with_capacity
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun buckets _ => Gives.step fun slots made_ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret ?_
  unfold empty_slots alloc.vec.Vec.resize_with at made_
  obtain ⟨xs,gen,rest⟩ := bound made_
  rw [alloc.vec.Vec.generate.constant _ _ _ none rfl] at gen
  obtain rfl := result_same gen
  dsimp only at rest
  split at rest
  swap
  · simp at rest
  obtain rfl := result_same rest
  intro i s at_
  have := List.mem_of_getElem? at_
  simp [alloc.vec.Vec.with_capacity] at this

/-- A new shard has no entries. -/
theorem shard_new (capacity : Slice Std.Usize) (keep : Bool) :
    Gives (Shard.new capacity keep) fun s => (∀ sh, Stocked [] sh (fun _ => []) s.tables.val s.out.sizes.val s.out.aligns.val) ∧
      (∀ sz ∈ s.out.sizes.val, sz.val ≤ 0) ∧ ∀ own, Steady capacity.val.length own s.out.sizes.val s.out.aligns.val := by
  unfold Shard.new
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,bind_ok]
  refine Gives.step fun tables made_ => ?_
  obtain ⟨sizes,run1,sizes_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 (Slice.len capacity) rfl)
  obtain ⟨aligns,run2,aligns_,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 1#u64 (Slice.len capacity) rfl)
  simp only [run1,run2,bind_ok]
  refine Gives.step fun writes _ => Gives.ret ?_
  obtain ⟨_,turned,made_⟩ := bound made_
  obtain rfl := result_same turned
  obtain ⟨l,ran,rest⟩ := bound made_
  obtain ⟨size,empty⟩ := collected_each (post := fun t : Table => Among (fun _ => False) t.slots) (fun f n => by
    show Gives (do let t ← Table.with_capacity n; ok (t,())) _
    refine Gives.step fun t ran => Gives.ret (table_new n t ran)) () [] (core.iter.traits.iterator.Iterator.Yields.ofSlice capacity 0) (by simp) l ran
  split at rest
  swap
  · simp at rest
  obtain rfl := result_same rest
  dsimp only
  have none_ : ∀ sz ∈ sizes.val, sz.val = 0 := by
    intro sz ms
    rw [sizes_] at ms
    rw [(List.mem_replicate.mp ms).2]; rfl
  refine ⟨fun sh => stocked_new ?_ none_ (fun a ma => ?_) (by simpa using empty),fun sz ms => Nat.le_of_eq (none_ sz ms),fun own => ⟨by rw [sizes_]; simp,by rw [aligns_]; simp,fun a ma => ?_⟩⟩
  · rw [sizes_]; simpa using size
  · rw [aligns_] at ma
    rw [(List.mem_replicate.mp ma).2]; rfl
  · rw [aligns_] at ma
    exact .inl (List.mem_replicate.mp ma).2

/-- Every section has a table, whose rows are what 32 shards made of the batches. -/
structure Routed (inputs : Inputs) (scans : Nat → List FragStage) (n top names : Nat) (tables : List (Slice MergeFrag)) (outs : List ShardOut) : Prop where
  many : tables.length = n
  count : outs.length = 32
  batches : ∃ batches, (∀ (sh : Nat) (out : ShardOut), outs[sh]? = some out → ∃ kept tabs, Stocked batches sh kept tabs out.sizes.val out.aligns.val) ∧
    ∀ i, i < n → HasRows inputs scans batches tables i
  /-- The ends of a name in all shards have room together. -/
  budget : ∃ budget : Nat → Nat, ((List.range 32).map budget).sum ≤ top ∧ ∀ (sh : Nat) (out : ShardOut), outs[sh]? = some out → ∀ sz ∈ out.sizes.val, sz.val ≤ budget sh
  steady : ∀ out ∈ outs, Steady names inputs.align.val out.sizes.val out.aligns.val

theorem shards_new {inputs : Inputs} {scans : Nat → List FragStage} {capacity : Slice Std.Usize} {keep : Bool} {shards : List Shard} (many : shards.length = SHARDS.val)
    (news : ∀ i : Std.Usize, i.val < SHARDS.val → ∃ y, shards[i.val]? = some y ∧ Shard.new capacity keep = ok y) : Shelved inputs scans [] [] shards 0 0 capacity.val.length := by
  have thirty : SHARDS.val = 32 := by simp [SHARDS]
  rw [thirty] at many news
  have each (sh : Nat) (shard : Shard) (at_ : shards[sh]? = some shard) := (show _ from ?_ : (∀ s, Stocked [] s (fun _ => []) shard.tables.val shard.out.sizes.val shard.out.aligns.val) ∧
      (∀ sz ∈ shard.out.sizes.val, sz.val ≤ 0) ∧ ∀ own, Steady capacity.val.length own shard.out.sizes.val shard.out.aligns.val)
  · refine ⟨rfl,many,fun sh shard at_ => ⟨⟨_,(each sh shard at_).1 sh⟩,(each sh shard at_).2.1⟩,fun i no => absurd no (Nat.not_lt_zero i),⟨fun _ => 0,by simp,fun sh shard at_ => (each sh shard at_).2.1⟩,fun shard ms => ?_⟩
    obtain ⟨sh,at_⟩ := List.mem_iff_getElem?.mp ms
    exact (each sh shard at_).2.2 _
  have small_ : sh < 32 := by
    have := (List.getElem?_eq_some_iff.mp at_).1
    rw [many] at this
    exact this
  let sh' : Std.Usize := UScalar.ofNatCore (ty := .Usize) sh (Nat.lt_of_lt_of_le small_ (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]))
  obtain ⟨y,hy,ran⟩ := news sh' small_
  have hy : shards[sh]? = some y := hy
  rw [at_] at hy
  cases hy
  exact shard_new capacity keep _ ran

theorem Shelved.routed {inputs : Inputs} {scans : Nat → List FragStage} {batches : List Batch} {tables : List (Slice MergeFrag)} {shards : List Shard} {n top names : Nat}
    (h : Shelved inputs scans batches tables shards n top names) {outs : List ShardOut} (are : outs = shards.map (·.out)) : Routed inputs scans n top names tables outs := by
  refine ⟨h.many,by rw [are,List.length_map]; exact h.count,⟨batches,fun sh out at_ => ?_,h.covers⟩,?_,fun out mo => ?_⟩
  · rw [are,List.getElem?_map] at at_
    obtain ⟨shard,hs,rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨⟨kept,stocked⟩,_⟩ := h.each sh shard hs
    exact ⟨kept,_,stocked⟩
  · obtain ⟨budget,sum_,below⟩ := h.budget
    refine ⟨budget,sum_,fun sh out at_ => ?_⟩
    rw [are,List.getElem?_map] at at_
    obtain ⟨shard,hs,rfl⟩ := Option.map_eq_some_iff.mp at_
    exact below sh shard hs
  · rw [are] at mo
    obtain ⟨shard,ms,rfl⟩ := List.mem_map.mp mo
    exact h.steady shard ms

/-- The route of a linker script's block, for any number of batches. -/
theorem dedup_in_batches_sound (hashable : Hashable (σ := σ)) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage)
    (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : Slice bald_input_types.InputSectionId) (inputs : Inputs) (capacity : Slice Std.Usize) (keep : Bool)
    (scans : Nat → List FragStage) (size : Nat → Nat) (m : Merging files ids inputs scans size) (room : bytesFrom size 0 ids.val.length ≤ Std.Usize.max) :
    Gives (dedup_in_batches par storage files ids inputs capacity keep) fun r => ∀ tables outs, r = .Ok (some (tables,outs)) →
      ∃ most, Routed inputs scans ids.val.length (bytesFrom size 0 ids.val.length * (1 + most)) capacity.val.length tables.val outs.val ∧
        Bounded (bytesFrom size 0 ids.val.length) (bytesFrom size 0 ids.val.length) most := by
  unfold dedup_in_batches
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.copied.default,core.iter.traits.iterator.Iterator.map.default,bind_ok]
  refine Gives.step fun bytes bytes_ => ?_
  have total : bytes.val = bytesFrom size 0 ids.val.length := by
    have lens : ∀ x ∈ inputs.data.val.drop 0, dedup_in_batches.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared6SliceU8Usize.call_mut () x = ok (Slice.len x,()) := fun _ _ => rfl
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice inputs.data 0).map (fn := dedup_in_batches.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared6SliceU8Usize) () Slice.len lens
    have everything := bytes_of m (start := 0) (n := ids.val.length) (by omega)
    rw [List.drop_zero,List.take_of_length_le (by rw [m.datas])] at everything
    have eq : ((inputs.data.val.drop 0).map Slice.len).map (·.val) = inputs.data.val.map fun s => s.val.length := by simp
    have := sum_yields (fun a b le => ?_) 0#usize yields (by rw [eq,everything]; simpa using room) bytes bytes_
    · rw [eq,everything] at this; simpa using this
    · obtain ⟨c,run,wraps,sum⟩ := Straight.plusSize a b le
      first
        | exact fun c' ran => by rw [run] at ran; obtain rfl := result_same ran; exact sum
        | exact fun c' ran => by obtain rfl := result_same ran; exact (congrArg UScalar.val wraps).trans sum
  simp only [lift,bind_ok]
  refine Gives.step fun most most_ => ?_
  have most_ : ∀ x ∈ inputs.align.val, x.val ≤ (most.getD 1#u64).val := slice_max _ most most_
  rw [show most.getD 1#u64 = core.option.Option.unwrap_or most 1#u64 by cases most <;> rfl] at most_
  refine Gives.step fun ok_ counted => ?_
  have bounded := (countable_sound _ _ _).gives' ok_ counted
  cases ok_ with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret fun _ _ no => by cases no
  | true =>
    have bounded := bounded rfl
    simp only [ite_true]
    refine Gives.step fun it into => ?_
    obtain rfl := result_same into
    refine Gives.step fun mp mapped => ?_
    obtain rfl := result_same mapped
    refine Gives.step fun shards made_ => ?_
    obtain ⟨many,news⟩ := range_collected dedup_in_batches.closure_1.Insts.CoreOpsFunctionFnTupleUsizeShard (capacity,keep) par SHARDS made_
    have limit : ∀ al ∈ inputs.align.val, al.val ≤ (core.option.Option.unwrap_or most 1#u64).val := most_
    have cast : (UScalar.cast .U64 bytes : Std.U64).val = bytes.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (small_word bytes)
    rw [cast,total] at bounded
    have fresh_ : Shelved inputs scans [] [] shards.val 0 0 capacity.val.length := shards_new many news
    simp only [alloc.vec.Vec.deref_mut,uncurry]
    refine Gives.step fun placed ran => ?_
    obtain ⟨r,shards1⟩ := placed
    have done_ := place_batches_sound hashable par storage files ids inputs shards.slice scans size m limit bounded fresh_ _ ran
    dsimp only at done_ ⊢
    cases r with
    | Err e =>
      refine Gives.step fun cf branched => ?_
      obtain rfl := result_same branched
      refine fun x from_ tables outs no => ?_
      obtain ⟨_,_,from_⟩ := bound from_
      have := result_same from_
      rw [← this] at no
      cases no
    | Ok val =>
      refine Gives.step fun cf branched => ?_
      obtain rfl := result_same branched
      cases val with
      | none => exact Gives.ret fun _ _ no => by cases no
      | some tables =>
        obtain ⟨batches,h⟩ := done_ tables rfl
        refine Gives.step fun ii turned => ?_
        obtain rfl := result_same turned
        have yields := (core.iter.traits.iterator.Iterator.Yields.ofVec (⟨shards1⟩ : alloc.vec.Vec Shard)).map
          (fn := dedup_in_batches.closure_2.Insts.CoreOpsFunctionFnMutTupleShardShardOut) () (fun s => s.out) (fun _ _ => rfl)
        obtain ⟨outs,run,outs_⟩ := yields.collect (by rw [List.length_map]; exact (⟨shards1⟩ : alloc.vec.Vec Shard).property)
        simp only [run,bind_ok]
        refine Gives.ret fun tables' outs' eq => ?_
        cases eq
        exact ⟨_,h.routed outs_,bounded⟩

/-- The route of an ordinary large link: one batch, of less than 2^27 bytes. -/
theorem dedup_sound (hashable : Hashable (σ := σ)) (par1 par2 : bald_par.Par) (storage : bald_input_storage.LinkStorage)
    (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : Slice bald_input_types.InputSectionId) (inputs : Inputs) (capacity : Slice Std.Usize) (keep : Bool)
    (scans : Nat → List FragStage) (size : Nat → Nat) (m : Merging files ids inputs scans size) (few : bytesFrom size 0 ids.val.length < 2^27)
    (low : ∀ al ∈ inputs.align.val, al.val < 2^32) :
    Gives (scan par1 files ids) fun r => ∀ grouped, r = .Ok (some grouped) → Gives (dedup par2 storage grouped inputs capacity keep) fun r =>
      Routed inputs scans ids.val.length (2^27 * (1 + 2^32)) capacity.val.length r.1.val r.2.val := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  unfold scan
  refine Gives.step fun p ran => Gives.ret fun grouped eq => ?_
  obtain ⟨lists,grouping,sums⟩ := scan_reusing_sound hashable par1 files ids _ scans size m.short (fun i lt => by
    obtain ⟨id,data,strings,unit,a,_,b,c,d⟩ := m.known i lt
    exact ⟨id,data,strings,unit,a,b,c,d⟩) (by omega) m.headers p ran grouped eq
  unfold dedup
  refine Gives.step fun it into => ?_
  obtain rfl := result_same into
  refine Gives.step fun mp mapped => ?_
  obtain rfl := result_same mapped
  refine Gives.step fun shards made_ => ?_
  obtain ⟨many,news⟩ := range_collected dedup.closure.Insts.CoreOpsFunctionFnTupleUsizeShard (capacity,keep) par2 SHARDS made_
  have fresh_ : Shelved inputs scans [] [] shards.val 0 0 capacity.val.length := shards_new many news
  obtain ⟨n,run,wraps,_⟩ := Straight.minusSize (alloc.vec.Vec.len grouped.frag_start) 1#usize (by
    have := sums.1
    have one : (1#usize : Std.Usize).val = 1 := rfl
    simp; omega)
  simp only [run,wraps,lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry]
  have bounded : Bounded (bytesFrom size 0 ids.val.length) (bytesFrom size 0 ids.val.length) (2^32) := ⟨by omega,by omega,by omega⟩
  have same_ : (fun i => scans (0 + i)) = scans := funext fun i => by rw [Nat.zero_add]
  refine Gives.step fun placed ran => ?_
  obtain ⟨tables,shards1,back⟩ := placed
  obtain ⟨b,h⟩ := Shelved.next (local_ := inputs) (start := 0) (stop := ids.val.length) m (most := 2^32) (fun al ma => Nat.le_of_lt (low al ma)) bounded (Nat.zero_le _) (Nat.le_refl _)
    (by simp [← m.names]) (by simp [← m.aligns]) (by rw [Nat.sub_zero]; omega) (batches := []) (tables := alloc.vec.Vec.with_capacity _ n) (shards := shards.slice)
    (by
      have : bytesFrom size 0 0 * (1 + 2^32) = 0 := by simp [bytesFrom]
      have none_ : (alloc.vec.Vec.with_capacity (Slice MergeFrag) n).val = [] := by simp [alloc.vec.Vec.with_capacity]
      rw [this,none_]
      exact fresh_) (by rw [same_,Nat.sub_zero]; exact grouping) sums par2 storage _ ran
  dsimp only at h ⊢
  refine Gives.step fun ii turned => ?_
  obtain rfl := result_same turned
  have yields := (core.iter.traits.iterator.Iterator.Yields.ofVec (⟨shards1⟩ : alloc.vec.Vec Shard)).map
    (fn := dedup.closure_1.Insts.CoreOpsFunctionFnMutTupleShardShardOut) () (fun s => s.out) (fun _ _ => rfl)
  obtain ⟨outs,run,outs_⟩ := yields.collect (by rw [List.length_map]; exact (⟨shards1⟩ : alloc.vec.Vec Shard).property)
  refine Gives.step fun _ mapped => ?_
  obtain rfl := result_same mapped
  simp only [run,bind_ok]
  have routed := h.routed outs_
  obtain ⟨budget,sum_,below⟩ := routed.budget
  have room : bytesFrom size 0 ids.val.length * (1 + 2^32) ≤ 2^27 * (1 + 2^32) := by omega
  exact Gives.ret ⟨routed.many,routed.count,routed.batches,⟨budget,sum_.trans room,below⟩,routed.steady⟩

#print axioms place_batches_sound
#print axioms dedup_in_batches_sound
#print axioms dedup_sound
end bald_layout_bin_merge_dedup
