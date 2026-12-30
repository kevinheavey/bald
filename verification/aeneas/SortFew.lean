import SortScatter
import PartialLoop

/-! A stable sort of values with few keys: each job finds its own keys and counts them, and the prefix sums of all counts say where its values go. -/
open Aeneas Aeneas.Std Result ControlFlow bald_bucket_sort bald_par PartialLoop
namespace SortFew
variable {T K F : Type}
set_option linter.unusedSimpArgs false

/-- The keys have a total order, and equal keys are the same. -/
structure Laws (ord : core.cmp.Ord K) (below : K → K → Bool) : Prop where
  order : core.slice.Slice.SortOrder ord below
  total : ∀ a b, below a b = false → below b a = false → a = b
  eq : ∀ a b, ∃ d : Bool, ord.eqInst.partialEqInst.eq a b = ok d ∧ (d = true ↔ a = b)
  ne : ∀ a b, ∃ d : Bool, ord.eqInst.partialEqInst.ne a b = ok d ∧ (d = true ↔ a ≠ b)
  cmp : ∀ a b, ∃ o, ord.cmp a b = ok o ∧ (o = .lt ↔ below a b = true)

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- How many keys are below one. -/
def rank (below : K → K → Bool) (keys : List K) (k : K) : Nat := keys.countP (below · k)

/-- In order, each once. -/
def Strict (below : K → K → Bool) (keys : List K) : Prop := keys.Pairwise fun a b => below a b = true

theorem rank_at {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) {keys : List K} (h : Strict below keys) {i : Nat} {k : K} (at_ : keys[i]? = some k) :
    rank below keys k = i := by
  induction h generalizing i with
  | nil => simp at at_
  | @cons a rest first rest_ ih =>
    unfold rank at ih ⊢
    rw [List.countP_cons]
    cases i with
    | zero =>
      obtain rfl : a = k := by simpa using at_
      have none_ : rest.countP (below · a) = 0 := List.countP_eq_zero.mpr fun b m => by simp [laws.order.2.1 a b (first b m)]
      have self : below a a = false := by
        by_contra yes
        have yes : below a a = true := by simpa using yes
        have := laws.order.2.1 a a yes
        rw [yes] at this; cases this
      simp [none_,self]
    | succ i =>
      have at_ : rest[i]? = some k := by simpa using at_
      rw [ih at_]
      simp [first k (List.mem_of_getElem? at_)]

/-- What a job found. -/
structure Finds (k : T → K) (chunk : List T) (f : few.Found K) : Prop where
  once : f.keys.val.Nodup
  few_ : f.plan.cursors.val.length = f.keys.val.length
  ids : f.plan.ids.val.length = chunk.length
  key : ∀ (i : Nat) (x : T), chunk[i]? = some x → ∃ id : Std.U8, f.plan.ids.val[i]? = some id ∧ f.keys.val[id.val]? = some (k x)
  used : ∀ y ∈ f.keys.val, ∃ x ∈ chunk, k x = y
  count : ∀ (j : Nat) (n : Std.Usize), f.plan.cursors.val[j]? = some n → n.val = (f.plan.ids.val.map (·.val)).count j

private theorem last_ {α : Type} (v : List α) (x : α) : (v ++ [x])[v.length]? = some x := by simp

/-- **A job's keys and counts,** if there are few enough. -/
theorem find_ok {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copy : core.marker.Copy K) (fn : core.ops.function.Fn F T K) (f : F) (k : T → K)
    (chunk : Slice T) (pure_ : ∀ x ∈ chunk.val, fn.call f x = ok (k x)) :
    Gives (few.find copy ord.eqInst fn chunk f) fun r => ∀ found, r = some found → Finds k chunk.val found := by
  classical
  unfold few.find
  refine Gives.step (m := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter chunk) fun it hit => ?_
  obtain rfl : it = ⟨chunk,0⟩ := by
    have : ok (⟨chunk,0⟩ : core.slice.iter.Iter T) = ok it := hit
    exact (ok_inj this).symm
  unfold few.find_loop
  refine Gives.loops (fun (x : core.slice.iter.Iter T × alloc.vec.Vec K × alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.U8) => x.1.slice = chunk ∧ x.1.i ≤ chunk.val.length ∧
    Finds k (chunk.val.take x.1.i) ⟨x.2.1,⟨x.2.2.1,x.2.2.2⟩⟩) ?_ ⟨rfl,Nat.zero_le _,by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.with_capacity],
      by simp,by simp [alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩
  rintro ⟨⟨s,i⟩,keys,counts,ids⟩ ⟨rfl,inside,so⟩
  dsimp only at inside so ⊢
  unfold few.find_loop.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  cases here : s.val[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp here
    rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
    cases ok_inj hn
    refine Gives.ret fun found e => ?_
    cases e
    rw [List.take_of_length_le past] at so
    exact so
  | some x =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
    cases ok_inj hn
    refine Gives.step fun key1 hk => ?_
    obtain rfl : k x = key1 := ok_inj ((pure_ x (List.mem_of_getElem? here)).symm.trans hk)
    refine Gives.step (m := core.slice.Slice.iter (alloc.vec.Vec.deref keys)) fun it2 hit2 => ?_
    obtain rfl : it2 = ⟨alloc.vec.Vec.deref keys,0⟩ := by
      have : ok (⟨alloc.vec.Vec.deref keys,0⟩ : core.slice.iter.Iter K) = ok it2 := hit2
      exact (ok_inj this).symm
    have tests : ∀ y, (few.find.closure.Insts.CoreOpsFunctionFnMutTupleShared1KBool copy ord.eqInst fn).call_mut (k x) y = ok (decide (y = k x),k x) := by
      intro y
      obtain ⟨d,run,is⟩ := laws.eq y (k x)
      change (do let b ← ord.eqInst.partialEqInst.eq y (k x); ok (b,k x)) = _
      have same : d = decide (y = k x) := by rw [Bool.eq_iff_iff,is,decide_eq_true_iff]
      simp [run,same]
    refine Gives.step fun ⟨o1,it3⟩ ho1 => ?_
    rw [core.slice.iter.IteratorSliceIter.position_eq _ _ (fun y => decide (y = k x)) tests] at ho1
    have dv : (alloc.vec.Vec.deref keys).val = keys.val := by simp [alloc.vec.Vec.deref]
    simp only [dv] at ho1
    have ids_ : ids.val.length = i := by have := so.ids; simp only [List.length_take] at this; omega
    have cap : s.val.length ≤ Std.Usize.max := s.property
    refine Gives.step fun ⟨keys1,counts1,at1⟩ hm => ?_
    -- The key's place, old or new.
    have found : keys1.val[at1.val]? = some (k x) ∧ keys1.val.Nodup ∧ counts1.val.length = keys1.val.length ∧ (∀ (j : Nat) (y : K), keys.val[j]? = some y → keys1.val[j]? = some y) ∧ (∀ y ∈ keys1.val, y ∈ keys.val ∨ y = k x) ∧
        ∀ (j : Nat) (n : Std.Usize), counts1.val[j]? = some n → n.val = (ids.val.map (·.val)).count j := by
      split at ho1
      · rename_i inside
        cases ok_inj ho1
        cases ok_inj hm
        refine ⟨?_,so.once,so.few_,fun _ _ h => h,fun _ m => .inl m,so.count⟩
        have := List.findIdx_getElem (w := inside)
        have hit : keys.val[(keys.val.findIdx fun y => decide (y = k x))]'inside = k x := by simpa using this
        change keys.val[(keys.val.findIdx fun y => decide (y = k x))]? = _
        rw [List.getElem?_eq_getElem inside,hit]
      · rename_i outside
        cases ok_inj ho1
        have new_ : k x ∉ keys.val := by
          intro m
          exact outside (List.findIdx_lt_length_of_exists ⟨k x,m,by simp⟩)
        dsimp only at hm
        obtain ⟨keys2,h1,hm⟩ := bound hm
        obtain ⟨counts2,h2,hm⟩ := bound hm
        obtain ⟨at2,h3,hm⟩ := bound hm
        cases ok_inj hm
        have h1 := pushed _ h1
        have h2 := pushed _ h2
        have len : (alloc.vec.Vec.len keys1).val = keys.val.length+1 := by simp [h1]
        obtain ⟨z,run,wrap,zv⟩ := Straight.minusSize (alloc.vec.Vec.len keys1) 1#usize (by rw [len]; simp)
        obtain rfl : at1 = z := by simp_all [lift]
        have av : at1.val = keys.val.length := by rw [zv,len]; simp
        refine ⟨by rw [h1,av]; exact last_ _ _,?_,by rw [h1,h2]; simp [show counts.val.length = keys.val.length from so.few_],fun j y h => ?_,fun y m => ?_,fun j n h => ?_⟩
        · rw [h1,List.nodup_append]
          exact ⟨so.once,by simp,fun a m b mb e => new_ (by rw [← List.mem_singleton.mp mb,← e]; exact m)⟩
        · rw [h1,List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
        · rw [h1] at m
          simpa using m
        · rw [h2] at h
          by_cases old : j < counts.val.length
          · rw [List.getElem?_append_left old] at h; exact so.count j n h
          · have jv : j = counts.val.length := by
              have := (List.getElem?_eq_some_iff.mp h).1
              simp at this; omega
            subst jv
            rw [last_] at h
            obtain rfl : 0#usize = n := by simpa using h
            -- No value had the new key.
            symm
            rw [show (0#usize : Std.Usize).val = 0 from rfl,List.count_eq_zero]
            intro m
            obtain ⟨id,mi,e⟩ := List.mem_map.mp m
            obtain ⟨q,hq,rfl⟩ := List.mem_iff_getElem.mp mi
            obtain ⟨id',a,b⟩ := so.key q (s.val[q]'(by omega)) (by
              rw [List.getElem?_take_of_lt (by omega)]; exact List.getElem?_eq_getElem (by omega))
            have a : ids.val[q]? = some id' := a
            rw [List.getElem?_eq_getElem hq] at a
            cases a
            have := (List.getElem?_eq_some_iff.mp b).1
            have := so.few_
            dsimp only at *
            omega
    obtain ⟨has,once,few_,old,from_,count⟩ := found
    dsimp only
    refine Gives.step fun ⟨n,back⟩ hg => ?_
    obtain ⟨hn1,write⟩ := got_mut _ hg
    dsimp only at hn1 write ⊢
    have nv := count _ n hn1
    have most := List.count_le_length (a := at1.val) (l := ids.val.map (·.val))
    rw [List.length_map,ids_] at most
    obtain ⟨z,run,wrap,zv⟩ := Straight.plusSize n 1#usize (show n.val+1 ≤ _ by omega)
    have zv : z.val = n.val+1 := zv
    refine Gives.step fun i2 hi2 => ?_
    obtain rfl : i2 = z := by simp_all [lift]
    refine Gives.step fun r hr => Gives.step fun o2 ho2 => Gives.step fun cf hcf => ?_
    by_cases small : at1.val < 2^8
    · obtain rfl : core.result.Result.Ok (UScalar.ofNatCore (ty := .U8) at1.val small) = r := by
        unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from at hr
        rw [dite_eq_left small] at hr
        exact ok_inj hr
      obtain rfl : some (UScalar.ofNatCore (ty := .U8) at1.val small) = o2 := by simpa [core.result.Result.ok] using ho2
      obtain rfl : core.ops.control_flow.ControlFlow.Continue (UScalar.ofNatCore (ty := .U8) at1.val small) = cf := by simpa [core.option.Try.branch] using hcf
      dsimp only
      refine Gives.step fun ids1 hp => Gives.ret ?_
      have hp := pushed _ hp
      have idv : (UScalar.ofNatCore (ty := .U8) at1.val small : Std.U8).val = at1.val := by simp
      refine ⟨rfl,lt,once,by rw [write]; simpa using few_,by rw [hp]; simp [ids_]; omega,fun j y h => ?_,fun y m => ?_,fun j m h => ?_⟩
      · dsimp only at h ⊢
        by_cases now : j < i
        · rw [List.getElem?_take_of_lt (by omega)] at h
          obtain ⟨id,a,b⟩ := so.key j y (by rw [List.getElem?_take_of_lt now]; exact h)
          exact ⟨id,by rw [hp,List.getElem?_append_left (by omega)]; exact a,old _ _ b⟩
        · have := (List.getElem?_eq_some_iff.mp h).1
          simp only [List.length_take] at this
          obtain rfl : j = i := by omega
          rw [List.getElem?_take_of_lt (by omega),here] at h
          cases h
          refine ⟨_,by rw [hp,← ids_]; exact last_ _ _,?_⟩
          rw [idv]; exact has
      · change ∃ z ∈ s.val.take (i+1), _
        rw [List.take_succ_eq_append_getElem lt,at_]
        rcases from_ y m with m | rfl
        · obtain ⟨z,mz,e⟩ := so.used y m
          exact ⟨z,by simp [mz],e⟩
        · exact ⟨x,by simp,rfl⟩
      · dsimp only at h ⊢
        rw [write] at h
        rw [hp,List.map_append,List.count_append]
        simp only [List.map_cons,List.map_nil,idv]
        by_cases e : at1.val = j
        · subst e
          rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hn1).1] at h
          cases h
          rw [zv,nv]; simp
        · rw [List.getElem?_set_ne e] at h
          have none_ : [at1.val].count j = 0 := List.count_eq_zero.mpr (by simpa using Ne.symm e)
          rw [none_]
          exact count j m h
    · obtain rfl : core.result.Result.Err () = r := by
        unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from at hr
        rw [dite_eq_right small] at hr
        exact ok_inj hr
      obtain rfl : none = o2 := by simpa [core.result.Result.ok] using ho2
      obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := by simpa [core.option.Try.branch] using hcf
      dsimp only
      refine Gives.step fun o3 h3 => Gives.ret fun found e => ?_
      subst e
      simp [core.option.FromResidual.from_residual] at h3

/-- **The places of a job's keys among all.** -/
theorem ranks_ok {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copy : core.marker.Copy K) (keys all : Slice K) (sorted : Strict below all.val) :
    Gives (few.ranks copy ord keys all) fun r => r.val.map (·.val) = keys.val.map (rank below all.val) := by
  unfold few.ranks
  refine Gives.step (m := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter keys) fun it hit => ?_
  obtain rfl : it = ⟨keys,0⟩ := by
    have : ok (⟨keys,0⟩ : core.slice.iter.Iter K) = ok it := hit
    exact (ok_inj this).symm
  unfold few.ranks_loop
  refine Gives.loops (fun (x : core.slice.iter.Iter K × alloc.vec.Vec Std.Usize) => x.1.slice = keys ∧
    x.2.val.map (·.val) = (keys.val.take x.1.i).map (rank below all.val)) ?_ ⟨rfl,by simp [alloc.vec.Vec.with_capacity]⟩
  rintro ⟨⟨s,i⟩,out⟩ ⟨rfl,so⟩
  dsimp only at so ⊢
  unfold few.ranks_loop.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  cases here : s.val[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp here
    rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
    cases ok_inj hn
    refine Gives.ret ?_
    rw [List.take_of_length_le past] at so
    exact so
  | some x =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
    cases ok_inj hn
    refine Gives.step fun n hp => Gives.step fun out1 h1 => Gives.ret ⟨rfl,?_⟩
    -- The keys below `x` come first.
    have cut : ∀ (l : List K), Strict below l → ∀ j (h : j < l.length), below l[j] x = decide (j < rank below l x) := by
      intro l hl
      induction hl with
      | nil => intro j h; simp at h
      | @cons a rest first _ ih =>
        intro j h
        unfold rank at ih ⊢
        rw [List.countP_cons]
        by_cases low : below a x = true
        · cases j with
          | zero => simp [low]
          | succ j =>
            have := ih j (by simpa using h)
            simp only [List.getElem_cons_succ,this,low,ite_true]
            congr 1
            exact propext ⟨fun h => by omega,fun h => by omega⟩
        · have low : below a x = false := by simpa using low
          -- Nothing behind it is below `x` either.
          have none_ : ∀ b ∈ rest, below b x = false := fun b m => laws.order.2.2 x a b low (laws.order.2.1 a b (first b m))
          have zero : rest.countP (below · x) = 0 := List.countP_eq_zero.mpr fun b m => by simp [none_ b m]
          rw [zero,low]
          cases j with
          | zero => simp [low]
          | succ j => simp [none_ _ (List.getElem_mem _)]
    obtain ⟨m,run,mv⟩ := Straight.result (core.slice.Slice.partition_point.spec
      (few.ranks.closure.Insts.CoreOpsFunctionFnMutTupleShared3KBool copy ord) all x (rank below all.val x) List.countP_le_length (fun j h => by
        change (do let b ← ord.partialOrdInst.lt all.val[j] x; ok (b,x)) = _
        rw [laws.order.1,← cut all.val sorted j h]
        simp))
    obtain rfl : n = m := ok_inj (hp.symm.trans run)
    rw [pushed _ h1,List.map_append,so,List.take_succ_eq_append_getElem lt,List.map_append,at_]
    simp [mv]

/-- The next numbered item of a slice. -/
theorem numbered {α : Type} {s : Slice α} {i : Nat} {c : Std.Usize} (same : c.val = i) :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,i⟩,c⟩) fun r =>
      match r.1 with
      | none => s.val.length ≤ i
      | some p => p.1 = c ∧ s.val[i]? = some p.2 ∧ ∃ d : Std.Usize, r.2 = ⟨⟨s,i+1⟩,d⟩ ∧ d.val = i+1 := by
  have cap : s.val.length ≤ Std.Usize.max := s.property
  by_cases h : i < s.val.length
  · obtain ⟨d,add,dv⟩ := Straight.result (Std.Usize.add_spec (x := c) (y := 1#usize) (by simp; omega))
    have h' : i < s.len.val := h
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_left h',bind_ok,bind_tc_ok,add]
    refine Gives.ret ?_
    dsimp only
    exact ⟨rfl,List.getElem?_eq_getElem h,d,rfl,by simp at dv; omega⟩
  · have h' : ¬i < s.len.val := h
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.slice.iter.IteratorSliceIter.next,dite_eq_right h',bind_ok,bind_tc_ok]
    exact Gives.ret (Nat.not_lt.mp h)

/-- An item of a slice, if it is there. -/
theorem got_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

/-- **Counts by the places of their keys.** -/
theorem spread_ok (counts rs : Slice Std.Usize) (len : Std.Usize) (once : (rs.val.map (·.val)).Nodup) :
    Gives (few.spread counts rs len) fun r => r.val.length = len.val ∧ (∀ (j : Nat) (q n : Std.Usize), rs.val[j]? = some q → counts.val[j]? = some n → r.val[q.val]? = some n) ∧
      ∀ b < len.val, (∀ q ∈ rs.val, q.val ≠ b) → r.val[b]? = some 0#usize := by
  unfold few.spread
  obtain ⟨zero,made,zv,zl⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize len rfl)
  rw [made]
  refine Gives.step fun z hz => ?_
  obtain rfl : zero = z := ok_inj hz
  refine Gives.step (m := core.slice.Slice.iter rs) fun it hit => Gives.step fun it' hit' => ?_
  obtain rfl : it = ⟨rs,0⟩ := by
    have : ok (⟨rs,0⟩ : core.slice.iter.Iter Std.Usize) = ok it := hit
    exact (ok_inj this).symm
  obtain rfl : it' = ⟨⟨rs,0⟩,0#usize⟩ := by
    have : ok (⟨⟨rs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize)) = ok it' := hit'
    exact (ok_inj this).symm
  unfold few.spread_loop
  refine Gives.loops (fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Std.Usize) × alloc.vec.Vec Std.Usize) => ∃ i, x.1.iter = ⟨rs,i⟩ ∧ x.1.count.val = i ∧ i ≤ rs.val.length ∧ x.2.val.length = len.val ∧
    (∀ (j : Nat) (q n : Std.Usize), j < i → rs.val[j]? = some q → counts.val[j]? = some n → x.2.val[q.val]? = some n) ∧
      ∀ b < len.val, (∀ q ∈ rs.val.take i, q.val ≠ b) → x.2.val[b]? = some 0#usize) ?_
    ⟨0,rfl,rfl,Nat.zero_le _,by simpa using zl,fun _ _ _ h => absurd h (Nat.not_lt_zero _),fun b h _ => by rw [zv]; simp [h]⟩
  rintro ⟨⟨it,c⟩,all⟩ ⟨i,rfl,same,inside,size,put,rest⟩
  dsimp only at same size put rest ⊢
  unfold few.spread_loop.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  have hn := numbered same _ hn
  cases o with
  | none =>
    have hn : rs.val.length ≤ i := hn
    refine Gives.ret ⟨size,fun j q n h => put j q n (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h,fun b h no => rest b h fun q m => no q (List.mem_of_mem_take m)⟩
  | some p =>
    obtain ⟨at_,q⟩ := p
    obtain ⟨rfl,hq,d,rfl,dv⟩ := hn
    dsimp only at hq ⊢
    refine Gives.step fun n h1 => Gives.step fun ⟨old,back⟩ h2 => Gives.ret ?_
    have h1 := got_slice _ h1
    obtain ⟨h2,wrote⟩ := got_mut _ h2
    dsimp only at h2 wrote
    have lt := (List.getElem?_eq_some_iff.mp hq).1
    have qlt := (List.getElem?_eq_some_iff.mp h2).1
    refine ⟨i+1,rfl,dv,lt,by rw [wrote]; simpa using size,fun j q' n' hj h3 h4 => ?_,fun b h no => ?_⟩
    · rw [wrote]
      by_cases e : j = i
      · subst e
        cases hq.symm.trans h3
        rw [same] at h1
        cases h1.symm.trans h4
        simp [qlt]
      · have apart : q.val ≠ q'.val := by
          intro eq
          have a : (rs.val.map (·.val))[i]? = some q.val := by simp [hq]
          have b : (rs.val.map (·.val))[j]? = some q.val := by simp [h3,eq]
          exact e ((List.Nodup.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.mp h3).1) once).mp (b.trans a.symm))
        rw [List.getElem?_set_ne apart]
        exact put j q' n' (by omega) h3 h4
    · rw [List.take_succ_eq_append_getElem lt] at no
      have := (List.getElem?_eq_some_iff.mp hq).2
      rw [wrote,List.getElem?_set_ne (no q (by simp [this]))]
      exact rest b h fun q m => no q (List.mem_append_left _ m)

/-- **What stands at some places.** -/
theorem gather_ok (all rs : Slice Std.Usize) : Gives (few.gather all rs) fun r => r.val.length = rs.val.length ∧
    ∀ (j : Nat) (q : Std.Usize), rs.val[j]? = some q → ∃ n, all.val[q.val]? = some n ∧ r.val[j]? = some n := by
  unfold few.gather
  refine Gives.step (m := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter rs) fun it hit => ?_
  obtain rfl : it = ⟨rs,0⟩ := by
    have : ok (⟨rs,0⟩ : core.slice.iter.Iter Std.Usize) = ok it := hit
    exact (ok_inj this).symm
  unfold few.gather_loop
  refine Gives.loops (fun (x : core.slice.iter.Iter Std.Usize × alloc.vec.Vec Std.Usize) => x.1.slice = rs ∧ x.1.i ≤ rs.val.length ∧ x.2.val.length = x.1.i ∧
    ∀ (j : Nat) (q : Std.Usize), j < x.1.i → rs.val[j]? = some q → ∃ n, all.val[q.val]? = some n ∧ x.2.val[j]? = some n) ?_
    ⟨rfl,Nat.zero_le _,by simp [alloc.vec.Vec.with_capacity],fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨⟨s,i⟩,out⟩ ⟨rfl,inside,size,so⟩
  dsimp only at inside size so ⊢
  unfold few.gather_loop.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  cases here : s.val[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp here
    rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
    cases ok_inj hn
    exact Gives.ret ⟨by omega,fun j q h => so j q (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩
  | some x =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
    cases ok_inj hn
    refine Gives.step fun n h1 => Gives.step fun out1 h2 => Gives.ret ⟨rfl,lt,by rw [pushed _ h2]; simp [size],fun j q hj h3 => ?_⟩
    have h1 := got_slice _ h1
    rw [pushed _ h2]
    by_cases e : j = i
    · subst e
      cases here.symm.trans h3
      exact ⟨n,h1,by simp [size]⟩
    · obtain ⟨m,a,b⟩ := so j q (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) e) h3
      exact ⟨m,a,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]; exact b⟩

private theorem extended {α : Type} (clone : core.clone.Clone α) (plain : ∀ x, clone.clone x = ok x) {v w : alloc.vec.Vec α} {s : Slice α} (run : alloc.vec.Vec.extend_from_slice clone v s = ok w) :
    w.val = v.val ++ s.val := by
  unfold alloc.vec.Vec.extend_from_slice at run
  split at run
  · obtain ⟨s',copy,run⟩ := bound run
    obtain ⟨m,copy',same,_⟩ := Straight.result (List.clone_spec (clone := clone.clone) (l := s.val) fun x _ => plain x)
    cases ok_inj (copy.symm.trans copy')
    cases ok_inj run
    simp [same]
  · simp at run

/-- **The keys of all jobs in order, each once.** -/
theorem distinct_ok {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copy : core.marker.Copy K) (plain : ∀ x, copy.cloneInst.clone x = ok x) (found : Slice (few.Found K)) :
    Gives (few.distinct copy ord found) fun r => Strict below r.val ∧ ∀ k, k ∈ r.val ↔ ∃ f ∈ found.val, k ∈ f.keys.val := by
  classical
  unfold few.distinct
  refine Gives.step (m := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter found) fun it hit => ?_
  obtain rfl : it = ⟨found,0⟩ := by
    have : ok (⟨found,0⟩ : core.slice.iter.Iter (few.Found K)) = ok it := hit
    exact (ok_inj this).symm
  refine Gives.step fun all hall => ?_
  have joined : all.val = found.val.flatMap (·.keys.val) := by
    unfold few.distinct_loop0 at hall
    revert hall
    refine Gives.loops (post := fun r : alloc.vec.Vec K => r.val = found.val.flatMap (·.keys.val))
      (fun (x : core.slice.iter.Iter (few.Found K) × alloc.vec.Vec K) => x.1.slice = found ∧ x.2.val = (found.val.take x.1.i).flatMap (·.keys.val)) ?_ ⟨rfl,by simp [alloc.vec.Vec.new]⟩ all
    rintro ⟨⟨s,i⟩,out⟩ ⟨rfl,so⟩
    dsimp only at so ⊢
    unfold few.distinct_loop0.body
    refine Gives.step fun ⟨o,it1⟩ hn => ?_
    cases here : s.val[i]? with
    | none =>
      have past := List.getElem?_eq_none_iff.mp here
      rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
      cases ok_inj hn
      rw [List.take_of_length_le past] at so
      exact Gives.ret so
    | some x =>
      obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
      rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
      cases ok_inj hn
      refine Gives.step fun out1 h1 => Gives.ret ⟨rfl,?_⟩
      rw [extended _ plain h1,so,List.take_succ_eq_append_getElem lt,at_]
      simp [alloc.vec.Vec.deref]
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut all)) fun ⟨s,back⟩ hs => ?_
  refine Gives.step fun s1 hs1 => ?_
  dsimp only
  have wrote : ∀ y, (back y).val = y.val := fun y => by
    have := ok_inj hs
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
    rw [← this.2]; rfl
  have sv : s.val = all.val := by
    have := ok_inj hs
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
    rw [← this.1]; rfl
  obtain ⟨s2,run,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec ord s below laws.order)
  obtain rfl : s1 = s2 := ok_inj (hs1.symm.trans run)
  -- `l` has the keys of all jobs in order, some of them more than once.
  generalize hl : back s1 = l
  have lv : l.val = s1.val := by rw [← hl]; exact wrote s1
  have holds : ∀ k, k ∈ l.val ↔ ∃ f ∈ found.val, k ∈ f.keys.val := fun k => by
    rw [lv,perm.mem_iff,sv,joined,List.mem_flatMap]
  rw [← lv] at sorted
  refine Gives.step fun it1 hit1 => ?_
  obtain rfl : it1 = ⟨alloc.vec.Vec.deref l,0⟩ := by
    have : ok (⟨alloc.vec.Vec.deref l,0⟩ : core.slice.iter.Iter K) = ok it1 := hit1
    exact (ok_inj this).symm
  have dl : (alloc.vec.Vec.deref l).val = l.val := by simp [alloc.vec.Vec.deref]
  generalize alloc.vec.Vec.deref l = ls at dl
  rw [← dl] at sorted holds
  clear hit1 lv hl
  have self : ∀ a, below a a = false := fun a => by
    cases yes : below a a with
    | false => rfl
    | true => have := laws.order.2.1 a a yes; rw [yes] at this; cases this
  unfold few.distinct_loop1
  refine Gives.loops (fun (x : core.slice.iter.Iter K × alloc.vec.Vec K) => x.1.slice = ls ∧ Strict below x.2.val ∧ (∀ k, k ∈ x.2.val ↔ k ∈ ls.val.take x.1.i) ∧
    ∀ k, x.2.val.getLast? = some k → ∀ a ∈ x.2.val, a = k ∨ below a k = true) ?_
    ⟨rfl,by simp [Strict,alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity],by simp [alloc.vec.Vec.with_capacity]⟩
  rintro ⟨⟨s,i⟩,out⟩ ⟨rfl,strict,same,top⟩
  dsimp only at strict same top ⊢
  unfold few.distinct_loop1.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  cases here : s.val[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp here
    rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
    cases ok_inj hn
    rw [List.take_of_length_le past] at same
    exact Gives.ret ⟨strict,fun k => (same k).trans (holds k)⟩
  | some x =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
    cases ok_inj hn
    -- Nothing before the key is above it.
    have before : ∀ a ∈ out.val, below x a = false := by
      intro a m
      obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp ((same a).mp m)
      rw [List.length_take] at hj
      obtain ⟨ji,js⟩ := Nat.lt_min.mp hj
      rw [List.getElem_take] at e
      rw [← e,← at_]
      exact List.pairwise_iff_getElem.mp sorted j i js lt ji
    refine Gives.step (m := core.slice.Slice.last (alloc.vec.Vec.deref out)) fun o1 ho1 => Gives.step fun b hb => ?_
    obtain rfl : out.val.getLast? = o1 := by
      have : ok (alloc.vec.Vec.deref out).val.getLast? = ok o1 := ho1
      simpa [alloc.vec.Vec.deref] using ok_inj this
    have next : ∀ k, k ∈ s.val.take (i+1) ↔ k ∈ out.val ∨ k = x := fun k => by
      rw [List.take_succ_eq_append_getElem lt,at_,List.mem_append,← same k,List.mem_singleton]
    -- The test is whether the key is new.
    have new_ : b = true ↔ out.val.getLast? ≠ some x := by
      cases e : out.val.getLast? with
      | none =>
        rw [e] at hb
        have : ok true = ok b := hb
        simp [← ok_inj this]
      | some k =>
        rw [e] at hb
        obtain ⟨d,run,is⟩ := laws.ne k x
        have hb : ord.eqInst.partialEqInst.ne k x = ok b := hb
        obtain rfl : d = b := ok_inj (run.symm.trans hb)
        rw [is]; simp
    by_cases fresh : b = true
    · rw [ite_eq_left fresh]
      refine Gives.step fun out1 h1 => ?_
      have h1 := pushed _ h1
      have under : ∀ a ∈ out.val, below a x = true := by
        intro a m
        by_contra no
        have no : below a x = false := by simpa using no
        obtain rfl := laws.total a x no (before a m)
        cases e : out.val.getLast? with
        | none => rw [List.getLast?_eq_none_iff.mp e] at m; cases m
        | some k =>
          rcases top k e a m with rfl | up
          · exact new_.mp fresh e
          · rw [before k (List.mem_of_getLast? e)] at up; cases up
      refine Gives.ret ⟨rfl,?_,fun k => ?_,fun k hk a m => ?_⟩
      · change Strict below out1.val
        rw [h1]
        exact List.pairwise_append.mpr ⟨strict,List.pairwise_singleton _ _,fun a m b mb => by rw [List.mem_singleton.mp mb]; exact under a m⟩
      · change k ∈ out1.val ↔ _
        rw [h1,next,List.mem_append,List.mem_singleton]
      · change out1.val.getLast? = _ at hk
        change a ∈ out1.val at m
        rw [h1] at hk m
        obtain rfl : x = k := by simpa using hk
        rcases List.mem_append.mp m with m | m
        · exact .inr (under a m)
        · exact .inl (List.mem_singleton.mp m)
    · rw [ite_eq_right fresh]
      have old : out.val.getLast? = some x := by
        by_contra no
        exact fresh (new_.mpr no)
      refine Gives.ret ⟨rfl,strict,fun k => ?_,top⟩
      change k ∈ out.val ↔ _
      rw [next]
      exact ⟨.inl,fun h => h.elim id fun e => e ▸ List.mem_of_getLast? old⟩

/-! ### Own numbers and places among all keys -/

private theorem advanced {c next : Slice Std.Usize} {id at_ : Std.Usize} (run : advance c id = ok (at_,next)) :
    c.val[id.val]? = some at_ ∧ ∃ m, next.val = c.val.set id.val m ∧ ∀ (d : Slice Std.Usize) (j : Std.Usize), d.val[j.val]? = some at_ →
      ∃ next', advance d j = ok (at_,next') ∧ next'.val = d.val.set j.val m := by
  unfold advance at run ⊢
  have opened : ∀ (d : Slice Std.Usize) (j x : Std.Usize), d.val[j.val]? = some x → ∃ back, Slice.index_mut_usize d j = ok (x,back) ∧ ∀ y, (back y).val = d.val.set j.val y := by
    intro d j x h
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨⟨x',back⟩,go,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec d j lt)
    exact ⟨d.set j,by rw [go,e],fun y => by simp⟩
  have here : ∃ x, c.val[id.val]? = some x := by
    obtain ⟨p,go,_⟩ := bound run
    unfold Slice.index_mut_usize at go
    obtain ⟨x,go,_⟩ := bound go
    exact ⟨x,got_slice x go⟩
  obtain ⟨x,hx⟩ := here
  obtain ⟨back,go,wrote⟩ := opened c id x hx
  rw [go] at run
  simp only [bind_ok,bind_tc_ok,uncurry] at run
  obtain ⟨m,add,run⟩ := bound run
  have run := ok_inj run
  simp only [Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  refine ⟨hx,m,wrote m,fun d j h => ?_⟩
  obtain ⟨back',go',wrote'⟩ := opened d j x h
  refine ⟨back' m,?_,wrote' m⟩
  rw [go']
  simp only [bind_ok,bind_tc_ok,uncurry,add]

/-- Cursors for a job's own numbers go where the cursors for all keys go. -/
theorem walk_through {rs : List Std.Usize} (once : (rs.map (·.val)).Nodup) : ∀ (ids : List Std.Usize) (own wide : Slice Std.Usize),
    (∀ (j : Nat) (q : Std.Usize), rs[j]? = some q → ∃ n, wide.val[q.val]? = some n ∧ own.val[j]? = some n) → (∀ id ∈ ids, id.val < rs.length) →
    ∀ out last, walk wide (ids.map fun id => rs.getD id.val 0#usize) = ok (out,last) → ∃ last', walk own ids = ok (out,last')
  | [], own, _, _, _, out, last, run => by
    have run := ok_inj run
    simp only [Prod.mk.injEq] at run
    exact ⟨own,by rw [← run.1]; rfl⟩
  | id :: ids, own, wide, same, small, out, last, run => by
    have lt := small id (by simp)
    have named : rs[id.val]? = some (rs.getD id.val 0#usize) := by simp [List.getD_eq_getElem?_getD,lt]
    rw [List.map_cons] at run
    generalize rs.getD id.val 0#usize = q at named run
    unfold walk at run ⊢
    obtain ⟨⟨at_,next⟩,one,run⟩ := bound run
    obtain ⟨⟨rest,last1⟩,two,run⟩ := bound run
    obtain ⟨here,m,nv,other⟩ := advanced one
    obtain ⟨n,a,b⟩ := same id.val q named
    cases here.symm.trans a
    obtain ⟨next',one',nv'⟩ := other own id b
    obtain ⟨last',more⟩ := walk_through once ids next' next (fun j r h => by
      rw [nv,nv']
      by_cases e : id.val = j
      · subst e
        cases named.symm.trans h
        exact ⟨m,by simp [(List.getElem?_eq_some_iff.mp a).1],by simp [(List.getElem?_eq_some_iff.mp b).1]⟩
      · have apart : q.val ≠ r.val := fun eq => e ((List.Nodup.getElem?_inj (by simpa using lt) once).mp (by simp [named,h,eq]))
        rw [List.getElem?_set_ne apart,List.getElem?_set_ne e]
        exact same j r h) (fun i m => small i (by simp [m])) rest last1 two
    have run := ok_inj run
    simp only [Prod.mk.injEq] at run
    exact ⟨last',by simp only [one',more,bind_ok,bind_tc_ok,uncurry]; rw [← run.1]⟩

private theorem count_through {φ : Nat → Nat} {l : List Nat} {j : Nat} (h : ∀ a ∈ l, φ a = φ j → a = j) : (l.map φ).count (φ j) = l.count j := by
  rw [List.count,List.countP_map,List.count]
  refine List.countP_congr fun a m => ?_
  simp only [Function.comp,beq_iff_eq]
  exact ⟨h a m,fun e => e ▸ rfl⟩

/-- A job's values by the places of their keys. -/
def row (rs : List Std.Usize) (f : few.Found K) : List Std.Usize := f.plan.ids.val.map fun id => rs.getD id.val 0#usize

theorem Finds.small {k : T → K} {chunk : List T} {f : few.Found K} (h : Finds k chunk f) : ∀ id ∈ f.plan.ids.val, id.val < f.keys.val.length := by
  intro id m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨id',a,b⟩ := h.key i (chunk[i]'(by rw [← h.ids]; exact hi)) (List.getElem?_eq_getElem _)
  rw [List.getElem?_eq_getElem hi] at a
  cases a
  exact (List.getElem?_eq_some_iff.mp b).1

theorem row_ok {below : K → K → Bool} {k : T → K} {chunk : List T} {f : few.Found K} {all : List K} (h : Finds k chunk f) {rs : List Std.Usize}
    (ranks : rs.map (·.val) = f.keys.val.map (rank below all)) : nats (row rs f) = chunk.map fun x => rank below all (k x) := by
  refine List.ext_getElem (by simp [nats,row,h.ids]) fun i hi hj => ?_
  have hj : i < chunk.length := by simpa using hj
  obtain ⟨id,a,b⟩ := h.key i chunk[i] (List.getElem?_eq_getElem hj)
  have c := congrArg (·[id.val]?) ranks
  simp only [List.getElem?_map,b,Option.map_some] at c
  obtain ⟨q,hq,qv⟩ := Option.map_eq_some_iff.mp c
  have : f.plan.ids.val[i]'(by rw [h.ids]; exact hj) = id := (List.getElem?_eq_some_iff.mp a).2
  simp [nats,row,this,List.getD_eq_getElem?_getD,hq,qv]

theorem counted_ok {k : T → K} {chunk : List T} {f : few.Found K} (h : Finds k chunk f) {rs : List Std.Usize} (once : (rs.map (·.val)).Nodup)
    (size : rs.length = f.keys.val.length) {buckets : Std.Usize} (within : ∀ q ∈ rs, q.val < buckets.val) {plan : Plan Std.U8} (width : plan.cursors.val.length = buckets.val)
    (put : ∀ (j : Nat) (q n : Std.Usize), rs[j]? = some q → f.plan.cursors.val[j]? = some n → plan.cursors.val[q.val]? = some n)
    (rest : ∀ b < buckets.val, (∀ q ∈ rs, q.val ≠ b) → plan.cursors.val[b]? = some 0#usize) : Counted buckets.val (row rs f) plan := by
  let zero : Slice Std.Usize := .from (List.replicate buckets.val 0#usize) (by simp; scalar_tac)
  have zv : zero.val = List.replicate buckets.val 0#usize := by simp [zero]
  have none_ : ∀ b, (nats zero.val).getD b 0 = 0 := fun b => by
    rw [zv]; simp only [nats,List.map_replicate,List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> rfl
  have named : ∀ j < rs.length, rs[j]? = some (rs.getD j 0#usize) := fun j lt => by simp [List.getD_eq_getElem?_getD,lt]
  have cap : f.plan.ids.val.length ≤ Std.Usize.max := f.plan.ids.property
  obtain ⟨out,last,run,_,ll,lv⟩ := walk_exact (row rs f) zero (fun id m => by
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    rw [zv,List.length_replicate]
    exact within _ (List.mem_of_getElem? (named _ (by rw [size]; exact h.small i mi)))) (fun b => by
    have := List.count_le_length (a := b) (l := nats (row rs f))
    rw [none_]
    simp only [nats,row,List.length_map] at this ⊢
    omega)
  refine ⟨zero,out,last,by rw [zv]; simp [nats],run,?_⟩
  have zl : zero.val.length = buckets.val := by rw [zv]; simp
  refine List.ext_getElem (by omega) fun b h1 h2 => UScalar.eq_of_val_eq ?_
  have mine := lv b (by omega)
  rw [none_,Nat.zero_add] at mine
  have lb : (nats last.val).getD b 0 = (last.val[b]).val := by simp [nats,List.getD_eq_getElem?_getD,h1]
  rw [← lb,mine]
  have as_ : nats (row rs f) = (f.plan.ids.val.map (·.val)).map fun j => (rs.getD j 0#usize).val := by simp [nats,row,List.map_map,Function.comp_def]
  by_cases some_ : ∃ q ∈ rs, q.val = b
  · obtain ⟨q,mq,rfl⟩ := some_
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mq
    have jq := named j hj
    have hj' : j < f.plan.cursors.val.length := by rw [h.few_,← size]; exact hj
    have there := put j rs[j] _ (List.getElem?_eq_getElem hj) (List.getElem?_eq_getElem hj')
    rw [List.getElem?_eq_getElem h2,Option.some.injEq] at there
    rw [there,h.count j _ (List.getElem?_eq_getElem hj'),as_]
    have e : (rs[j]).val = (rs.getD j 0#usize).val := by rw [List.getElem?_eq_getElem hj] at jq; rw [← Option.some.inj jq]
    rw [e]
    refine count_through (φ := fun j => (rs.getD j 0#usize).val) fun a m eq => ?_
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    have small : i.val < rs.length := by rw [size]; exact h.small i mi
    exact (List.Nodup.getElem?_inj (by simpa using small) once).mp (by simp only [List.getElem?_map,named _ small,jq,Option.map_some]; exact congrArg some eq)
  · have away : ∀ q ∈ rs, q.val ≠ b := fun q m e => some_ ⟨q,m,e⟩
    have there := rest b (by omega) away
    rw [List.getElem?_eq_getElem h2,Option.some.injEq] at there
    rw [there,show (0#usize : Std.Usize).val = 0 from rfl,List.count_eq_zero]
    intro m
    obtain ⟨q,mq,e⟩ := List.mem_map.mp m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mq
    exact away _ (List.mem_of_getElem? (named _ (by rw [size]; exact h.small i mi))) e

private theorem derefs {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- What the first loop of `positions` makes of a job. -/
structure Ranked (below : K → K → Bool) (all : List K) (f : few.Found K) (rs : alloc.vec.Vec Std.Usize) (plan : Plan Std.U8) : Prop where
  ranks : rs.val.map (·.val) = f.keys.val.map (rank below all)
  width : plan.cursors.val.length = all.length
  put : ∀ (j : Nat) (q n : Std.Usize), rs.val[j]? = some q → f.plan.cursors.val[j]? = some n → plan.cursors.val[q.val]? = some n
  rest : ∀ b < all.length, (∀ q ∈ rs.val, q.val ≠ b) → plan.cursors.val[b]? = some 0#usize

theorem rank_once {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) {all : List K} (sorted : Strict below all) {keys : List K} (once : keys.Nodup) (covers : ∀ k ∈ keys, k ∈ all) :
    (keys.map (rank below all)).Nodup := by
  refine List.Nodup.map_on (fun a ma b mb e => ?_) once
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (covers a ma)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (covers b mb)
  rw [rank_at laws sorted (List.getElem?_eq_getElem hi),rank_at laws sorted (List.getElem?_eq_getElem hj)] at e
  subst e; rfl

theorem positions_first {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copy : core.marker.Copy K) (found : Slice (few.Found K)) (keys : Slice K)
    (sorted : Strict below keys.val) (good : ∀ f ∈ found.val, f.keys.val.Nodup ∧ ∀ k ∈ f.keys.val, k ∈ keys.val) {r0 : alloc.vec.Vec (alloc.vec.Vec Std.Usize)} {p0 : alloc.vec.Vec (Plan Std.U8)}
    (re : r0.val = []) (pe : p0.val = []) :
    Gives (few.positions_loop0 copy ord ⟨found,0⟩ keys r0 p0) fun r => r.1.val.length = found.val.length ∧ r.2.val.length = found.val.length ∧
      ∀ (p : Nat) (f : few.Found K), found.val[p]? = some f → ∃ rs plan, r.1.val[p]? = some rs ∧ r.2.val[p]? = some plan ∧ Ranked below keys.val f rs plan := by
  unfold few.positions_loop0
  refine Gives.loops (fun (x : core.slice.iter.Iter (few.Found K) × alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec (Plan Std.U8)) => x.1.slice = found ∧ x.1.i ≤ found.val.length ∧
    x.2.1.val.length = x.1.i ∧ x.2.2.val.length = x.1.i ∧ ∀ (p : Nat) (f : few.Found K), p < x.1.i → found.val[p]? = some f →
      ∃ rs plan, x.2.1.val[p]? = some rs ∧ x.2.2.val[p]? = some plan ∧ Ranked below keys.val f rs plan) ?_
    ⟨rfl,Nat.zero_le _,by simp [re],by simp [pe],fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨⟨s,i⟩,ranked,plans⟩ ⟨rfl,inside,rl,pl,so⟩
  dsimp only at inside rl pl so ⊢
  unfold few.positions_loop0.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  cases here : s.val[i]? with
  | none =>
    have past := List.getElem?_eq_none_iff.mp here
    rw [LoopRounds.noItem s i (List.drop_eq_nil_of_le past)] at hn
    cases ok_inj hn
    exact Gives.ret ⟨by dsimp only; omega,by dsimp only; omega,fun p f h => so p f (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩
  | some x =>
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    rw [(LoopRounds.item s i x (s.val.drop (i+1)) (by rw [List.drop_eq_getElem_cons lt,at_])).1] at hn
    cases ok_inj hn
    obtain ⟨once,covers⟩ := good x (List.mem_of_getElem? here)
    refine Gives.step fun rs h1 => Gives.step fun v h2 => Gives.step fun plans1 h3 => Gives.step fun ranked1 h4 => Gives.ret ?_
    have ranks : rs.val.map (·.val) = x.keys.val.map (rank below keys.val) := by
      have := ranks_ok laws copy (alloc.vec.Vec.deref x.keys) keys sorted rs h1
      simpa only [derefs] using this
    obtain ⟨width,put,rest⟩ := spread_ok _ _ _ (by rw [derefs,ranks]; exact rank_once laws sorted once covers) v h2
    simp only [derefs] at put rest
    have h3 := pushed _ h3
    have h4 := pushed _ h4
    refine ⟨rfl,lt,by dsimp only; rw [h4]; simp [rl],by dsimp only; rw [h3]; simp [pl],fun p f hp hf => ?_⟩
    dsimp only at hp ⊢
    by_cases e : p = i
    · subst e
      cases here.symm.trans hf
      exact ⟨rs,_,by rw [h4,← rl]; exact last_ _ _,by rw [h3,← pl]; exact last_ _ _,ranks,by simpa using width,put,by simpa using rest⟩
    · obtain ⟨rs',plan',a,b,c⟩ := so p f (by omega) hf
      exact ⟨rs',plan',by rw [h4,List.getElem?_append_left (by omega)]; exact a,by rw [h3,List.getElem?_append_left (by omega)]; exact b,c⟩

/-- The next numbered item of a vector that is taken apart. -/
theorem numbered_vec {α : Type} {it : alloc.vec.into_iter.IntoIter α} {c : Std.Usize} :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorVecIntoIter α) ⟨it,c⟩) fun r =>
      match r.1 with
      | none => it.val = []
      | some p => p.1 = c ∧ it.val = p.2 :: r.2.iter.val ∧ r.2.count.val = c.val+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step fun ⟨o,it1⟩ h => ?_
  have h : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it1) := h
  unfold alloc.vec.into_iter.IteratorIntoIter.next at h
  split at h
  · rename_i e
    cases ok_inj h
    exact Gives.ret e
  · rename_i x l e
    cases ok_inj h
    refine Gives.step fun d hd => Gives.ret ?_
    have : d.val = c.val+1 := by
      have := UScalar.add_equiv c 1#usize
      rw [hd] at this
      simpa using this.2.1
    exact ⟨rfl,by simpa using e,this⟩

theorem positions_second (found : alloc.vec.Vec (few.Found K)) (ranked : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (plans p0 : alloc.vec.Vec (Plan Std.U8)) (pe : p0.val = []) :
    Gives (few.positions_loop1 (K := K) ⟨found,0#usize⟩ ranked plans p0) fun own => own.val.length = found.val.length ∧
      ∀ (p : Nat) (f : few.Found K), found.val[p]? = some f → ∃ rs plan mine, ranked.val[p]? = some rs ∧ plans.val[p]? = some plan ∧ own.val[p]? = some mine ∧ mine.ids = f.plan.ids ∧
        ∀ (j : Nat) (q : Std.Usize), rs.val[j]? = some q → ∃ n, plan.cursors.val[q.val]? = some n ∧ mine.cursors.val[j]? = some n := by
  unfold few.positions_loop1
  refine Gives.loops (fun (x : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter (few.Found K)) × alloc.vec.Vec (Plan Std.U8)) => x.1.iter.val = found.val.drop x.1.count.val ∧
    x.1.count.val ≤ found.val.length ∧ x.2.val.length = x.1.count.val ∧ ∀ (p : Nat) (f : few.Found K), p < x.1.count.val → found.val[p]? = some f →
      ∃ rs plan mine, ranked.val[p]? = some rs ∧ plans.val[p]? = some plan ∧ x.2.val[p]? = some mine ∧ mine.ids = f.plan.ids ∧
        ∀ (j : Nat) (q : Std.Usize), rs.val[j]? = some q → ∃ n, plan.cursors.val[q.val]? = some n ∧ mine.cursors.val[j]? = some n) ?_
    ⟨by simp,Nat.zero_le _,by simp [pe],fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  rintro ⟨⟨it,c⟩,own⟩ ⟨left,inside,ol,so⟩
  dsimp only at left inside ol so ⊢
  unfold few.positions_loop1.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  have hn := numbered_vec _ hn
  cases o with
  | none =>
    have hn : it.val = [] := hn
    rw [hn] at left
    have := congrArg List.length left
    simp only [List.length_nil,List.length_drop] at this
    exact Gives.ret ⟨by omega,fun p f h => so p f (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩
  | some q =>
    obtain ⟨at_,f⟩ := q
    obtain ⟨rfl,here,next⟩ := hn
    dsimp only at here next left inside ol so ⊢
    rw [left] at here
    have lt : at_.val < found.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
    rw [List.drop_eq_getElem_cons lt] at here
    obtain ⟨hf,rest⟩ := List.cons.inj here
    refine Gives.step fun plan h1 => Gives.step fun rs h2 => Gives.step fun v h3 => Gives.step fun own1 h4 => Gives.ret ?_
    have h1 := got _ h1
    have h2 := got _ h2
    have h4 := pushed _ h4
    obtain ⟨_,has⟩ := gather_ok _ _ v h3
    simp only [derefs] at has
    refine ⟨by change it1.iter.val = found.val.drop it1.count.val; rw [next,← rest],by change it1.count.val ≤ _; omega,by change own1.val.length = it1.count.val; rw [h4,next]; simp [ol],fun p g hp hg => ?_⟩
    change p < it1.count.val at hp
    change ∃ rs plan mine, _ ∧ _ ∧ own1.val[p]? = some mine ∧ _
    rw [h4]
    by_cases e : p = at_.val
    · subst e
      rw [List.getElem?_eq_getElem lt,hf] at hg
      cases hg
      exact ⟨rs,plan,{ f.plan with cursors := v },h2,h1,by rw [← ol]; exact last_ _ _,rfl,has⟩
    · obtain ⟨a,b,m,h5,h6,h7,h8⟩ := so p g (by omega) hg
      exact ⟨a,b,m,h5,h6,by rw [List.getElem?_append_left (by omega)]; exact h7,h8⟩

/-- A byte as a number. -/
def number (b : Std.U8) : Std.Usize := UScalar.cast .Usize b

theorem number_val (b : Std.U8) : (number b).val = b.val := by simp [number]

theorem into_number : SortScatter.Into U8.Insts.Bald_bucket_sortBucketId number := fun _ => rfl

/-- **Where the values of each job go:** together, to the slots of a stable sort by key. -/
theorem positions_ok {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copy : core.marker.Copy K) (k : T → K) (chunks : List (List T)) (found : alloc.vec.Vec (few.Found K)) (keys : Slice K)
    (sorted : Strict below keys.val) (size : found.val.length = chunks.length) (finds : ∀ p (h : p < chunks.length), Finds k chunks[p] (found.val[p]'(by omega)))
    (covers : ∀ f ∈ found.val, ∀ k ∈ f.keys.val, k ∈ keys.val) (few_ : keys.val.length < Std.Usize.max) (room : chunks.flatten.length ≤ Std.Usize.max) :
    Gives (few.positions copy ord found keys) fun own => ∃ out : List (List Std.Usize), own.val.length = chunks.length ∧ out.length = chunks.length ∧
      (∀ p (h : p < chunks.length) (h1 : p < own.val.length) (h2 : p < out.length), own.val[p].ids = (found.val[p]'(by omega)).plan.ids ∧
        ∃ last, walk own.val[p].cursors.slice (own.val[p].ids.val.map number) = ok (out[p],last)) ∧
      nats out.flatten = (List.range chunks.flatten.length).map (slot (chunks.flatten.map fun x => rank below keys.val (k x))) := by
  unfold few.positions
  refine Gives.step fun it hit => ?_
  obtain rfl : it = ⟨alloc.vec.Vec.deref found,0⟩ := by
    have : ok (⟨alloc.vec.Vec.deref found,0⟩ : core.slice.iter.Iter (few.Found K)) = ok it := hit
    exact (ok_inj this).symm
  have good : ∀ f ∈ found.val, f.keys.val.Nodup ∧ ∀ k ∈ f.keys.val, k ∈ keys.val := fun f m => by
    obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp m
    exact ⟨(finds p (by omega)).once,covers _ m⟩
  refine Gives.step fun ⟨ranked,plans⟩ h1 => ?_
  obtain ⟨rl,pl,first⟩ := positions_first laws copy (alloc.vec.Vec.deref found) keys sorted (by rw [derefs]; exact good) (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) _ h1
  simp only [derefs] at rl pl first
  refine Gives.step (m := lift (alloc.vec.Vec.deref_mut plans)) fun ⟨s,back⟩ hs => ?_
  have hs := ok_inj hs
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at hs
  obtain ⟨rfl,rfl⟩ := hs
  let rows : List (List Std.Usize) := List.zipWith (fun rs f => row rs.val f) ranked.val found.val
  have wide : rows.length = chunks.length := by simp only [rows,List.length_zipWith]; omega
  have at_ : ∀ p (h : p < chunks.length), rows[p]'(by omega) = row (ranked.val[p]'(by omega)).val (found.val[p]'(by omega)) := fun p h => by
    simp only [rows,List.getElem_zipWith]
  have held : ∀ p (h : p < chunks.length), Ranked below keys.val (found.val[p]'(by omega)) (ranked.val[p]'(by omega)) (plans.val[p]'(by omega)) := fun p h => by
    obtain ⟨rs,plan,a,b,c⟩ := first p _ (List.getElem?_eq_getElem (by omega))
    rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at a b
    rw [a,b]; exact c
  have once : ∀ p (h : p < chunks.length), ((ranked.val[p]'(by omega)).val.map (·.val)).Nodup := fun p h => by
    rw [(held p h).ranks]
    exact rank_once laws sorted (finds p h).once (covers _ (List.getElem_mem _))
  have long : ∀ p (h : p < chunks.length), (ranked.val[p]'(by omega)).val.length = (found.val[p]'(by omega)).keys.val.length := fun p h => by
    simpa using congrArg List.length (held p h).ranks
  have within : ∀ p (h : p < chunks.length), ∀ q ∈ (ranked.val[p]'(by omega)).val, q.val < keys.val.length := fun p h q m => by
    have : q.val ∈ (found.val[p]'(by omega)).keys.val.map (rank below keys.val) := by rw [← (held p h).ranks]; exact List.mem_map_of_mem m
    obtain ⟨key,mk,e⟩ := List.mem_map.mp this
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (covers _ (List.getElem_mem _) key mk)
    rw [rank_at laws sorted (List.getElem?_eq_getElem hi)] at e
    omega
  have flat : nats rows.flatten = chunks.flatten.map fun x => rank below keys.val (k x) := by
    have : rows.map nats = chunks.map (List.map fun x => rank below keys.val (k x)) := by
      refine List.ext_getElem (by simp [wide]) fun p h1 h2 => ?_
      have h : p < chunks.length := by simpa using h2
      rw [List.getElem_map,List.getElem_map,at_ p h]
      exact row_ok (finds p h) (held p h).ranks
    rw [List.map_flatten,← this]
    simp only [nats,List.map_flatten]; rfl
  have total : rows.flatten.length = chunks.flatten.length := by
    have := congrArg List.length flat
    rwa [nats,List.length_map,List.length_map] at this
  obtain ⟨starts,placed,back,run,_,same,out,all,ids,walks,slots⟩ := scatter_exact rows plans.slice (Slice.len keys) (by simpa using few_) (by omega) (by change plans.val.length = _; omega)
    (fun r mr id mi => by
      obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp mr
      have h : p < chunks.length := by omega
      rw [at_ p h] at mi
      obtain ⟨i,m,rfl⟩ := List.mem_map.mp mi
      have small := (finds p h).small i m
      rw [← long p h] at small
      have := within p h _ (List.getElem_mem small)
      simpa [List.getD_eq_getElem?_getD,small] using this)
    (fun p hp => by
      have h : p < chunks.length := by omega
      rw [at_ p h]
      exact counted_ok (finds p h) (once p h) (long p h) (by simpa using within p h) (by rw [Slice.len_val]; exact (held p h).width) (held p h).put (by rw [Slice.len_val]; exact (held p h).rest))
  rw [flat] at slots
  rw [total] at slots
  refine Gives.step fun ⟨⟨starts',placed'⟩,back'⟩ h2 => ?_
  have h2 := ok_inj (run.symm.trans h2)
  simp only [Prod.mk.injEq] at h2
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h2
  have back_ : back = fun p => p := by
    unfold prefixes at run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    have := ok_inj run
    simp only [Prod.mk.injEq] at this
    exact this.2.symm
  subst back_
  refine Gives.step (m := alloc.vec.IntoIteratorVec.into_iter found) fun ii h3 => Gives.step fun it2 h4 => ?_
  obtain rfl : found = ii := ok_inj h3
  obtain rfl : it2 = ⟨found,0#usize⟩ := by
    have : ok (⟨found,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (alloc.vec.into_iter.IntoIter (few.Found K))) = ok it2 := h4
    exact (ok_inj this).symm
  refine (positions_second found ranked ⟨placed⟩ _ (by simp [alloc.vec.Vec.with_capacity])).imp fun own ⟨ol,each_⟩ => ?_
  refine ⟨out,by omega,by omega,fun p h h1 h2 => ?_,slots⟩
  obtain ⟨rs,plan,mine,a,b,c,d,e⟩ := each_ p _ (List.getElem?_eq_getElem (by omega))
  rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at a c
  subst a c
  refine ⟨d,?_⟩
  obtain ⟨cursors,last,cv,go⟩ := walks p (by omega)
  rw [at_ p h] at go
  have b : placed.val[p]? = some plan := b
  rw [List.getElem?_eq_getElem (by omega),Option.some.injEq] at b
  rw [d]
  refine walk_through (once p h) _ _ cursors (fun j q hq => ?_) (fun id m => ?_) _ last ?_
  · rw [cv,b]; exact e j q hq
  · obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    rw [number_val,long p h]
    exact (finds p h).small i mi
  · rw [← go]
    simp only [row,List.map_map,Function.comp_def,number_val]

private theorem all_some {I α : Type} {it : core.iter.traits.iterator.Iterator I (Option α)} : ∀ {xs : List (Option α)} {i : I} (acc : List α),
    core.iter.traits.iterator.Iterator.Yields it i xs → Gives (core.option.collectVec it i acc) fun o => ∀ v, o = some v → v.val.map some = acc.reverse.map some ++ xs
  | _, _, acc, .nil stop => by
    rw [core.option.collectVec.eq_1]
    simp only [stop,bind_ok,uncurry]
    split
    · refine Gives.ret fun v eq => ?_
      cases eq
      simp
    · exact fun _ no => by simp at no
  | _, _, acc, .cons (x := none) step rest => by
    rw [core.option.collectVec.eq_1]
    simp only [step,bind_ok,uncurry]
    exact Gives.ret fun v no => by cases no
  | _, _, acc, .cons (x := some x) step rest => by
    rw [core.option.collectVec.eq_1]
    simp only [step,bind_ok,uncurry]
    exact (all_some (x :: acc) rest).imp fun o h v eq => by rw [h v eq]; simp

private theorem each_at {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], _, run => by cases ok_inj run; exact .nil
  | x :: xs, _, run => by
    unfold each at run
    obtain ⟨y,one,run⟩ := bound run
    obtain ⟨l,two,run⟩ := bound run
    cases ok_inj run
    exact .cons one (each_at two)

/-- **The whole sort.** If it returns a list, each value is at the slot that a stable sort by key gives it. -/
theorem sort_by_few_ok {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copyT : core.marker.Copy T) (copy : core.marker.Copy K)
    (plain : ∀ x, copy.cloneInst.clone x = ok x) (fn : core.ops.function.Fn F T K) (par : Par) (values : Slice T) (f : F) (k : T → K)
    (pure_ : ∀ x ∈ values.val, fn.call f x = ok (k x)) (room : values.val.length < Std.Usize.max) :
    Gives (few.sort_by_few copyT copy ord fn par values f) fun r => ∀ v, r = some v → ∃ keys : Slice K, Strict below keys.val ∧ (∀ y, y ∈ keys.val ↔ ∃ x ∈ values.val, k x = y) ∧
      SortedLists.Placed (fun x => rank below keys.val (k x)) values.val v.val := by
  unfold few.sort_by_few
  refine Gives.step fun chunk hc => Gives.step fun c h1 => Gives.step fun m h2 => Gives.step fun found h3 => ?_
  have pos : 0 < chunk.val := by
    unfold few.CHUNK at hc
    obtain ⟨z,m1,m2,zv⟩ := Straight.timesSize 16#usize 1024#usize (by simp; scalar_tac)
    obtain rfl : chunk = z := by simp_all [lift]
    rw [zv]; simp
  cases ok_inj ((ParLaws.chunks_ok par values pos).symm.trans h1)
  obtain rfl : (⟨⟨par,values,chunk⟩,f⟩ : rayon.iter.map.Map _ _) = m := ok_inj h2
  have ran := ParLaws.collect_map (ParLaws.gives_chunks par values chunk) _ _ h3
  have flat := ParLaws.pieces_flatten chunk.val pos values
  refine Gives.step (m := alloc.vec.IntoIteratorVec.into_iter found) fun ii h4 => Gives.step fun o h5 => Gives.step fun cf h6 => ?_
  obtain rfl : found = ii := ok_inj h4
  have h5 : core.option.collectVec (core.iter.traits.iterator.IteratorVecIntoIter (Option (few.Found K))) found [] = ok o := by
    obtain ⟨i,one,two⟩ := bound (show (Aeneas.Std.bind (ok found) fun i => core.option.collectVec (core.iter.traits.iterator.IteratorVecIntoIter (Option (few.Found K))) i []) = ok o from h5)
    cases ok_inj one
    exact two
  have all_ := all_some (it := core.iter.traits.iterator.IteratorVecIntoIter (Option (few.Found K))) [] (core.iter.traits.iterator.Iterator.Yields.ofVec found) o h5
  cases o with
  | none =>
    obtain rfl : core.ops.control_flow.ControlFlow.Break none = cf := by simpa [core.option.Try.branch] using h6
    exact fun r h v e => by
      subst e
      simp [core.option.FromResidual.from_residual] at h
  | some val =>
    obtain rfl : core.ops.control_flow.ControlFlow.Continue val = cf := by simpa [core.option.Try.branch] using h6
    dsimp only
    have all_ := all_ val rfl
    simp only [List.reverse_nil,List.map_nil,List.nil_append] at all_
    have at_ := List.forall₂_iff_get.mp (each_at ran)
    let chunks : List (List T) := (pieces chunk.val values).map (·.val)
    have cl : chunks.length = (pieces chunk.val values).length := List.length_map _
    have vl : val.val.length = chunks.length := by
      have := congrArg List.length all_
      rw [List.length_map] at this
      have := at_.1
      omega
    have members : ∀ part ∈ pieces chunk.val values, ∀ x ∈ part.val, x ∈ values.val := fun part mp x mx => by
      rw [← flat]; exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨part,mp,rfl⟩,mx⟩
    have finds : ∀ p (h : p < chunks.length), Finds k chunks[p] (val.val[p]'(by omega)) := fun p h => by
      have h1 : p < (pieces chunk.val values).length := by omega
      have h2 : p < found.val.length := by have := at_.1; omega
      have go := at_.2 p h1 h2
      have e : found.val[p] = some (val.val[p]'(by omega)) := by
        have := congrArg (·[p]?) all_
        simpa [List.getElem?_eq_getElem h2,List.getElem?_eq_getElem (show p < val.val.length by omega)] using this.symm
      simp only [List.get_eq_getElem,e] at go
      have := find_ok laws copy (core.ops.function.FnShared fn) f k _ (fun x m => pure_ x (members _ (List.getElem_mem h1) x m)) _ go _ rfl
      simpa only [chunks,List.getElem_map] using this
    refine Gives.step fun keys hk => ?_
    obtain ⟨sorted,holds⟩ := distinct_ok laws copy plain _ keys hk
    simp only [derefs] at holds
    rw [← derefs keys] at sorted holds
    generalize alloc.vec.Vec.deref keys = keys at *
    have exactly : ∀ y, y ∈ keys.val ↔ ∃ x ∈ values.val, k x = y := fun y => by
      rw [holds]
      constructor
      · rintro ⟨g,mg,m⟩
        obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp mg
        obtain ⟨x,mx,e⟩ := (finds p (by omega)).used y m
        exact ⟨x,by rw [← flat]; exact List.mem_flatten.mpr ⟨_,List.getElem_mem _,mx⟩,e⟩
      · rintro ⟨x,mx,rfl⟩
        rw [← flat] at mx
        obtain ⟨part,mp,mx⟩ := List.mem_flatten.mp mx
        obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp mp
        obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mx
        obtain ⟨id,_,m⟩ := (finds p hp).key i _ (List.getElem?_eq_getElem hi)
        exact ⟨_,List.getElem_mem _,List.mem_of_getElem? m⟩
    have few_ : keys.val.length < Std.Usize.max := by
      have once : keys.val.Nodup := sorted.imp fun {a b} up e => by
        subst e
        have := laws.order.2.1 a a up
        rw [up] at this; cases this
      have := (List.subperm_of_subset once (l₂ := values.val.map k) fun y m => by
        obtain ⟨x,mx,e⟩ := (exactly y).mp m
        exact List.mem_map.mpr ⟨x,mx,e⟩).length_le
      rw [List.length_map] at this
      omega
    refine Gives.step fun plans h7 => Gives.step (m := lift (alloc.vec.Vec.deref_mut plans)) fun ⟨s,back⟩ h8 => Gives.step fun ⟨v,rest⟩ h9 => Gives.ret fun w e => ?_
    have h8 := ok_inj h8
    simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at h8
    obtain ⟨rfl,_⟩ := h8
    obtain rfl : v = w := by simpa using e
    obtain ⟨out,ol,all,runs,slots⟩ := positions_ok laws copy k chunks val keys sorted vl finds
      (fun g mg y m => (holds y).mpr ⟨g,mg,m⟩) few_ (by rw [flat]; omega) plans h7
    rw [flat] at slots
    obtain ⟨r,put,good⟩ := SortScatter.place_ok into_number copyT par values chunk pos (fun x => rank below keys.val (k x)) plans.slice (by change plans.val.length = _; omega) out (by omega)
      (fun p h => by
        have h' : p < chunks.length := by omega
        have := (finds p h').ids
        simp only [chunks,List.getElem_map] at this
        rw [← this]
        exact congrArg (fun v : alloc.vec.Vec Std.U8 => v.val.length) (runs p h' (by omega) (by omega)).1.symm)
      (fun p h => (runs p (by omega) (by omega) (by omega)).2) slots
    cases ok_inj (put.symm.trans h9)
    exact ⟨keys,sorted,exactly,good⟩

/-- **It sorts as any stable sort by the key does.** -/
theorem sort_by_few_stable {ord : core.cmp.Ord K} {below : K → K → Bool} (laws : Laws ord below) (copyT : core.marker.Copy T) (copy : core.marker.Copy K)
    (plain : ∀ x, copy.cloneInst.clone x = ok x) (fn : core.ops.function.Fn F T K) (par : Par) (values : Slice T) (f : F) (k : T → K)
    (pure_ : ∀ x ∈ values.val, fn.call f x = ok (k x)) (room : values.val.length < Std.Usize.max) :
    Gives (few.sort_by_few copyT copy ord fn par values f) fun r => ∀ v, r = some v → sort.stable (sort.keyed ord fn f) values = ok v.slice := by
  refine (sort_by_few_ok laws copyT copy plain fn par values f k pure_ room).imp fun r h v e => ?_
  obtain ⟨keys,strict,holds,placed⟩ := h v e
  obtain ⟨out,run,is⟩ := ParLaws.stable_ok (cmp := sort.keyed ord fn f) (s := values) (below := fun a b => below (k a) (k b))
    ⟨fun a ma b mb => by
        obtain ⟨o,run,lt⟩ := laws.cmp (k a) (k b)
        exact ⟨o,by simp [sort.keyed,pure_ a ma,pure_ b mb,run],lt⟩,
      fun _ _ _ _ => laws.order.2.1 _ _,fun _ _ _ _ _ _ => laws.order.2.2 _ _ _⟩
  rw [run]
  congr 1
  refine Slice.ext _ _ ?_
  rw [is]
  change _ = v.val
  rw [placed.sorted]
  refine ParLaws.mergeSort_congr _ _ _ fun a ma b mb => ?_
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ((holds (k a)).mpr ⟨a,ma,rfl⟩)
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp ((holds (k b)).mpr ⟨b,mb,rfl⟩)
  rw [rank_at laws strict (List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩),rank_at laws strict (List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩)]
  have ordered := List.pairwise_iff_getElem.mp strict
  rcases Nat.lt_trichotomy i j with c | c | c
  · have up := ordered i j hi hj c
    rw [ei,ej] at up
    simp [laws.order.2.1 _ _ up,Nat.le_of_lt c]
  · subst c
    have self : below (k b) (k a) = false := by
      rw [← ei,← ej]
      cases yes : below keys.val[i] keys.val[i] with
      | false => rfl
      | true => have := laws.order.2.1 _ _ yes; rw [yes] at this; cases this
    simp [self]
  · have up := ordered j i hj hi c
    rw [ei,ej] at up
    simp [up,c]

#print axioms find_ok
#print axioms distinct_ok
#print axioms ranks_ok
#print axioms spread_ok
#print axioms gather_ok
#print axioms sort_by_few_ok
#print axioms sort_by_few_stable
end SortFew
