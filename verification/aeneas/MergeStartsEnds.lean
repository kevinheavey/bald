import MergeStarts
import MergeWideSlots
import MergeRadix
import MergeDedupEnds

/-! That the tables in input order can be built. What they hold is in
`expand_sound` and `ordered_starts_sound`. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_merge_starts bald_layout_merge_types
variable {σ : Type} [Foreign σ]

theorem walk_starts {n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) : Ends (ScanSec.in_order sec) (Walk sec st g 0) := by
  refine Returns.ends ?_ (walk_start sec st g)
  unfold ScanSec.in_order
  exact Returns.of (p := fun _ => True) (Returns.step ⟨_,rfl⟩ fun _ _ => Ends.ret trivial)

/-- The walk over a good scan never fails. -/
theorem walk_ends {n : Std.Usize} {sec : ScanSec n} {st : List FragStage} {g : FragStage → Nat} (good : GoodScan sec st g)
    {k : Nat} {w : InOrder n} (walk : Walk sec st g k w) :
    Ends (InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag.next w) fun r =>
      (st.length ≤ k → r.1 = none) ∧ ∀ f, st[k]? = some f → Walk sec st g (k+1) r.2 ∧
        ∃ o, r.1 = some o ∧ o.shard.val = g f ∧ o.in_off.val = startOf st k ∧ o.len = f.len ∧
          ∃ off, sec.offsets.val[g f]? = some off ∧ o.record.val = off.val + before g st (g f) k := by
  refine Returns.ends ?_ (walk_next good walk)
  refine Returns.of (p := fun _ => True) ?_
  unfold InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag.next
  rw [walk.order]
  refine (element_returns _).step fun x ran => ?_
  obtain ⟨keep,stop,go⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    dsimp only [uncurry]
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    exact Ends.ret trivial
  | some e =>
    obtain ⟨here,fwd⟩ := go e rfl
    dsimp only at here fwd keep
    have lt : k < st.length := by
      have := (List.getElem?_eq_some_iff.mp here).1
      have := good.size
      omega
    obtain ⟨f,at_⟩ : ∃ f, st[k]? = some f := ⟨_,List.getElem?_eq_getElem lt⟩
    have low := good.shards f (List.mem_of_getElem? at_)
    obtain ⟨e',here',value⟩ := good.entry k f at_
    rw [here] at here'
    cases here'
    have shard : (core.convert.num.FromUsizeU16.from (e &&& 31#u16)).val = g f := by rw [entry_shard,value]; omega
    have short : (⟨e.bv >>> 5⟩ : Std.U16).val = min f.len.val 2047 := by rw [entry_short,value]; omega
    dsimp only [uncurry]
    simp only [core.option.Try.branch,lift,bind_ok,bits,order_long,(shl5 _).1,(shl5 _).2,(shr5 _).1,(shr5 _).2,mask5.1,mask5.2]
    generalize core.convert.num.FromUsizeU16.from (e &&& 31#u16) = sh at shard
    generalize (⟨e.bv >>> 5⟩ : Std.U16) = cut at short
    obtain ⟨off,r,start,off_,here_r,_,_⟩ := good.record k f at_
    obtain ⟨x,nx,vx⟩ := walk.next _ _ off_
    have room := (List.getElem?_eq_some_iff.mp nx).1
    refine (read_array (by rw [shard]; exact room)).step fun i4 idx => ?_
    have idx := at_array i4 idx
    rw [shard,nx] at idx
    cases idx
    have inside := (List.getElem?_eq_some_iff.mp here_r).1
    have := good.records
    have := good.small
    obtain ⟨next,run,wraps,sum⟩ := Straight.plus32 x 1#u32 (by scalar_tac)
    simp only [run,wraps,bind_ok]
    refine (write_array (by rw [shard]; exact room)).step fun a set_ => ?_
    have upto := start_mono st (Nat.succ_le_of_lt lt)
    rw [start_step at_] at upto
    have fits := good.total
    have total : (longs st (k+1)).length ≤ (longs st st.length).length := (longs_grow st (Nat.succ_le_of_lt lt)).length_le
    have grown := congrArg List.length (longs_step at_)
    have whole := congrArg List.length good.long
    rw [List.length_map] at whole
    have most := sec.long.property
    refine Ends.step (mid := fun p => p.1.val ≤ f.len.val) ?_ fun p le => ?_
    · unfold ordered_len
      simp only [order_long,bind_ok]
      split
      · rename_i yes
        have big : 2047 ≤ f.len.val := by
          have := congrArg UScalar.val yes
          rw [short] at this
          have : min f.len.val 2047 = 2047 := this
          omega
        rw [ite_eq_left big,List.length_append] at grown
        simp only [List.length_cons,List.length_nil] at grown
        obtain ⟨t1,run1,wraps1,_⟩ := Straight.plusSize w.taken 1#usize (by
          rw [walk.taken]
          have : (1#usize : Std.Usize).val = 1 := rfl
          omega)
        refine (read_slice (by rw [walk.long,walk.taken]; omega)).step fun l got_ => ?_
        have got_ := at_slice l got_
        rw [walk.long,walk.taken] at got_
        have same : (sec.long.val.map fun l => (l.in_off.val,l.len.val))[(longs st k).length]? = some (l.in_off.val,l.len.val) := by
          rw [List.getElem?_map,got_]; rfl
        rw [good.long] at same
        obtain ⟨more,eq⟩ := longs_grow st (Nat.succ_le_of_lt lt)
        rw [← eq,longs_step at_,ite_eq_left big,List.append_assoc,List.getElem?_append_right (le_refl _)] at same
        simp only [Nat.sub_self,List.cons_append,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at same
        simp only [run1,wraps1,lift,bind_ok]
        exact Ends.ret (by dsimp only; omega)
      · simp only [lift,bind_ok]
        refine Ends.ret ?_
        have : (core.convert.num.FromU32U16.from cut).val = cut.val := by simp
        dsimp only
        omega
    · obtain ⟨len,taken⟩ := p
      dsimp only at le
      obtain ⟨t2,run2,wraps2,sum2⟩ := Straight.plus32 w.in_off len (by
        rw [walk.in_off]
        scalar_tac)
      dsimp only [uncurry]
      simp only [run2,wraps2,bind_ok]
      exact Ends.ret trivial

theorem expand_ends {T T2 : Type} {n : Std.Usize} (inst : core.ops.function.Fn T2 (OrderedFrag × T) MergeFrag)
    (storage : bald_input_storage.LinkStorage) (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (good : GoodScan sec st g)
    (results : Slice T) (expand : T2) (all : results.val.length = st.length)
    (rows : ∀ (o : OrderedFrag) (t : T), results.val[o.record.val]? = some t → (∃ f ∈ st, o.shard.val = g f) → Returns (inst.call expand (o,t))) :
    Ends (expand_table inst storage sec results expand) fun r => r.val.length = st.length ∧
      ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ row, r.val[k]? = some row ∧
        RowOf sec st g results.val (fun o t => inst.call expand (o,t)) k f row := by
  refine Returns.ends ?_ (expand_sound inst storage sec st g good results expand)
  refine Returns.of (p := fun _ => True) ?_
  unfold expand_table
  refine Returns.step (m := massert _) ⟨_,Straight.holds _ (UScalar.eq_of_val_eq (by simp [good.size,all]))⟩ fun _ _ => ?_
  simp only [bald_input_storage.LinkStorage.slice_zeroed,core.slice.Slice.iter_mut,bind_ok]
  dsimp only [uncurry]
  refine Ends.step (walk_starts sec st g) fun fragments started => ?_
  refine Ends.step (mid := fun _ => True) ?_ fun _ _ => Ends.ret trivial
  generalize zero : (Slice.from (List.replicate (Slice.len results).val (default : MergeFrag)) _ : Slice MergeFrag) = rows_
  have zeros : rows_.val.length = st.length := by rw [← zero]; simp [all]
  clear zero
  unfold expand_table_loop
  refine Ends.loops (fun x : core.slice.iter.IterMut MergeFrag × Refill × InOrder n => ∃ k, k ≤ st.length ∧
      x.1.slice.val.length = st.length ∧ x.1.i = k ∧ Walk sec st g k x.2.2) (fun x => st.length - x.1.i) ?_
    ⟨0,Nat.zero_le _,zeros,rfl,started⟩
  rintro ⟨iter,back,walker⟩ ⟨k,within,len,pos,walk⟩
  dsimp only at len pos walk
  dsimp only [uncurry]
  unfold expand_table_loop.body
  refine (element_mut_returns iter).step fun x next => ?_
  obtain ⟨y,run,same,nothing,cases_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec iter)
  rw [next] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨o,iter1,next_back⟩ := x
  dsimp only at same nothing cases_
  cases o with
  | none => exact Ends.ret trivial
  | some old =>
    obtain ⟨lt,_,fwd,write⟩ := cases_
    have lt : k < st.length := by rw [← len,← pos]; exact lt
    have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
    refine Ends.step (walk_ends good walk) fun x ⟨_,next_⟩ => ?_
    obtain ⟨walk1,o,eq,shard,in_off,length,off,off_,record⟩ := next_ _ at_
    obtain ⟨o1,walker1⟩ := x
    dsimp only at eq walk1
    subst eq
    dsimp only
    obtain ⟨off',r,start,off'_,here_r,_,_⟩ := good.record k _ at_
    rw [off_] at off'_
    cases off'_
    have inside := (List.getElem?_eq_some_iff.mp here_r).1
    have := good.records
    refine (read_slice (by omega)).step fun t got_ => (rows o t (at_slice t got_) ⟨_,List.mem_of_getElem? at_,shard⟩).step fun row made => Ends.ret ?_
    exact ⟨⟨k+1,lt,by dsimp only; rw [same]; exact len,by dsimp only; omega,walk1⟩,by dsimp only; omega⟩

/-- An iterator that gives the fragments and does not fail. -/
def Lasts {T : Type} (inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)) (walks : Nat → T → Prop) : Prop :=
  ∀ k it, walks k it → Returns (inst.next it)

theorem starts_grow {st : List FragStage} (some_ : ∀ f ∈ st, 0 < f.len.val) : Grows (startOf st) (st.length + 1) := by
  intro k lt
  have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem (by omega)
  rw [start_step at_]
  have := some_ _ (List.mem_of_getElem? at_)
  omega

private def IfBuilt (r : Option bald_merge_radix.OrderedRadix) (off : Nat → Nat) (n : Nat) : Prop :=
  match r with
  | none => True
  | some ready => Indexed ready off n

private theorem collect_ends {T : Type} {inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)} {st : List FragStage} {put : Put}
    {walks : Nat → T → Prop} (feeds : Feeds inst st put walks) (lasts : Lasts inst walks) (storage : bald_input_storage.LinkStorage) (compact : Option bald_merge_radix.OrderedRadix)
    (fresh_ : IfBuilt compact (startOf st) 0)
    (count : Std.Usize) (all : count.val = st.length) (small : st.length + 1 < 2^32) (total : startOf st st.length < 2^32) (it : T) (start : walks 0 it)
    (some_ : ∀ f ∈ st, 0 < f.len.val) :
    Ends (bald_merge_starts.collect inst storage count it compact) fun t => IfBuilt t.2 (startOf st) st.length ∧ StartRows t.1.val st put := by
  refine Ends.gives ?_ (collect_sound feeds storage compact count all small total it start)
  have grows := starts_grow some_
  have low : ∀ k ≤ st.length, startOf st k < 2^32 := fun k le => Nat.lt_of_le_of_lt (start_mono st le) total
  unfold bald_merge_starts.collect
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  obtain ⟨n,run,wraps,sum⟩ := Straight.plusSize count 1#usize (by omega)
  simp only [run,wraps,lift,bald_input_storage.LinkStorage.slice_zeroed,core.slice.Slice.iter_mut,bind_ok]
  dsimp only [uncurry]
  generalize zero : (Slice.from (List.replicate n.val (default : FragStart)) _ : Slice FragStart) = blank
  have zeros : blank.val.length = st.length + 1 := by rw [← zero]; simp [sum,all]
  clear zero
  refine Ends.step (mid := fun r => IfBuilt r.1 (startOf st) st.length ∧ r.2.2.2.1.val = st.length ∧ r.2.2.2.2.slice.val.length = st.length + 1) ?_ ?_
  swap
  · rintro ⟨radix,i,o,filled,back⟩ ⟨index,full,len⟩
    dsimp only at index full len
    dsimp only [uncurry]
    rw [ite_eq_left (UScalar.eq_of_val_eq (by rw [full,all]))]
    refine (write_slice (by omega)).step fun rows _ => ?_
    exact Ends.ret index
  unfold collect_loop
  refine Ends.loops (fun x : core.slice.iter.IterMut FragStart × Starts × T × Option bald_merge_radix.OrderedRadix × Std.U32 × Std.U32 × Std.Usize =>
      ∃ k, k ≤ st.length ∧ x.1.slice.val.length = st.length + 1 ∧ x.1.i = k ∧
      (∀ im, im.slice.val.length = st.length + 1 → (x.2.1 im).slice.val.length = st.length + 1) ∧ walks k x.2.2.1 ∧
      IfBuilt x.2.2.2.1 (startOf st) k ∧ x.2.2.2.2.1.val = startOf st k ∧ x.2.2.2.2.2.2.val = k) (fun x => st.length - x.1.i) ?_
    ⟨0,Nat.zero_le _,zeros,rfl,fun _ len => len,start,fresh_,rfl,rfl⟩
  rintro ⟨iter,back,it,radix,i,o,filled⟩ ⟨k,within,len,pos,keeps,walk,index,in_off,count_⟩
  dsimp only at len pos keeps walk index in_off count_
  dsimp only [uncurry]
  unfold collect_loop.body
  refine (element_mut_returns iter).step fun x next => ?_
  obtain ⟨y,run,same,nothing,cases_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec iter)
  rw [next] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨slot,iter1,next_back⟩ := x
  dsimp only at same nothing cases_
  cases slot with
  | none =>
    have : st.length + 1 ≤ k := by rw [← len,← pos]; exact cases_.1
    omega
  | some old =>
    obtain ⟨lt,_,fwd,write⟩ := cases_
    dsimp only
    refine (lasts k it walk).step fun x fed => ?_
    obtain ⟨stop,go⟩ := feeds k it walk x fed
    obtain ⟨item,it1⟩ := x
    dsimp only at stop go
    by_cases more : k < st.length
    · have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem more
      generalize st[k] = f at at_
      obtain ⟨walk1,p,eq,put_⟩ := go f at_
      subst eq
      simp only [lift,bind_ok]
      have fits := low k within
      have cast : (UScalar.cast .U32 filled : Std.U32).val = k := by
        rw [UScalar.cast_val_eq,count_]; exact Nat.mod_eq_of_lt (by show k < 2^32; omega)
      refine Ends.step (mid := fun p => IfBuilt p.1 (startOf st) (k+1) ∧ p.2 = fun fs im => next_back im (some fs)) ?_ ?_
      · cases radix with
        | none => exact Ends.ret ⟨trivial,rfl⟩
        | some radix =>
          simp only [lift,bind_ok]
          exact Ends.step (push_ends (r := radix) index (fun j lt => grows j (by omega)) fits rfl _ i cast in_off)
            fun r valid => Ends.ret ⟨valid,rfl⟩
      rintro ⟨radix1,fn⟩ ⟨index1,eq⟩
      dsimp only at index1 eq
      subst fn
      dsimp only [uncurry]
      have room := low (k+1) more
      rw [start_step at_] at room
      obtain ⟨a,run1,wraps1,sum1⟩ := Straight.plus32 i f.len (by scalar_tac)
      obtain ⟨b,run2,wraps2,sum2⟩ := Straight.plusSize filled 1#usize (by omega)
      simp only [run1,wraps1,run2,wraps2,bind_ok]
      refine Ends.ret ⟨⟨k+1,more,by dsimp only; rw [same]; exact len,by dsimp only; omega,?_,walk1,index1,by rw [start_step at_]; dsimp only; omega,
        by dsimp only; omega⟩,by dsimp only; omega⟩
      intro im im_
      dsimp only
      rw [write]
      exact keeps _ (by simpa [Slice.setAtNat] using im_)
    · obtain rfl : k = st.length := by omega
      have eq := stop (le_refl _)
      subst eq
      refine Ends.ret ⟨index,count_,?_⟩
      dsimp only
      rw [write]
      exact keeps _ (by simp [Slice.setAtNat,same,len])

theorem build_ends {T : Type} {inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)} {st : List FragStage} {put : Put}
    {walks : Nat → T → Prop} (feeds : Feeds inst st put walks) (lasts : Lasts inst walks) (storage : bald_input_storage.LinkStorage) (compact : Bool)
    (count : Std.Usize) (all : count.val = st.length) (small : st.length + 1 < 2^32) (total : startOf st st.length < 2^32) (it : T) (start : walks 0 it)
    (some_ : ∀ f ∈ st, 0 < f.len.val) :
    Ends (FragStarts.build inst storage compact count it) fun t => Prepared t.radix ∧ StartRows t.starts.val st put := by
  unfold FragStarts.build
  refine Ends.step (mid := fun b => b = true → count.val ≤ 65536) ?_ fun isSmall bound => ?_
  · split
    · exact Ends.ret (by simp [UScalar.le_equiv])
    · exact Ends.ret (by simp)
  refine Ends.step (mid := fun r => IfBuilt r (startOf st) 0) ?_ fun radix fresh_ => ?_
  · split
    · split
      · exact Ends.ret trivial
      · exact Ends.step (new_ends true count (startOf st)) fun r valid => Ends.ret valid
    · exact Ends.ret trivial
  refine Ends.step (collect_ends feeds lasts storage radix fresh_ count all small total it start some_) ?_
  rintro ⟨starts,index⟩ ⟨built,rows⟩
  dsimp only at built rows
  have grows := starts_grow some_
  cases index with
  | some r =>
    refine Ends.step (finish_ends (r := r) built (fun k lt => grows k (by omega)) ?_ storage) fun _ ready => Ends.ret ⟨ready,rows⟩
    exact fun k lt => Nat.lt_of_le_of_lt (start_mono st (by omega)) total
  | none =>
    have size := rows.size
    have each (body : Slice FragStart) (taken : body.val = starts.val.take count.val) :
        ∀ k < body.val.length, ∃ s, body.val[k]? = some s ∧ s.in_off.val = startOf st k := by
      intro k lt
      rw [taken,List.length_take] at lt
      have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem (by omega)
      obtain ⟨s,here,value,_⟩ := rows.each k _ at_
      exact ⟨s,by rw [taken,List.getElem?_take,ite_eq_left (by omega)]; exact here,value⟩
    split <;> refine Ends.step (take_ends (by omega)) fun body taken => ?_ <;>
      have length : body.val.length = st.length := by rw [taken,List.length_take]; omega
    · have := bound ‹isSmall = true›
      exact Ends.step (narrow_ends storage body (startOf st) rfl (by omega) (fun k lt => grows k (by omega)) (each body taken))
        fun _ ready => Ends.ret ⟨ready.1,rows⟩
    · refine Ends.step (wide_ends storage body (startOf st) rfl (by omega) (fun k lt => grows k (by omega)) (each body taken)) ?_
      rintro _ ⟨slots,rfl,_,_⟩
      exact Ends.ret ⟨trivial,rows⟩

theorem ordered_starts_ends {shards n : Std.Usize} (storage : bald_input_storage.LinkStorage) (sec : ScanSec n) (st : List FragStage)
    (g : FragStage → Nat) (good : GoodScan sec st g) (small : st.length + 1 < 2^32) (results : Slice Std.U32) (all : results.val.length = st.length)
    (bases : Array Std.U32 shards) (compact : Bool) (wide : n.val = shards.val + 1) (inside : ∀ f ∈ st, g f < shards.val)
    (some_ : ∀ f ∈ st, 0 < f.len.val)
    (room : ∀ (k : Nat) (f : FragStage) (off word base : Std.U32), st[k]? = some f → sec.offsets.val[g f]? = some off →
      results.val[off.val + before g st (g f) k]? = some word → bases.val[g f]? = some base → word.val % 2^31 + base.val < 2^32) :
    Ends (ordered_starts storage sec results bases compact) fun t =>
      Prepared t.radix ∧ StartRows t.starts.val st (Moved sec st g results.val bases) := by
  refine Ends.gives ?_ (ordered_starts_sound storage sec st g good small results all bases compact)
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have most := n.hBounds
  unfold ordered_starts
  obtain ⟨m,run,wraps,sum⟩ := Straight.plusSize shards 1#usize (by scalar_tac)
  simp only [run,wraps,lift,bind_ok]
  refine Returns.step (m := massert _) ⟨_,Straight.holds _ (UScalar.eq_of_val_eq (by omega))⟩ fun _ _ => ?_
  refine Ends.step (walk_starts sec st g) fun walker started => ?_
  simp only [core.iter.traits.iterator.Iterator.map.default,bind_ok]
  refine (build_ends (moved_feeds sec st g good results bases) ?_ storage compact _ (by simpa using all) small good.total _ ⟨started,rfl⟩ some_).imp
    fun _ h => h.1
  rintro k ⟨walker,captured⟩ ⟨walk,eq⟩
  dsimp only at walk eq
  subst eq
  refine Returns.of (p := fun _ => True) ?_
  dsimp only [Results,core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next]
  refine Ends.step (walk_ends good walk) fun x ⟨stop,go⟩ => ?_
  obtain ⟨o,walker1⟩ := x
  dsimp only at stop go
  cases o with
  | none => exact Ends.ret trivial
  | some o =>
    have lt : k < st.length := by
      by_contra no
      cases stop (by omega)
    have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem lt
    generalize st[k] = f at at_
    obtain ⟨_,o',eq,shard,_,_,off,off_,record⟩ := go f at_
    cases eq
    have mf := List.mem_of_getElem? at_
    obtain ⟨off',r,_,off'_,here_r,_⟩ := good.record k f at_
    rw [off_] at off'_
    cases off'_
    have low := (List.getElem?_eq_some_iff.mp here_r).1
    have := good.records
    have low' := inside f mf
    have size : bases.val.length = shards.val := bases.property
    refine Ends.step (mid := fun _ => True) ?_ fun _ _ => Ends.ret trivial
    unfold ordered_starts.closure.Insts.CoreOpsFunctionFnMutTupleOrderedFragPairU32U32.call_mut
    refine (read_slice (by omega)).step fun word word_ => ?_
    simp only [result_owned,lift,bind_ok]
    refine (read_array (by omega)).step fun base base_ => ?_
    have fits := room k f off word base at_ off_ (by rw [← record]; exact at_slice word word_) (by rw [← shard]; exact at_array base base_)
    have low : (word &&& ~~~2147483648#u32).val = word.val % 2^31 := by
      have : (~~~2147483648#u32 : Std.U32).val = 2^31 - 1 := by decide +kernel
      rw [UScalar.val_and,this,Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨z,run,wraps,_⟩ := Straight.plus32 (word &&& ~~~2147483648#u32) base (by rw [low]; scalar_tac)
    simp only [run,wraps,bind_ok]
    exact Ends.ret trivial

/-- The three comparisons can advance no further than the third start inspected. -/
private theorem first_candidate_returns {table : FragStarts} (ready : Prepared table.radix) (off : Std.U64) :
    Returns (FragStarts.first_candidate table off) := by
  refine Returns.of (p := fun _ => True) ?_
  unfold FragStarts.first_candidate
  have shifted : Returns (off >>> bald_merge_radix.FRAG_BUCKET_SHIFT) := by rw [shift_]; exact ⟨_,Straight.shrBy off 6#u32 (by decide)⟩
  simp only [lift,bind_ok]
  try refine Ends.step (m := (_ >>> _ : Result _)) (mid := fun _ => True) ⟨_,shifted.choose_spec,trivial⟩ fun _ _ => ?_
  refine (start_returns ready _).step fun first _ => ?_
  cases first with
  | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact ⟨_,rfl,trivial⟩
  | some first =>
  simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  case isFalse => simp only [core.option.FromResidual.from_residual,bind_ok]; exact ⟨_,rfl,trivial⟩
  simp only [core.option.Try.branch,bind_ok,lift]
  generalize same : table.starts.drop first = rest
  split
  · exact Ends.ret trivial
  rename_i long
  have room : 4 < rest.val.length := by scalar_tac
  have space : first.val + 4 ≤ Std.Usize.max := by
    rw [← same] at room
    simp [Slice.drop] at room
    have := table.starts.property
    omega
  let bit (f : FragStart) := core.convert.num.FromUsizeBool.from (core.convert.num.FromU64U32.from f.in_off ≤ off)
  have small (f : FragStart) : (bit f).val ≤ 1 := by
    unfold bit
    cases decide (core.convert.num.FromU64U32.from f.in_off ≤ off) <;> decide
  refine (read_slice (by scalar_tac)).step fun a _ => ?_
  refine (read_slice (by scalar_tac)).step fun b _ => ?_
  obtain ⟨ab,add,wrap,sum⟩ := Straight.plusSize (bit a) (bit b) (by have := small a; have := small b; omega)
  simp only [bit] at add wrap
  simp only [add,wrap,bind_ok]
  refine (read_slice (by scalar_tac)).step fun c _ => ?_
  have := small a
  have := small b
  have := small c
  obtain ⟨skip,add',wrap',sum'⟩ := Straight.plusSize ab (bit c) (by omega)
  obtain ⟨_,last,last',_⟩ := Straight.plusSize first skip (by omega)
  simp only [bit] at add' wrap'
  simp only [add',wrap',last,last',bind_ok]
  exact Ends.ret trivial

/-- A lookup returns, for any offset. What it answers is in `map_offset_sound`. -/
theorem map_offset_ends {table : FragStarts} {st : List FragStage} {put : Put} (ready : Prepared table.radix)
    (rows : StartRows table.starts.val st put) (off : Std.U64) :
    Ends (FragStarts.map_offset table off) fun r => ∀ dest, r = some dest → Lands st put off.val dest.val := by
  refine Returns.ends ?_ (map_offset_sound rows off)
  refine Returns.of (p := fun _ => True) ?_
  unfold FragStarts.map_offset
  refine (first_candidate_returns ready off).step fun first _ => ?_
  cases first with
  | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact ⟨_,rfl,trivial⟩
  | some first =>
  simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases inside : first.val ≤ table.starts.length
  swap
  · have : ¬first ≤ table.starts.len := by scalar_tac
    simp only [inside,ite_false,bind_ok,core.option.FromResidual.from_residual]
    exact ⟨_,rfl,trivial⟩
  simp only [inside,ite_true,bind_ok]
  generalize table.starts.drop first = rest
  refine Returns.step ⟨_,rfl⟩ fun it began => ?_
  have began := start_slice rest it began
  by_cases some_ : (1#usize : Std.Usize).val ≤ rest.length
  swap
  · simp only [some_,ite_false,bind_ok,core.option.FromResidual.from_residual]
    exact ⟨_,rfl,trivial⟩
  simp only [some_,ite_true,bind_ok]
  subst began
  generalize rest.drop 1#usize = after
  refine Returns.step ⟨_,pair_starts rest after⟩ fun pair began' => ?_
  have began' := start_pair _ _ pair began'
  subst began'
  unfold FragStarts.map_offset_loop
  refine Ends.loops (fun z : core.iter.adapters.zip.Zip (core.slice.iter.Iter FragStart) (core.slice.iter.Iter FragStart) =>
    ∃ k, z = ⟨⟨rest,k⟩,⟨after,k⟩⟩) (fun z => rest.val.length - z.fst.i) ?_ ⟨0,rfl⟩
  rintro _ ⟨k,rfl⟩
  -- Past the last start, the lookup asks whether the offset is the end.
  have ending {z : core.iter.adapters.zip.Zip (core.slice.iter.Iter FragStart) (core.slice.iter.Iter FragStart)}
      (stop : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorSliceIter FragStart)
        (core.iter.traits.iterator.IteratorSliceIter FragStart) ⟨⟨rest,k⟩,⟨after,k⟩⟩ = ok (none,z)) :
      Ends (FragStarts.map_offset_loop.body off rest ⟨⟨rest,k⟩,⟨after,k⟩⟩) fun r => ∃ v, r = done v := by
    unfold FragStarts.map_offset_loop.body
    simp only [stop,bind_ok,uncurry,core.slice.Slice.last]
    cases rest.val.getLast? with
    | none => simp only [core.option.Option.filter,core.option.Option.map_none,bind_ok]; exact ⟨_,rfl,_,rfl⟩
    | some s =>
      simp only [core.option.Option.filter,FragStarts.map_offset.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1FragStartBool.call_once,lift,bind_ok]
      by_cases hit : core.convert.num.FromU64U32.from s.in_off = off
      · simp only [hit,decide_true,ite_true,core.option.Option.map_some,bind_ok,
          FragStarts.map_offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FragStartU64.call_once]
        exact Returns.step (Returns.of (p := fun _ => True) (Returns.step ⟨_,rfl⟩ fun _ _ => Ends.ret trivial)) fun _ _ => Ends.ret ⟨_,rfl⟩
      · simp only [hit,decide_false,Bool.false_eq_true,ite_false,core.option.Option.map_none,bind_ok]
        exact ⟨_,rfl,_,rfl⟩
  cases hs : rest.val[k]? with
  | none =>
    have over : rest.val.length ≤ k := by simpa using hs
    obtain ⟨_,run,_,rfl⟩ := ending (pair_end rest after k over)
    exact ⟨_,run,trivial⟩
  | some s =>
    cases hn : after.val[k]? with
    | none =>
      have over : after.val.length ≤ k := by simpa using hn
      obtain ⟨_,run,_,rfl⟩ := ending (z := ⟨⟨rest,k+1⟩,⟨after,k⟩⟩) (by
        unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
        simp only [element_at rest k hs,element_end after k over,bind_ok,uncurry])
      exact ⟨_,run,trivial⟩
    | some next =>
      have lt := (List.getElem?_eq_some_iff.mp hs).1
      unfold FragStarts.map_offset_loop.body
      simp only [pair_at rest after k hs hn,bind_ok,uncurry,lift]
      split
      · have less := U64.checked_sub_bv_spec off (core.convert.num.FromU64U32.from s.in_off)
        generalize U64.checked_sub off (core.convert.num.FromU64U32.from s.in_off) = moved at less ⊢
        rename_i past
        cases moved with
        | none => simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]; refine ⟨_,rfl,?_⟩; trivial
        | some v =>
          obtain ⟨le,val,_⟩ := less
          have past : off.val < next.in_off.val := by simpa [UScalar.lt_equiv] using past
          have out : (core.convert.num.FromU64U32.from s.out_off).val = s.out_off.val := by simp
          obtain ⟨w,run,wraps,sum⟩ := Straight.plus64 (core.convert.num.FromU64U32.from s.out_off) v (by rw [out]; scalar_tac)
          simp only [core.option.Try.branch,run,wraps,bind_ok]
          refine ⟨_,rfl,?_⟩; trivial
      · exact Ends.ret ⟨⟨k+1,rfl⟩,by dsimp only; omega⟩

#print axioms map_offset_ends
#print axioms ordered_starts_ends

#print axioms build_ends
#print axioms walk_ends
#print axioms expand_ends
end bald_layout_bin_merge_dedup
