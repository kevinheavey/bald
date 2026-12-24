import MergeShelf
import MergeProbe

/-! One shard's part of the grouped route returns. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- A table that can take another entry, and has at most n. -/
structure Ready (t : Table) (n : Nat) : Prop where
  sound : Tidy t.slots t.occupied.val t.used.val
  least : 4 ≤ t.slots.val.length
  few : t.used.val < t.slots.val.length
  room : 2 * t.slots.val.length < Std.Usize.max
  used : t.used.val ≤ n

theorem Ready.more {t : Table} {n m : Nat} (h : Ready t n) (le : n ≤ m) : Ready t m := ⟨h.sound,h.least,h.few,h.room,h.used.trans le⟩

theorem get_or_insert_ready (check : Bool) {t : Table} {n : Nat} (h : Ready t n) (hash hash2 : Std.U64) (fragment : Slice Std.U8) (align top : Std.U64)
    (limit : 6 * n + 8 < Std.Usize.max) (pow : ∃ k, align.val = 2^k) (fits : Fits top align fragment.val.length) :
    Ends (Table.get_or_insert check t (hash,hash2) fragment align top) fun r => Ready r.2.1 (n + 1) :=
  (get_or_insert_ends check t hash hash2 fragment align top h.sound h.least h.few h.room (by have := h.used; omega) pow fits).imp
    fun r ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,by have := h.used; omega⟩

theorem from_returns {data : Slice Std.U8} {a : Std.U32} (le : a.val ≤ data.val.length) :
    Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data { start := UScalar.cast .Usize a }) fun s =>
      s.val = data.val.drop a.val := by
  unfold Ends
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  split
  · exact ⟨_,rfl,by simp [small_size]⟩
  · rename_i no
    exact absurd (by simpa [small_size,UScalar.le_equiv] using le) no

theorem to_returns {s : Slice Std.U8} {l : Std.U32} (le : l.val ≤ s.val.length) :
    Ends (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := UScalar.cast .Usize l }) fun f =>
      f.val.length = l.val := by
  unfold Ends
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · exact ⟨_,rfl,by simp [small_size]; omega⟩
  · rename_i no
    exact absurd (by simpa [small_size,UScalar.le_equiv] using le) no

theorem slice_mut_returns {T : Type} {v : Slice T} {i : Std.Usize} (lt : i.val < v.val.length) : Returns (Slice.index_mut_usize v i) := by
  obtain ⟨x,run⟩ := read_slice lt
  unfold Returns Slice.index_mut_usize
  rw [run]
  exact ⟨(x,v.set i),by simp⟩

/-- A sink that always returns, such as `WriteSink` for fragments inside their section. -/
def Quiet {S : Type} (sinks : bald_layout_bin_merge_grouped.Sink S) : Prop :=
  (∀ s i n, Returns (sinks.section s i n)) ∧ ∀ s n a l o, Returns (sinks.push s n a l o)

/-- What the scan and the numbering of the fragments guarantee about a record. -/
structure InBounds (inputs : Inputs) (starts : List Std.Usize) (names : Nat) (r : Rec) : Prop where
  bytes : ∃ data, inputs.data.val[r.input.val]? = some data ∧ r.in_off.val + r.len.val ≤ data.val.length
  some_ : 0 < r.len.val
  known : r.input.val < 2^32 - 1
  place : ∃ n al, At inputs r n al ∧ n < names ∧ ∃ k, al = 2^k
  slot : ∃ s, starts[r.input.val]? = some s ∧ s.val + r.fragment.val ≤ Std.Usize.max

theorem place_record_ends {S : Type} (sinks : bald_layout_bin_merge_grouped.Sink S) (quiet : Quiet sinks) (r : Rec) (inputs : Inputs) (n : Std.Usize)
    (align : Std.U64) {t : Table} {used : Nat} (ready : Ready t used) (top : Std.U64) (sink : S) (pow : ∃ k, align.val = 2^k)
    (limit : 6 * used + 8 < Std.Usize.max) (room_ : top.val + (r.len.val + align.val) < 2^63)
    (bytes : ∃ data, inputs.data.val[r.input.val]? = some data ∧ r.in_off.val + r.len.val ≤ data.val.length) :
    Ends (place_record sinks r inputs n align t top sink) fun x => Ready x.2.1 (used + 1) := by
  obtain ⟨data,hd,inside⟩ := bytes
  unfold place_record
  simp only [lift,bind_ok]
  refine (read_slice (by rw [small_size]; exact (List.getElem?_eq_some_iff.mp hd).1)).step fun d here => ?_
  have here := at_slice d here
  rw [small_size,hd] at here
  cases here
  refine Ends.step (from_returns (by omega)) fun s bytes_ => ?_
  refine Ends.step (to_returns (by rw [bytes_,List.length_drop]; omega)) fun frag length => ?_
  refine Ends.step (mid := fun x : Table × Std.U64 × Std.U64 × Bool => Ready x.1 (used + 1)) ?_ fun x ready1 => ?_
  · split
    · rename_i eq
      refine Ends.step (get_or_insert_ready false ready r.h r.h2 frag 1#u64 top limit ⟨0,rfl⟩ ?_) fun p ready1 => Ends.ret ready1
      rw [← eq]; unfold Fits; omega
    · refine Ends.step (get_or_insert_ready true ready r.h r.h2 frag align top limit pow ?_) fun p ready1 => Ends.ret ready1
      unfold Fits; omega
  obtain ⟨t1,top1,out,owned⟩ := x
  refine Ends.step (mid := fun _ => True) ?_ fun s _ => Ends.ret ready1
  split
  · obtain ⟨x,run⟩ := quiet.2 sink n r.in_off r.len (UScalar.cast .U32 out)
    exact ⟨x,run,trivial⟩
  · exact Ends.ret trivial

theorem place_run_ends {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (quiet : Quiet sinks) (run : Slice Rec)
    (sh : Std.Usize) (starts : Slice Std.Usize) (inputs : Inputs) (frags : R) (writes : ∀ slot row, Returns (rows.put frags slot row))
    (used B later : Nat) (bounded : B < 2^63) (limit : 6 * (used + run.val.length) + 8 < Std.Usize.max) (long : run.val.length + 8 ≤ Std.Usize.max)
    (tables : Slice Table) (sizes aligns : Slice Std.U64) (good : ∀ r ∈ run.val, InBounds inputs starts.val tables.val.length r)
    (current : Current) (sink : S) (same : sizes.val.length = tables.val.length) (same' : aligns.val.length = tables.val.length)
    (ready : ∀ t ∈ tables.val, Ready t used) (spent : ∀ sz ∈ sizes.val, sz.val + ((run.val.map (cost inputs)).sum + later) ≤ B)
    (known : current.input.val = 2^32 - 1 ∨ ((∃ x, inputs.name.val[current.input.val]? = some x ∧ x.val = current.name.val) ∧
      inputs.align.val[current.input.val]? = some current.align)) :
    Ends (place_run rows sinks run sh starts inputs tables sizes aligns current frags sink) fun x =>
      x.2.1.val.length = tables.val.length ∧ x.2.2.1.val.length = tables.val.length ∧ x.2.2.2.1.val.length = tables.val.length ∧
      (∀ t ∈ x.2.1.val, Ready t (used + run.val.length)) ∧ (∀ sz ∈ x.2.2.1.val, sz.val + later ≤ B) ∧
      (x.1.input.val = 2^32 - 1 ∨ ((∃ y, inputs.name.val[x.1.input.val]? = some y ∧ y.val = x.1.name.val) ∧
        inputs.align.val[x.1.input.val]? = some x.1.align)) := by
  unfold place_run
  refine Ends.step (mid := fun a => a = ⟨run,0⟩) ⟨_,rfl,rfl⟩ fun a eq => ?_
  subst eq
  obtain ⟨it,start,place,number⟩ := start_number run
  simp only [start,bind_ok]
  unfold place_run_loop
  refine Ends.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Rec) × Slice Table × Slice Std.U64 × Slice Std.U64 × Current × S =>
    ∃ k, x.1.iter = ⟨run,k⟩ ∧ x.1.count.val = k ∧ k ≤ run.val.length ∧ x.2.1.val.length = tables.val.length ∧ x.2.2.1.val.length = tables.val.length ∧
      x.2.2.2.1.val.length = tables.val.length ∧ (∀ t ∈ x.2.1.val, Ready t (used + k)) ∧
      (∀ sz ∈ x.2.2.1.val, sz.val + (((run.val.drop k).map (cost inputs)).sum + later) ≤ B) ∧
      (x.2.2.2.2.1.input.val = 2^32 - 1 ∨ ((∃ y, inputs.name.val[x.2.2.2.2.1.input.val]? = some y ∧ y.val = x.2.2.2.2.1.name.val) ∧
        inputs.align.val[x.2.2.2.2.1.input.val]? = some x.2.2.2.2.1.align))) (fun x => run.val.length - x.1.iter.i) ?_
    ⟨0,place,number,Nat.zero_le _,rfl,same,same',ready,by simpa using spent,known⟩
  rintro ⟨it,tables1,sizes1,aligns1,current,sink⟩ ⟨k,place,number,within,l1,l2,l3,ready,spent,known⟩
  dsimp only at place number l1 l2 l3 ready spent known
  dsimp only [uncurry]
  unfold place_run_loop.body
  refine (byte_returns (by omega)).step fun x next => ?_
  obtain ⟨stop,go⟩ := (next_byte place number).gives' x next
  obtain ⟨o,it1⟩ := x
  cases o with
  | none =>
    obtain rfl := le_antisymm within (stop rfl)
    refine Ends.ret ?_
    exact ⟨l1,l2,l3,ready,by simpa using spent,known⟩
  | some p =>
    obtain ⟨index,r⟩ := p
    obtain ⟨index_,here,place1,number1⟩ := go _ rfl
    dsimp only at index_ here place1 number1 ⊢
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp here
    have fine := good r (List.mem_of_getElem? here)
    obtain ⟨n,al,⟨⟨nm,hn,vn⟩,aw,ha,va⟩,small,pow⟩ := fine.place
    obtain ⟨first,hs,fits⟩ := fine.slot
    have price : cost inputs r = r.len.val + aw.val := by unfold cost; rw [ha]; rfl
    obtain ⟨j,j1,j2,_⟩ := Straight.plusSize index 8#usize (by have : (8#usize : Std.Usize).val = 8 := rfl; omega)
    first
      | refine Ends.step (m := (_ + _ : Result _)) (mid := fun _ => True) ⟨j,j1,trivial⟩ fun _ _ => ?_
        simp only [lift,bind_ok]
      | simp only [lift,bind_ok]
    refine Ends.step (mid := fun _ => True) ?_ fun o1 _ => ?_
    · unfold core.slice.Slice.get
      exact ⟨_,rfl,trivial⟩
    refine Ends.step (mid := fun it => it = it1) ?_ fun it eq => ?_
    · cases o1 with
      | none => exact Ends.ret rfl
      | some n => exact ⟨it1,by simp [prefetch_record],rfl⟩
    subst eq
    refine Ends.step (mid := fun x : Slice Std.U64 × Std.U32 × Std.Usize × Std.U64 × S => x.1.val.length = tables.val.length ∧ x.2.1 = r.input ∧
      x.2.2.1.val = n ∧ x.2.2.2.1 = aw) ?_ fun x ⟨l3,e1,e2,e3⟩ => ?_
    · split
      · have inside : r.input.val < inputs.name.val.length := (List.getElem?_eq_some_iff.mp hn).1
        refine (read_slice (by rw [small_size]; exact inside)).step fun i3 one => ?_
        have one := at_slice i3 one
        rw [small_size,hn] at one; cases one
        refine (read_slice (by rw [small_size]; exact (List.getElem?_eq_some_iff.mp ha).1)).step fun a1 two => ?_
        have two := at_slice a1 two
        rw [small_size,ha] at two; cases two
        have room_ : (UScalar.cast .Usize nm).val < aligns1.val.length := by rw [small_size,vn,l3]; exact small
        refine (read_slice room_).step fun i5 _ => (write_slice room_).step fun s3 four => ?_
        obtain ⟨_,four⟩ := set_slice s3 four
        refine (quiet.1 sink r.input (UScalar.cast .Usize nm)).step fun sk _ => Ends.ret ?_
        exact ⟨by rw [four,List.length_set]; exact l3,rfl,by rw [small_size,vn],rfl⟩
      · rename_i eq'
        have eq' : r.input = current.input := (UScalar.eq_equiv _ _).mpr (by simpa using eq')
        refine Ends.ret ?_
        have := fine.known
        rcases known with no | ⟨⟨x,hx,vx⟩,hal⟩
        · rw [← eq'] at no; omega
        rw [← eq',hn] at hx; cases hx
        rw [← eq',ha] at hal
        exact ⟨l3,eq'.symm,by rw [← vx,vn],by simpa using hal.symm⟩
    obtain ⟨aligns2,input1,name1,align1,sink1⟩ := x
    dsimp only at l3 e1 e2 e3 ⊢
    subst e1 e3
    refine (slice_mut_returns (by rw [e2,l1]; exact small)).step fun x cell => ?_
    refine (slice_mut_returns (by rw [e2,l2]; exact small)).step fun y cell' => ?_
    obtain ⟨t,back⟩ := x
    obtain ⟨top,back'⟩ := y
    obtain ⟨ht,backs⟩ := slice_mut _ cell
    obtain ⟨hs',backs'⟩ := slice_mut _ cell'
    dsimp only at ht backs hs' backs' ⊢
    have paid := spent top (List.mem_of_getElem? hs')
    rw [List.drop_eq_getElem_cons lt,eq,List.map_cons,List.sum_cons,price] at paid
    have placed_ := place_record_ends sinks quiet r inputs name1 align1 (ready t (List.mem_of_getElem? ht)) top sink1 (by rw [va]; exact pow) (by omega) (by omega) fine.bytes
    refine Ends.step (mid := fun x => Ready x.2.1 (used + k + 1) ∧ x.2.2.1.val ≤ top.val + (r.len.val + align1.val)) ?_ fun x ⟨ready1,less⟩ => ?_
    · exact (placed_.gives (place_record_sound sinks r inputs name1 align1 t top sink1 (by rw [va]; exact pow) fine.some_ (by omega))).imp
        fun x ⟨a,b⟩ => ⟨a,b.2.1⟩
    obtain ⟨⟨out,owned⟩,t1,top1,sink2⟩ := x
    dsimp only at ready1 less ⊢
    refine (read_slice (by rw [small_size]; exact (List.getElem?_eq_some_iff.mp hs).1)).step fun s0 begins => ?_
    have begins := at_slice s0 begins
    rw [small_size,hs] at begins
    cases begins
    obtain ⟨slot_,s1,s2,_⟩ := Straight.plusSize first (UScalar.cast .Usize r.fragment) (by rw [small_size]; exact fits)
    simp only [s1,s2,lift,bind_ok]
    refine (writes _ _).step fun _ _ => Ends.ret ?_
    refine ⟨⟨k+1,place1,number1,lt,by dsimp only; rw [backs,List.length_set]; exact l1,by dsimp only; rw [backs',List.length_set]; exact l2,l3,
      fun q mq => ?_,fun q mq => ?_,.inr ⟨⟨nm,hn,by rw [vn,e2]⟩,ha⟩⟩,by dsimp only; rw [place1,place]; dsimp only; omega⟩
    · dsimp only at mq
      rw [backs] at mq
      rcases List.mem_or_eq_of_mem_set mq with old | rfl
      · exact (ready q old).more (by omega)
      · exact ready1.more (by omega)
    · dsimp only at mq
      rw [backs'] at mq
      rcases List.mem_or_eq_of_mem_set mq with old | rfl
      · have := spent q old
        rw [List.drop_eq_getElem_cons lt,List.map_cons,List.sum_cons] at this
        omega
      · omega

/-- One shard's part of a batch returns, and leaves its tables ready for the next one. `used` counts the records placed before it. -/
theorem place_groups_ends {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (quiet : Quiet sinks) (groups : Slice Group)
    (records : List (List Rec)) (sorted : List.Forall₂ Sorted records groups.val) (sh : Std.Usize) (small_ : sh.val < 32) (starts : Slice Std.Usize)
    (inputs : Inputs) (frags : R) (writes : ∀ slot row, Returns (rows.put frags slot row)) (tables : Slice Table) (sizes aligns : Slice Std.U64) (sink : S)
    (good : ∀ r ∈ records.flatten, InBounds inputs starts.val tables.val.length r) (same : sizes.val.length = tables.val.length)
    (same' : aligns.val.length = tables.val.length) (used B : Nat) (bounded : B < 2^63) (ready : ∀ t ∈ tables.val, Ready t used)
    (runs : List (Slice Rec)) (parts : List.Forall₂ (fun g run => Group.shard g sh = ok run) groups.val runs)
    (limit : 6 * (used + (runs.flatMap (·.val)).length) + 16 < Std.Usize.max)
    (spent : ∀ sz ∈ sizes.val, sz.val + ((runs.flatMap (·.val)).map (cost inputs)).sum ≤ B) :
    Ends (place_groups rows sinks groups sh starts inputs tables sizes aligns frags sink) fun x =>
      x.1.val.length = tables.val.length ∧ x.2.1.val.length = tables.val.length ∧ x.2.2.1.val.length = tables.val.length ∧
      (∀ t ∈ x.1.val, Ready t (used + (runs.flatMap (·.val)).length)) ∧ ∀ sz ∈ x.2.1.val, sz.val ≤ B := by
  have lens := parts.length_eq
  unfold place_groups
  refine Ends.step (mid := fun it => it = ⟨groups,0⟩) ⟨_,rfl,rfl⟩ fun it eq => ?_
  subst eq
  unfold place_groups_loop
  refine Ends.loops (fun x : core.slice.iter.Iter Group × Slice Table × Slice Std.U64 × Slice Std.U64 × S × Current => ∃ k, x.1 = ⟨groups,k⟩ ∧
    k ≤ groups.val.length ∧ x.2.1.val.length = tables.val.length ∧ x.2.2.1.val.length = tables.val.length ∧ x.2.2.2.1.val.length = tables.val.length ∧
      (∀ t ∈ x.2.1.val, Ready t (used + ((runs.take k).flatMap (·.val)).length)) ∧
      (∀ sz ∈ x.2.2.1.val, sz.val + (((runs.drop k).flatMap (·.val)).map (cost inputs)).sum ≤ B) ∧
      (x.2.2.2.2.2.input.val = 2^32 - 1 ∨ ((∃ y, inputs.name.val[x.2.2.2.2.2.input.val]? = some y ∧ y.val = x.2.2.2.2.2.name.val) ∧
        inputs.align.val[x.2.2.2.2.2.input.val]? = some x.2.2.2.2.2.align))) (fun x => groups.val.length - x.1.i) ?_
    ⟨0,rfl,Nat.zero_le _,rfl,same,same',by simpa using ready,by simpa using spent,.inl rfl⟩
  rintro ⟨it,tables1,sizes1,aligns1,sink,current⟩ ⟨k,rfl,within,l1,l2,l3,ready,spent,known⟩
  dsimp only at l1 l2 l3 ready spent known
  dsimp only [uncurry]
  unfold place_groups_loop.body
  refine (element_returns _).step fun x next => ?_
  obtain ⟨keep,stop,go⟩ := next_element x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    rw [List.take_of_length_le (by omega)] at ready
    exact Ends.ret ⟨l1,l2,l3,ready,fun sz m => (Nat.le_add_right _ _).trans (spent sz m)⟩
  | some g =>
    obtain ⟨at_,fwd⟩ := go g rfl
    dsimp only at at_ fwd keep ⊢
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨run,mine,cut⟩ : ∃ run, runs[k]? = some run ∧ Group.shard g sh = ok run := by
      have := (List.forall₂_iff_get.mp parts).2 k lt (by omega)
      simp only [List.get_eq_getElem,eq] at this
      exact ⟨_,List.getElem?_eq_getElem (by omega),this⟩
    obtain ⟨rs,hrs,whole_⟩ : ∃ rs, records[k]? = some rs ∧ Sorted rs g := by
      have := (List.forall₂_iff_get.mp sorted).2 k (by rw [sorted.length_eq]; exact lt) lt
      simp only [List.get_eq_getElem,eq] at this
      exact ⟨_,List.getElem?_eq_getElem (by rw [sorted.length_eq]; exact lt),this⟩
    have members := (shard_run whole_ sh small_).gives' run cut
    obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp mine
    have here : (runs.drop k).flatMap (·.val) = run.val ++ (runs.drop (k+1)).flatMap (·.val) := by
      rw [List.drop_eq_getElem_cons l,e]; rfl
    have past : (runs.take (k+1)).flatMap (·.val) = (runs.take k).flatMap (·.val) ++ run.val := by
      rw [List.take_add_one,mine]; simp
    have few : ((runs.take k).flatMap (·.val)).length + run.val.length ≤ (runs.flatMap (·.val)).length := by
      rw [← List.length_append,← past]
      conv => rhs; rw [← List.take_append_drop (k+1) runs]
      rw [List.flatMap_append,List.length_append]
      exact Nat.le_add_right _ _
    refine Ends.step (mid := fun r => run = r) ⟨run,cut,rfl⟩ fun r eq => ?_
    subst eq
    refine Ends.step (place_run_ends rows sinks quiet run sh starts inputs frags writes (used + ((runs.take k).flatMap (·.val)).length) _
      (((runs.drop (k+1)).flatMap (·.val)).map (cost inputs)).sum bounded (by omega) (by omega) tables1 sizes1 aligns1
      (fun r mr => by rw [l1]; exact good r (List.mem_flatten.mpr ⟨rs,List.mem_of_getElem? hrs,((members r).mp mr).1⟩)) current sink (by omega) (by omega) ready
      (fun sz m => by have := spent sz m; rw [here,List.map_append,List.sum_append] at this; exact this) known) fun x ⟨m1,m2,m3,m4,m5,m6⟩ => ?_
    obtain ⟨current1,tables2,sizes2,aligns2,sink1⟩ := x
    refine Ends.ret ⟨⟨k+1,by cases rest; simp_all,lt,m1.trans l1,m2.trans l1,m3.trans l1,?_,m5,m6⟩,by dsimp only; omega⟩
    dsimp only
    rw [past,List.length_append,← Nat.add_assoc]
    exact m4

#print axioms place_groups_ends
#print axioms place_record_ends
#print axioms place_run_ends
end bald_layout_bin_merge_dedup
