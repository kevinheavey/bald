import MergeBatches
import MergeShelfSizes

/-! All batches of the grouped route, and `dedup_in_batches` itself. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_merge_types bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

/-- The sections that a link merges, with what Bald knows of each: its name, its alignment and its bytes, which the scan cuts into `scans i`.
Scanned with up to 2^27 bytes of others, a section may not have more than 2^32 - 2^27. -/
structure Merging (files : Slice (bald_input_types.ObjectFile (σ := σ))) (ids : Slice bald_input_types.InputSectionId) (inputs : Inputs)
    (scans : Nat → List FragStage) (size : Nat → Nat) : Prop where
  known : ∀ i, i < ids.val.length → ∃ id data strings unit, ids.val[i]? = some id ∧ inputs.data.val[i]? = some data ∧ Mergeable files id data strings unit ∧
    data.val.length = size i ∧ Cut data.val strings unit.val true (scans i) data.val.length
  headers : ∀ (i : Nat) s, ids.val[i]? = some s → ∃ z, section_size files s = ok z ∧ z.val < 2^32
  names : inputs.name.val.length = ids.val.length
  aligns : inputs.align.val.length = ids.val.length
  datas : inputs.data.val.length = ids.val.length
  short : ids.val.length < 2^32 - 1
  even : ∀ al ∈ inputs.align.val, ∃ k, al.val = 2^k
  small : ∀ i, i < ids.val.length → size i + 2^27 ≤ 2^32

/-- Section `i` is in one of the batches, and its table has the rows that the shards of the batch wrote for it. -/
def HasRows (inputs : Inputs) (scans : Nat → List FragStage) (batches : List Batch) (tables : List (Slice MergeFrag)) (i : Nat) : Prop :=
  ∃ b ∈ batches, ∃ (j : Nat) (c : Std.U32) (t : Slice MergeFrag) (s : Std.Usize), b.counts[j]? = some c ∧ b.scans j = scans i ∧
    b.inputs.name.val[j]? = inputs.name.val[i]? ∧ b.inputs.align.val[j]? = inputs.align.val[i]? ∧ tables[i]? = some t ∧ t.val.length = c.val ∧
    b.starts[j]? = some s ∧ ∀ (k : Nat) (row : MergeFrag), t.val[k]? = some row → b.final[s.val + k]? = some row

/-- What the shards have after the first `upto` sections. -/
structure Shelved (inputs : Inputs) (scans : Nat → List FragStage) (batches : List Batch) (tables : List (Slice MergeFrag)) (shards : List Shard) (upto top names : Nat) : Prop where
  many : tables.length = upto
  count : shards.length = 32
  each : ∀ (sh : Nat) (shard : Shard), shards[sh]? = some shard → (∃ kept, Stocked batches sh kept shard.tables.val shard.out.sizes.val shard.out.aligns.val) ∧
    ∀ sz ∈ shard.out.sizes.val, sz.val ≤ top
  covers : ∀ i, i < upto → HasRows inputs scans batches tables i
  /-- All shards together have room for each byte and one gap for each fragment. -/
  budget : ∃ budget : Nat → Nat, ((List.range 32).map budget).sum ≤ top ∧ ∀ (sh : Nat) (shard : Shard), shards[sh]? = some shard → ∀ sz ∈ shard.out.sizes.val, sz.val ≤ budget sh
  steady : ∀ shard ∈ shards, Steady names inputs.align.val shard.out.sizes.val shard.out.aligns.val

theorem slice_part {T : Type} {v : Slice T} {a b : Std.Usize} :
    Gives (core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) v { start := a, «end» := b }) fun s =>
      a.val ≤ b.val ∧ b.val ≤ v.val.length ∧ s.val = (v.val.drop a.val).take (b.val - a.val) := by
  intro s ran
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i h
    have := result_same ran
    rw [← this]
    refine ⟨h.1,h.2,?_⟩
    simp [List.slice,List.drop_take]
  · simp at ran

theorem part_at {T : Type} {l : List T} {a n i : Nat} (lt : i < n) : ((l.drop a).take n)[i]? = l[a + i]? := by
  rw [List.getElem?_take_of_lt lt,List.getElem?_drop]

/-- The next batch. -/
theorem Shelved.next {files : Slice (bald_input_types.ObjectFile (σ := σ))} {ids : Slice bald_input_types.InputSectionId} {inputs local_ : Inputs}
    {scans : Nat → List FragStage} {size : Nat → Nat} (m : Merging files ids inputs scans size) {most : Nat} (limit : ∀ al ∈ inputs.align.val, al.val ≤ most)
    (all : Bounded (bytesFrom size 0 ids.val.length) (bytesFrom size 0 ids.val.length) most)
    {start stop : Nat} (lt : start ≤ stop) (within : stop ≤ ids.val.length)
    (names : local_.name.val = (inputs.name.val.drop start).take (stop - start)) (aligns : local_.align.val = (inputs.align.val.drop start).take (stop - start))
    (room : bytesFrom size start (stop - start) < 2^32)
    {batches : List Batch} {tables : alloc.vec.Vec (Slice MergeFrag)} {shards : Slice Shard} {count_ : Nat}
    (old : Shelved inputs scans batches tables.val shards.val start (bytesFrom size 0 start * (1 + most)) count_)
    {grouped : Grouped} {lists : List (List (List Rec))} (grouping : Grouping (fun i => scans (start + i)) 0 (stop - start) lists grouped.groups.val)
    (sums : SumsOf (grouped.groups.val.flatMap (·.counts.val)) grouped.frag_start.val)
    (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) :
    Gives (place_all par storage shards grouped local_ tables) fun r => ∃ b, Shelved inputs scans (b :: batches) r.1.val r.2.1.val stop (bytesFrom size 0 stop * (1 + most)) count_ := by
  have top : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  have short := m.short
  have counted := grouping.counted
  have cut (j : Nat) (lt : j < stop - start) : startOf (scans (start + j)) (scans (start + j)).length = size (start + j) ∧ (scans (start + j)).length ≤ size (start + j) ∧
      size (start + j) < 2^32 ∧ ∀ (k : Nat) (f : FragStage), (scans (start + j))[k]? = some f → 0 < f.len.val := by
    obtain ⟨_,data,_,_,_,_,_,c,cut⟩ := m.known (start + j) (by omega)
    have := m.small (start + j) (by omega)
    exact ⟨by rw [cut.total,c],by rw [← c]; exact cut.few,by omega,fun k f at_ => (cut.pieces k f at_).1.some_⟩
  have flat : (lists.map List.flatten).flatten = lists.flatten.flatten := by simp [List.flatten_flatten]
  have listed : Listed (fun i => scans (start + i)) 0 lists.flatten := grouping.listed
  have origin {r : Rec} (mr : r ∈ (lists.map List.flatten).flatten) : ∃ j k f, j < stop - start ∧ (scans (start + j))[k]? = some f ∧ RecordOf j (scans (start + j)) k f r := by
    rw [flat] at mr
    obtain ⟨j,k,f,lt,at_,rec_⟩ := listed.origin mr
    rw [grouping.many] at lt
    simp only [Nat.zero_add] at at_ rec_
    exact ⟨j,k,f,lt,at_,rec_⟩
  have recorded : Recorded (lists.map List.flatten) (grouped.groups.val.flatMap (·.counts.val)) (fun i => scans (start + i)) := by
    refine ⟨fun i c at_ => ?_⟩
    have size_ := grouping.counts i c at_
    simp only [Nat.zero_add] at size_
    refine ⟨size_,fun k f here => ?_⟩
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [counted] at lt
    obtain ⟨l,hl⟩ : ∃ l, lists.flatten[i]? = some l := ⟨_,List.getElem?_eq_getElem (by rw [grouping.many]; exact lt)⟩
    obtain ⟨r,hr,input_,number,staged,begins⟩ := (listed i l hl).2 k f (by simpa using here)
    simp only [Nat.zero_add] at input_ begins
    refine ⟨r,by rw [flat]; exact List.mem_flatten.mpr ⟨l,List.mem_of_getElem? hl,List.mem_of_getElem? hr⟩,input_,number,staged,?_⟩
    rw [begins]
    obtain ⟨whole,_,small,_⟩ := cut i lt
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (start_mono _ (Nat.le_of_lt (List.getElem?_eq_some_iff.mp here).1)) (by omega))
  have few : ((grouped.groups.val.flatMap (·.counts.val)).map (·.val)).sum < 2^32 := by
    have := counts_within (fun i => size (start + i)) (grouped.groups.val.flatMap (·.counts.val)) 0 fun i c at_ => by
      rw [grouping.counts i c at_]
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [counted] at lt
      simpa using (cut i lt).2.1
    rw [counted] at this
    have eq : bytesFrom (fun i => size (start + i)) 0 (stop - start) = bytesFrom size start (stop - start) := by simp [bytesFrom]
    omega
  have limit' : ∀ al ∈ local_.align.val, al.val ≤ most := fun al ma => limit al (by rw [aligns] at ma; exact List.mem_of_mem_drop (List.mem_of_mem_take ma))
  have good : ∀ r ∈ (lists.map List.flatten).flatten, Placeable local_ grouped.frag_start.val r := by
    intro r mr
    obtain ⟨j,k,f,lt,at_,input_,number,staged,_⟩ := origin mr
    have pos := (cut j lt).2.2.2 k f at_
    obtain ⟨nm,hn⟩ : ∃ x, inputs.name.val[start + j]? = some x := ⟨_,List.getElem?_eq_getElem (by rw [m.names]; omega)⟩
    obtain ⟨al,ha⟩ : ∃ x, inputs.align.val[start + j]? = some x := ⟨_,List.getElem?_eq_getElem (by rw [m.aligns]; omega)⟩
    refine ⟨by omega,by rw [← staged] at pos; exact pos,⟨nm.val,al.val,⟨⟨nm,?_,rfl⟩,al,?_,rfl⟩,m.even al (List.mem_of_getElem? ha)⟩,fun s hs => ?_⟩
    · rw [input_,names,part_at lt]; exact hn
    · rw [input_,aligns,part_at lt]; exact ha
    · rw [input_] at hs
      obtain ⟨c,hc⟩ : ∃ c, (grouped.groups.val.flatMap (·.counts.val))[j]? = some c := ⟨_,List.getElem?_eq_getElem (by rw [counted]; exact lt)⟩
      have big := grouping.counts j c hc
      simp only [Nat.zero_add] at big
      have k_ := (List.getElem?_eq_some_iff.mp at_).1
      have next : (((grouped.groups.val.flatMap (·.counts.val)).take (j+1)).map (·.val)).sum ≤ ((grouped.groups.val.flatMap (·.counts.val)).map (·.val)).sum :=
        ((List.take_sublist _ _).map fun c : Std.U32 => c.val).sum_le_sum fun _ _ => Nat.zero_le _
      rw [List.take_add_one,hc,List.map_append,List.sum_append,← sums.2 j s hs] at next
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at next
      omega
  have costs : ((lists.map List.flatten).flatten.map (cost local_)).sum ≤ bytesFrom size start (stop - start) * (1 + most) := by
    have := Listed.costs (size := fun i => size (start + i)) local_ limit' listed fun j lt => by
      rw [grouping.many] at lt
      simpa using ⟨(cut j lt).1,(cut j lt).2.1⟩
    rw [flat]
    rw [grouping.many] at this
    have eq : bytesFrom (fun i => size (start + i)) 0 (stop - start) = bytesFrom size start (stop - start) := by simp [bytesFrom]
    rwa [eq] at this
  have total := bytes_add size 0 start (stop - start)
  rw [Nat.zero_add,show start + (stop - start) = stop by omega] at total
  have bounded : bytesFrom size 0 stop * (1 + most) < 2^63 := by
    have le : bytesFrom size 0 stop ≤ bytesFrom size 0 ids.val.length := bytes_within size (Nat.le_refl _) (by omega)
    have := Nat.mul_le_mul_right (1 + most) le
    have a := all.gaps
    have b := all.bytes
    rw [Nat.mul_add (bytesFrom size 0 ids.val.length),Nat.mul_one] at this
    omega
  intro r ran
  obtain ⟨final,new,many,each,all_,count,tables_⟩ := place_all_sound par storage shards grouped local_ tables _ sums (by
    rw [counted,old.many]; omega) r ran
  rw [counted] at count
  let b : Batch := ⟨local_,grouped.frag_start.val,final,lists.map List.flatten,grouped.groups.val.flatMap (·.counts.val),fun i => scans (start + i),recorded⟩
  -- What one shard does with its own records.
  have one (sh : Nat) (after : Shard) (at_ : r.2.1.val[sh]? = some after) : ∃ (small_ : sh < 32) (sh' : Std.Usize) (shard : Shard), sh'.val = sh ∧ shards.val[sh]? = some shard ∧
      Shard.place shard sh' grouped local_ (writerOf final) = ok after := by
    have small_ : sh < 32 := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [many,old.count] at this
      exact this
    let sh' : Std.Usize := UScalar.ofNatCore (ty := .Usize) sh (Nat.lt_of_lt_of_le small_ (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]))
    have val : sh'.val = sh := rfl
    obtain ⟨shard,hs⟩ : ∃ s, shards.val[sh]? = some s := ⟨_,List.getElem?_eq_getElem (by rw [old.count]; exact small_)⟩
    obtain ⟨after',ha,placed_⟩ := each sh' shard hs
    rw [val,at_] at ha
    cases ha
    exact ⟨small_,sh',shard,val,hs,placed_⟩
  have own (sh : Nat) : ((shardRecs sh (lists.map List.flatten).flatten).map (cost local_)).sum ≤ ((lists.map List.flatten).flatten.map (cost local_)).sum :=
    ((List.filter_sublist).map (cost local_)).sum_le_sum fun _ _ => Nat.zero_le _
  have placed_ (B : Nat) (bounded : B < 2^63) (sh : Nat) (after : Shard) (at_ : r.2.1.val[sh]? = some after)
      (fits : ∀ shard, shards.val[sh]? = some shard → ∀ sz ∈ shard.out.sizes.val, sz.val + ((shardRecs sh (lists.map List.flatten).flatten).map (cost local_)).sum ≤ B) :
      (∃ kept, Stocked (b :: batches) sh kept after.tables.val after.out.sizes.val after.out.aligns.val) ∧ ∀ sz ∈ after.out.sizes.val, sz.val ≤ B := by
    obtain ⟨small_,sh',shard,rfl,hs,placed_⟩ := one sh after at_
    obtain ⟨⟨kept,stocked⟩,_⟩ := old.each sh'.val shard hs
    obtain ⟨⟨current,shelf⟩,grown,risen⟩ := place_sound shard sh' small_ grouped local_ final _ grouping.sorted good kept stocked.held _ bounded (fits shard hs) after placed_
    refine ⟨stocked.next b shelf grown risen,fun sz ms => ?_⟩
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp ms
    simpa using shelf.spent n sz hn
  refine ⟨b,⟨by rw [all_,List.length_append,old.many,count]; omega,many.trans old.count,fun sh after at_ => ?_,fun i lt_ => ?_,?_,fun after ma => ?_⟩⟩
  · refine placed_ _ bounded sh after at_ fun shard hs sz ms => ?_
    have := (old.each sh shard hs).2 sz ms
    have := own sh
    rw [total,Nat.add_mul]
    omega
  · by_cases before_ : i < start
    · obtain ⟨b',mb,j,c,t,s,hc,x1,x2,x3,ht,rest⟩ := old.covers i before_
      exact ⟨b',List.mem_cons_of_mem _ mb,j,c,t,s,hc,x1,x2,x3,by rw [all_,List.getElem?_append_left (by rw [old.many]; exact before_)]; exact ht,rest⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt before_)
      have lt : j < stop - start := by omega
      obtain ⟨c,hc⟩ : ∃ c, (grouped.groups.val.flatMap (·.counts.val))[j]? = some c := ⟨_,List.getElem?_eq_getElem (by rw [counted]; exact lt)⟩
      obtain ⟨t,ht⟩ : ∃ t, new[j]? = some t := ⟨_,List.getElem?_eq_getElem (by rw [count]; exact lt)⟩
      have table := tables_ j t ht
      obtain ⟨s,e,hs,he,le,end_,eq⟩ := table
      obtain ⟨s',hs',rows⟩ := (tables_ j t ht).row
      rw [hs] at hs'
      cases hs'
      refine ⟨b,List.mem_cons_self ..,j,c,t,s,hc,rfl,by dsimp only [b]; rw [names,part_at lt],by dsimp only [b]; rw [aligns,part_at lt],?_,?_,hs,rows⟩
      · rw [all_,List.getElem?_append_right (by rw [old.many]; omega),old.many,Nat.add_sub_cancel_left]; exact ht
      · have a := sums.2 j s hs
        have b := sums.2 (j+1) e he
        rw [List.take_add_one,hc,List.map_append,List.sum_append,← a] at b
        simp only [Option.toList_some,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at b
        rw [eq,List.length_take,List.length_drop]
        omega
  · obtain ⟨budget,sum_,below⟩ := old.budget
    have shared := shards_cost (cost local_) (lists.map List.flatten).flatten 32
    have whole : ((List.range 32).map fun sh => budget sh + ((shardRecs sh (lists.map List.flatten).flatten).map (cost local_)).sum).sum ≤ bytesFrom size 0 stop * (1 + most) := by
      have add (g h : Nat → Nat) : ∀ l : List Nat, (l.map fun x => g x + h x).sum = (l.map g).sum + (l.map h).sum := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih => simp only [List.map_cons,List.sum_cons,ih]; omega
      rw [add,total,Nat.add_mul]
      omega
    refine ⟨_,whole,fun sh after at_ => ?_⟩
    obtain ⟨small_,_⟩ := one sh after at_
    have part := List.le_sum_of_mem (List.mem_map_of_mem (f := fun sh => budget sh + ((shardRecs sh (lists.map List.flatten).flatten).map (cost local_)).sum) (List.mem_range.mpr small_))
    refine (placed_ _ (by omega) sh after at_ fun shard hs sz ms => ?_).2
    have := below sh shard hs sz ms
    omega
  · obtain ⟨sh,at_⟩ := List.mem_iff_getElem?.mp ma
    obtain ⟨_,sh',shard,_,hs,ran⟩ := one sh after at_
    have before_ := old.steady shard (List.mem_of_getElem? hs)
    -- The alignments of the shard may come from earlier batches, too.
    have wide := place_steady shard sh' grouped local_ (writerOf final) (own := inputs.align.val) (fun a ma => by
      rw [aligns] at ma; exact List.mem_of_mem_drop (List.mem_of_mem_take ma)) before_ after ran
    exact wide

#print axioms Shelved.next
end bald_layout_bin_merge_dedup
