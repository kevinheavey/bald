import MergeJoin
import MergeEnds

/-! One worker sorts its part of a section into runs of every shard. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_parts
variable {σ : Type} [Foreign σ]

/-- A part has `room s` records of shard s, which start at `base s`. -/
def Window (inst : bald_layout_bin_merge_parts.Runs (Slice FragScan)) (base room : Nat → Nat) : Prop := ∀ (t : Slice FragScan) (s at_ : Std.Usize) (r : FragScan),
  Gives (inst.put t s at_ r) fun t' => at_.val < room s.val ∧ base s.val + at_.val < t.val.length ∧
    t'.val = t.val.set (base s.val + at_.val) r

/-- The runs of a part have room for its fragments. -/
def Roomy (inst : bald_layout_bin_merge_parts.Runs (Slice FragScan)) (base room : Nat → Nat) : Prop := ∀ (t : Slice FragScan) (s at_ : Std.Usize) (r : FragScan),
  at_.val < room s.val → base s.val + at_.val < t.val.length → Returns (inst.put t s at_ r)

/-- Where fragment k of a part goes. -/
def slot (g : FragStage → Nat) (st : List FragStage) (base : Nat → Nat) (k : Nat) (f : FragStage) : Nat := base (g f) + before g st (g f) k

/-- The records of the first k fragments are in place, and no others changed. -/
structure Dealt (g : FragStage → Nat) (st : List FragStage) (base room : Nat → Nat) (first k : Nat) (old now : List FragScan) : Prop where
  size : now.length = old.length
  record : ∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → before g st (g f) j < room (g f) ∧ ∃ (r : FragScan) (start : Std.U32),
    now[slot g st base j f]? = some r ∧ FragScan.new f.h f.h2 start f.len = ok r ∧ start.val = first + startOf st j
  rest : ∀ i, (∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → slot g st base j f ≠ i) → now[i]? = old[i]?

theorem slot_apart {g : FragStage → Nat} {st : List FragStage} {base room : Nat → Nat} (apart : ∀ s t, s < t → base s + room s ≤ base t)
    {j k : Nat} {e f : FragStage} (lt : j < k) (ae : st[j]? = some e) (af : st[k]? = some f) (inj : before g st (g e) j < room (g e))
    (ink : before g st (g f) k < room (g f)) : slot g st base j e ≠ slot g st base k f := by
  unfold slot
  rcases Nat.lt_trichotomy (g e) (g f) with less | eq | less
  · have := apart _ _ less
    omega
  · have := before_mono g st (g f) (Nat.succ_le_of_lt lt)
    rw [before_step ae] at this
    simp [eq] at this
    rw [eq]
    omega
  · have := apart _ _ less
    omega

theorem fill_loop_sound {shards : Std.Usize} {inst : bald_layout_bin_merge_parts.Runs (Slice FragScan)} {base room : Nat → Nat} (window : Window inst base room)
    (apart : ∀ s t, s < t → base s + room s ≤ base t) (v : Slice FragStage) (order : Slice Std.U16) (frags : Slice FragScan)
    (first : Std.U32) (some_ : 0 < shards.val) (most : shards.val ≤ 32) (total : first.val + startOf v.val v.val.length < 2^32)
    (len1 : order.val.length = v.val.length) (roomy : Roomy inst base room)
    (counts_ : ∀ s, before (shardOf shards.val) v.val s v.val.length ≤ room s)
    (inside : ∀ s, 0 < room s → base s + room s ≤ frags.val.length) :
    Ends (fill_loop inst ⟨0#usize,Slice.len order⟩ frags order (Array.repeat shards 0#usize) (alloc.vec.Vec.new LongFrag) first v) fun r =>
      Dealt (shardOf shards.val) v.val base room first.val v.val.length frags.val r.2.1.val ∧
      r.1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val v.val.length).map (fun p => (first.val + p.1,p.2)) ∧
      r.2.2.val.length = v.val.length ∧
      ∀ (j : Nat) (f : FragStage), v.val[j]? = some f → ∃ e : Std.U16, r.2.2.val[j]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f := by
  unfold fill_loop
  have whole : (Slice.len order).val = v.val.length := by simpa using len1
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Slice FragScan × Slice Std.U16 × Array Std.Usize shards × alloc.vec.Vec LongFrag ×
      Std.U32 => ∃ k, k ≤ v.val.length ∧ x.1.start.val = k ∧ x.1.end.val = v.val.length ∧ x.2.2.1.val.length = v.val.length ∧
        (∀ (j : Nat) (f : FragStage), j < k → v.val[j]? = some f → ∃ e : Std.U16, x.2.2.1.val[j]? = some e ∧
          e.val = min f.len.val 2047 * 32 + shardOf shards.val f) ∧
        Dealt (shardOf shards.val) v.val base room first.val k frags.val x.2.1.val ∧
        (∀ s : Nat, s < shards.val → ∃ c, x.2.2.2.1.val[s]? = some c ∧ c.val = before (shardOf shards.val) v.val s k) ∧
        x.2.2.2.2.1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val k).map (fun p => (first.val + p.1,p.2)) ∧
        x.2.2.2.2.2.val = first.val + startOf v.val k) (fun x => v.val.length - x.1.start.val) ?_
    ⟨0,Nat.zero_le _,rfl,whole,len1,fun j f lt => absurd lt (Nat.not_lt_zero _),
      ⟨rfl,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,fun s lt => ⟨0#usize,by simp [Array.repeat,lt],rfl⟩,rfl,rfl⟩
  rintro ⟨iter,now,entries,filled,long,in_off⟩ ⟨k,within,pos,stop,len,done_,dealt,counts,long_,offset⟩
  dsimp only at pos stop len done_ dealt counts long_ offset
  dsimp only [uncurry]
  unfold fill_loop.body
  refine (range_returns _).step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,iter1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    have over := over rfl
    obtain rfl : k = v.val.length := by omega
    exact Ends.ret ⟨dealt,long_,len,fun j f at_ => done_ j f (List.getElem?_eq_some_iff.mp at_).1 at_⟩
  | some index =>
    obtain ⟨rfl,lt,fwd,same⟩ := go _ rfl
    have lt : k < v.val.length := by omega
    · refine (read_slice (by omega)).step fun fs here => ?_
      have at_ := at_slice fs here
      rw [pos] at at_
      refine (shard_returns shards fs.h some_).step fun sh shard => (entry_returns sh fs.len).step fun entry entered => ?_
      have shard := shard_value shards fs some_ sh shard
      have low := shard_small shards.val fs some_
      refine (write_slice (by omega)).step fun entries1 wrote => ?_
      have wrote := (set_slice entries1 wrote).2
      rw [pos] at wrote
      have entered := entry_value sh fs.len (by omega) entry entered
      obtain ⟨c,hc,vc⟩ := counts _ low
      have wide : filled.val.length = shards.val := filled.property
      refine (read_array (by omega)).step fun i idx => ?_
      have idx := at_array i idx
      rw [shard,hc] at idx
      cases idx
      have few := before_le (shardOf shards.val) v.val (shardOf shards.val fs) k
      have := v.property
      obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize c 1#usize (by rw [vc]; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
      simp only [run,wraps,lift,bind_ok]
      refine (write_array (by omega)).step fun filled1 set_ => ?_
      obtain ⟨room',seta⟩ := set_array filled1 set_
      refine (new_returns fs.h fs.h2 in_off fs.len).step fun fs1 made => ?_
      have mine : c.val < room (shardOf shards.val fs) := by
        have := before_lt' (g := shardOf shards.val) at_
        have := counts_ (shardOf shards.val fs)
        omega
      have fits_ := inside (shardOf shards.val fs) (by omega)
      refine (roomy now sh _ fs1 (by rw [shard]; exact mine) (by rw [shard,dealt.size]; omega)).step fun now1 put => ?_
      obtain ⟨fits,room_,put⟩ := window _ _ _ _ now1 put
      rw [shard] at fits room_ put
      have where_ : base (shardOf shards.val fs) + c.val = slot (shardOf shards.val) v.val base k fs := by rw [vc]; rfl
      simp only [order_long,bind_ok]
      have some_long : long.val.length ≤ k := by
        have := congrArg List.length long_
        rw [List.length_map,List.length_map] at this
        rw [this]
        exact longs_few v.val k
      refine Returns.step (by
        split
        · exact push_returns (by omega)
        · exact ⟨_,rfl⟩) fun long1 pushed => ?_
      have long_1 : long1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val (k+1)).map (fun p => (first.val + p.1,p.2)) := by
        rw [longs_step at_]
        have edge : (fs.len ≥ core.convert.num.FromU32U16.from 2047#u16) ↔ 2047 ≤ fs.len.val := by
          rw [ge_iff_le,UScalar.le_equiv]
          rfl
        by_cases big : 2047 ≤ fs.len.val
        · rw [ite_eq_left (edge.mpr big)] at pushed
          rw [PartialLoop.pushed long1 pushed,List.map_append,long_,ite_eq_left big]
          simp [offset]
        · rw [ite_eq_right (fun h => big (edge.mp h))] at pushed
          have : long = long1 := by simpa using pushed
          rw [← this,long_,ite_eq_right big,List.append_nil]
      have upto := start_mono v.val (Nat.succ_le_of_lt lt)
      rw [start_step at_] at upto
      obtain ⟨t,run2,wraps2,sum2⟩ := Straight.plus32 in_off fs.len (by rw [offset]; scalar_tac)
      simp only [run2,wraps2,bind_ok]
      refine Ends.ret ⟨⟨k+1,lt,by dsimp only; omega,by dsimp only; rw [same]; exact stop,by dsimp only; rw [wrote,List.length_set]; exact len,?_,?_,?_,long_1,
        by dsimp only; rw [sum2,offset,start_step at_,Nat.add_assoc]⟩,by dsimp only; omega⟩
      · intro j f less at'
        dsimp only
        rw [wrote,List.getElem?_set]
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
        · rw [ite_eq_right (by omega)]
          exact done_ j f less at'
        · rw [at_] at at'
          cases at'
          exact ⟨entry,by rw [ite_eq_left rfl,ite_eq_left (by omega)],by rw [entered,shard]⟩
      · dsimp only
        refine ⟨by rw [put,List.length_set]; exact dealt.size,fun j f less at' => ?_,fun p free => ?_⟩
        · rw [put,List.getElem?_set,where_]
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · obtain ⟨inside,rest_⟩ := dealt.record j f less at'
            rw [ite_eq_right (Ne.symm (slot_apart apart less at' at_ inside (by rw [← vc]; exact fits)))]
            exact ⟨inside,rest_⟩
          · rw [at_] at at'
            cases at'
            rw [ite_eq_left rfl,ite_eq_left (by rw [← where_]; exact room_)]
            exact ⟨by rw [← vc]; exact fits,fs1,in_off,rfl,made,offset⟩
        · rw [put,List.getElem?_set,where_,ite_eq_right (free k fs (Nat.lt_succ_self _) at_)]
          exact dealt.rest p fun j f less at' => free j f (by omega) at'
      · intro s small
        dsimp only
        obtain ⟨y,ny,vy⟩ := counts s small
        rw [seta,shard,List.getElem?_set]
        by_cases eq : shardOf shards.val fs = s
        · subst eq
          rw [hc] at ny
          cases ny
          refine ⟨z,by rw [ite_eq_left rfl,ite_eq_left (by rw [shard] at room'; exact room')],?_⟩
          rw [before_step at_,sum,vy]
          simp
        · exact ⟨y,by simp [eq,ny],by rw [before_step at_,vy]; simp [eq]⟩

/-- A slice up to the length is the whole vector. -/
theorem all_index {T : Type} (v : alloc.vec.Vec T) (n : Std.Usize) (all : n.val = v.val.length) :
    Ends (alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) v { «end» := n }) fun s => s = alloc.vec.Vec.deref v := by
  unfold Ends
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · refine ⟨_,rfl,Slice.ext _ _ ?_⟩
    simp [alloc.vec.Vec.deref,all]
    exact List.take_length
  · rename_i no
    have same : v.slice.val.length = v.val.length := rfl
    exact absurd (show n.val ≤ v.slice.val.length by omega) (by simpa [Slice.length] using no)

theorem part_filled {shards : Std.Usize} {inst : bald_layout_bin_merge_parts.Runs (Slice FragScan)} {base room : Nat → Nat} (window : Window inst base room)
    (apart : ∀ s t, s < t → base s + room s ≤ base t) (part : Part shards) (order : Slice Std.U16) (frags : Slice FragScan)
    (some_ : 0 < shards.val) (most : shards.val ≤ 32)
    (total : part.range.start.val + startOf part.fragments.val part.fragments.val.length < 2^32)
    (len1 : order.val.length = part.fragments.val.length) (roomy : Roomy inst base room)
    (counts_ : ∀ s, before (shardOf shards.val) part.fragments.val s part.fragments.val.length ≤ room s)
    (inside : ∀ s, 0 < room s → base s + room s ≤ frags.val.length) :
    Ends (fill inst part frags order) fun r =>
      Dealt (shardOf shards.val) part.fragments.val base room part.range.start.val part.fragments.val.length frags.val r.2.1.val ∧
      r.1.val.map (fun l => (l.in_off.val,l.len.val)) =
        (longs part.fragments.val part.fragments.val.length).map (fun p => (part.range.start.val + p.1,p.2)) ∧
      r.2.2.val.length = part.fragments.val.length ∧
      ∀ (j : Nat) (f : FragStage), part.fragments.val[j]? = some f → ∃ e : Std.U16, r.2.2.val[j]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f := by
  unfold fill
  have cast : (UScalar.cast .U32 part.range.start).val = part.range.start.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) total)
  simp only [lift,bind_ok]
  refine Ends.step (mid := fun v => v = alloc.vec.Vec.deref part.fragments) (all_index part.fragments (Slice.len order) (by simp [len1])) fun v all => ?_
  subst all
  have deref : (alloc.vec.Vec.deref part.fragments).val = part.fragments.val := by simp [alloc.vec.Vec.deref]
  have done_ := fill_loop_sound window apart (alloc.vec.Vec.deref part.fragments) order frags (UScalar.cast .U32 part.range.start) some_ most
    (by rw [deref,cast]; exact total) (by rw [deref]; exact len1) roomy (by rw [deref]; exact counts_) inside
  rw [deref,cast] at done_
  exact done_

#print axioms part_filled
end bald_layout_bin_merge_dedup
