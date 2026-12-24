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
def Window (inst : Runs (Slice FragScan)) (base room : Nat → Nat) : Prop := ∀ (t : Slice FragScan) (s at_ : Std.Usize) (r : FragScan),
  Gives (inst.put t s at_ r) fun t' => at_.val < room s.val ∧ base s.val + at_.val < t.val.length ∧
    t'.val = t.val.set (base s.val + at_.val) r

/-- The runs of a part have room for its fragments. -/
def Roomy (inst : Runs (Slice FragScan)) (base room : Nat → Nat) : Prop := ∀ (t : Slice FragScan) (s at_ : Std.Usize) (r : FragScan),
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

theorem fill_loop_sound {shards : Std.Usize} {inst : Runs (Slice FragScan)} {base room : Nat → Nat} (window : Window inst base room)
    (apart : ∀ s t, s < t → base s + room s ≤ base t) (v : Slice FragStage) (order : Slice Std.U16) (frags : Slice FragScan)
    (first : Std.U32) (some_ : 0 < shards.val) (most : shards.val ≤ 32) (total : first.val + startOf v.val v.val.length < 2^32)
    (len1 : order.val.length = v.val.length) (roomy : Roomy inst base room)
    (counts_ : ∀ s, before (shardOf shards.val) v.val s v.val.length ≤ room s)
    (inside : ∀ s, 0 < room s → base s + room s ≤ frags.val.length) :
    Ends (fill_loop inst ⟨order,0⟩ (fun im => im) frags (Array.repeat shards 0#usize) (alloc.vec.Vec.new LongFrag) first ⟨v,0⟩) fun r =>
      Dealt (shardOf shards.val) v.val base room first.val v.val.length frags.val r.1.val ∧
      r.2.1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val v.val.length).map (fun p => (first.val + p.1,p.2)) ∧
      r.2.2.slice.val.length = v.val.length ∧
      ∀ (j : Nat) (f : FragStage), v.val[j]? = some f → ∃ e : Std.U16, r.2.2.slice.val[j]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f := by
  unfold fill_loop
  refine Ends.loops (fun x : core.slice.iter.IterMut Std.U16 × Back × Slice FragScan × Array Std.Usize shards × alloc.vec.Vec LongFrag ×
      Std.U32 × core.slice.iter.Iter FragStage => ∃ k, k ≤ v.val.length ∧ x.1.slice.val.length = v.val.length ∧ x.1.i = k ∧
        x.2.2.2.2.2.2 = ⟨v,k⟩ ∧ Waiting v.val (shardOf shards.val) k x.2.1 ∧
        Dealt (shardOf shards.val) v.val base room first.val k frags.val x.2.2.1.val ∧
        (∀ s : Nat, s < shards.val → ∃ c, x.2.2.2.1.val[s]? = some c ∧ c.val = before (shardOf shards.val) v.val s k) ∧
        x.2.2.2.2.1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val k).map (fun p => (first.val + p.1,p.2)) ∧
        x.2.2.2.2.2.1.val = first.val + startOf v.val k) (fun x => v.val.length - x.1.i) ?_
    ⟨0,Nat.zero_le _,len1,rfl,rfl,fun im len => ⟨len,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,
      ⟨rfl,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,fun s lt => ⟨0#usize,by simp [Array.repeat,lt],rfl⟩,rfl,rfl⟩
  rintro ⟨iter,back,now,filled,long,in_off,staged⟩ ⟨k,within,len,pos,stands,waits,dealt,counts,long_,offset⟩
  dsimp only at len pos stands waits dealt counts long_ offset
  subst stands
  dsimp only [uncurry]
  unfold fill_loop.body
  refine (element_mut_returns _).step fun x next => ?_
  obtain ⟨y,run,same,nothing,cases_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec iter)
  rw [next] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨o,iter1,next_back⟩ := x
  dsimp only at same nothing cases_
  cases o with
  | none =>
    have over : v.val.length ≤ k := by rw [← len,← pos]; exact cases_.1
    obtain rfl := le_antisymm within over
    dsimp only
    refine Ends.ret ?_
    dsimp only
    rw [nothing]
    obtain ⟨len_,done_,_⟩ := waits iter1 (by rw [same]; exact len)
    exact ⟨dealt,long_,len_,fun j f at_ => done_ j f (List.getElem?_eq_some_iff.mp at_).1 at_⟩
  | some old =>
    obtain ⟨lt,_,fwd,write⟩ := cases_
    have lt : k < v.val.length := by rw [← len,← pos]; exact lt
    refine (element_returns _).step fun x stage => ?_
    obtain ⟨keep,stop,go⟩ := next_element x stage
    obtain ⟨o1,staged1⟩ := x
    cases o1 with
    | none =>
      have := (stop rfl).1
      dsimp only at this
      omega
    | some fs =>
      obtain ⟨at_,fwd'⟩ := go fs rfl
      dsimp only at at_ fwd' keep ⊢
      refine (shard_returns shards fs.h some_).step fun sh shard => (entry_returns sh fs.len).step fun entry entered => ?_
      have shard := shard_value shards fs some_ sh shard
      have low := shard_small shards.val fs some_
      have entered := entry_value sh fs.len (by omega) entry entered
      obtain ⟨c,hc,vc⟩ := counts _ low
      have wide : filled.val.length = shards.val := filled.property
      refine (read_array (by omega)).step fun i idx => (new_returns fs.h fs.h2 in_off fs.len).step fun fs1 made => ?_
      have idx := at_array i idx
      rw [shard,hc] at idx
      cases idx
      have mine : c.val < room (shardOf shards.val fs) := by
        have := before_lt' (g := shardOf shards.val) at_
        have := counts_ (shardOf shards.val fs)
        omega
      have fits_ := inside (shardOf shards.val fs) (by omega)
      refine (roomy now sh _ fs1 (by rw [shard]; exact mine) (by rw [shard,dealt.size]; omega)).step fun now1 put => ?_
      obtain ⟨fits,room_,put⟩ := window _ _ _ _ now1 put
      rw [shard] at fits room_ put
      have where_ : base (shardOf shards.val fs) + c.val = slot (shardOf shards.val) v.val base k fs := by rw [vc]; rfl
      have few := before_le (shardOf shards.val) v.val (shardOf shards.val fs) k
      have := v.property
      obtain ⟨z,run,wraps,sum⟩ := Straight.plusSize c 1#usize (by rw [vc]; have : (1#usize : Std.Usize).val = 1 := rfl; omega)
      simp only [run,wraps,lift,bind_ok]
      refine (write_array (by omega)).step fun filled1 set_ => ?_
      obtain ⟨room',seta⟩ := set_array filled1 set_
      simp only [order_long,bind_ok]
      have some_long : long.val.length ≤ k := by
        have := congrArg List.length long_
        rw [List.length_map,List.length_map] at this
        rw [this]
        exact longs_few v.val k
      refine Returns.step (by
        split
        · obtain ⟨l,run⟩ := push_returns (v := long) (x := ⟨in_off,fs.len⟩) (by omega)
          exact ⟨(l,fun i4 im => next_back im (some i4)),by simp [run]⟩
        · exact ⟨_,rfl⟩) fun pair pushed => ?_
      obtain ⟨long1,back1⟩ := pair
      have both : back1 = (fun i5 im => next_back im (some i5)) ∧
          long1.val.map (fun l => (l.in_off.val,l.len.val)) = (longs v.val (k+1)).map (fun p => (first.val + p.1,p.2)) := by
        rw [longs_step at_]
        have edge : (fs.len ≥ core.convert.num.FromU32U16.from 2047#u16) ↔ 2047 ≤ fs.len.val := by
          rw [ge_iff_le,UScalar.le_equiv]
          rfl
        by_cases big : 2047 ≤ fs.len.val
        · rw [ite_eq_left (edge.mpr big)] at pushed
          obtain ⟨long2,push,pushed⟩ := bound pushed
          simp only [ok.injEq,Prod.mk.injEq] at pushed
          obtain ⟨rfl,rfl⟩ := pushed
          refine ⟨rfl,?_⟩
          rw [PartialLoop.pushed long2 push,List.map_append,long_,ite_eq_left big]
          simp [offset]
        · rw [ite_eq_right (fun h => big (edge.mp h))] at pushed
          simp only [ok.injEq,Prod.mk.injEq] at pushed
          obtain ⟨rfl,rfl⟩ := pushed
          exact ⟨rfl,by rw [long_,ite_eq_right big,List.append_nil]⟩
      obtain ⟨rfl,long_1⟩ := both
      have upto := start_mono v.val (Nat.succ_le_of_lt lt)
      rw [start_step at_] at upto
      obtain ⟨t,run2,wraps2,sum2⟩ := Straight.plus32 in_off fs.len (by rw [offset]; scalar_tac)
      simp only [run2,wraps2,bind_ok]
      refine Ends.ret ⟨⟨k+1,lt,by dsimp only; rw [same]; exact len,by dsimp only; omega,?_,?_,?_,?_,long_1,
        by dsimp only; rw [sum2,offset,start_step at_,Nat.add_assoc]⟩,by dsimp only; omega⟩
      · dsimp only
        cases staged1
        simp_all
      · intro im im_
        dsimp only
        rw [write]
        obtain ⟨len_,done_,rest_⟩ := waits { im with slice := im.slice.setAtNat iter.i entry } (by simpa [Slice.setAtNat] using im_)
        refine ⟨len_,fun j f less at' => ?_,fun j more => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · exact done_ j f less at'
          · rw [at_] at at'
            cases at'
            refine ⟨entry,?_,by rw [entered,shard]⟩
            rw [rest_ _ (le_refl _)]
            simp [Slice.setAtNat,pos,im_,lt]
        · rw [rest_ j (by omega)]
          have : iter.i ≠ j := by omega
          simp [Slice.setAtNat,List.getElem?_set,this]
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

theorem part_filled {shards : Std.Usize} {inst : Runs (Slice FragScan)} {base room : Nat → Nat} (window : Window inst base room)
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
  simp only [lift,bind_ok,core.slice.Slice.iter_mut]
  refine Ends.step (mid := fun a => a = ⟨alloc.vec.Vec.deref part.fragments,0⟩) ⟨_,rfl,rfl⟩ fun staged first => ?_
  subst first
  dsimp only [uncurry]
  have deref : (alloc.vec.Vec.deref part.fragments).val = part.fragments.val := by simp [alloc.vec.Vec.deref]
  have done_ := fill_loop_sound window apart (alloc.vec.Vec.deref part.fragments) order frags (UScalar.cast .U32 part.range.start) some_ most
    (by rw [deref,cast]; exact total) (by rw [deref]; exact len1) roomy (by rw [deref]; exact counts_) inside
  rw [deref,cast] at done_
  exact Ends.step done_ fun r good => Ends.ret good

#print axioms part_filled
end bald_layout_bin_merge_dedup
