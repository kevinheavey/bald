import MergeEnds

/-! The counting sort of one section's fragments gives a good scan. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_scan
variable {σ : Type} [Foreign σ]

/-- How many of the first k fragments are in a shard below s. -/
def below (g : FragStage → Nat) (st : List FragStage) (k : Nat) : Nat → Nat
  | 0 => 0
  | s+1 => below g st k s + before g st s k

theorem below_step {g : FragStage → Nat} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) (s : Nat) :
    below g st (k+1) s = below g st k s + if g f < s then 1 else 0 := by
  induction s with
  | zero => simp [below]
  | succ s ih =>
    simp only [below,ih,before_step at_]
    split <;> split <;> split <;> omega

theorem below_all (g : FragStage → Nat) (st : List FragStage) (s k : Nat) (le : k ≤ st.length) : below g st k s ≤ k := by
  induction k with
  | zero =>
    induction s with
    | zero => exact le_refl _
    | succ s ih => simpa [below,before] using ih
  | succ k ih =>
    rw [below_step (List.getElem?_eq_getElem le) s]
    have := ih (by omega)
    split <;> omega

theorem below_mono (g : FragStage → Nat) (st : List FragStage) (k : Nat) {s t : Nat} (le : s ≤ t) : below g st k s ≤ below g st k t := by
  induction t with
  | zero => rw [Nat.le_zero.mp le]
  | succ t ih =>
    rcases Nat.le_succ_iff_eq_or_le.mp le with rfl | le
    · exact le_refl _
    · exact (ih le).trans (Nat.le_add_right _ _)

/-- Offsets that count the fragments below each shard cut the records into runs. -/
theorem runs_of_below {g : FragStage → Nat} {st : List FragStage} {shards : Nat} {off : List Std.U32} {size : Nat} (len : size = st.length)
    (sums : ∀ s : Nat, s ≤ shards → ∃ o, off[s]? = some o ∧ o.val = below g st st.length s) :
    ∀ s : Nat, s + 1 < shards + 1 → ∃ a b : Std.U32, off[s]? = some a ∧ off[s+1]? = some b ∧ b.val = a.val + before g st s st.length ∧ b.val ≤ size := by
  intro s lt
  obtain ⟨a,ha,va⟩ := sums s (by omega)
  obtain ⟨b,hb,vb⟩ := sums (s+1) (by omega)
  exact ⟨a,b,ha,hb,by rw [va,vb]; rfl,by rw [vb,len]; exact below_all _ _ _ _ (le_refl _)⟩

theorem longs_few (st : List FragStage) : ∀ k, (longs st k).length ≤ k
  | 0 => le_refl _
  | k+1 => by
    simp only [longs]
    have := longs_few st k
    rw [List.length_append]
    cases st[k]? with
    | none => simp only [List.length_nil]; omega
    | some f => dsimp only; split <;> simp only [List.length_cons,List.length_nil] <;> omega

/-- Where the record of fragment k goes. -/
def spot (g : FragStage → Nat) (st : List FragStage) (k : Nat) (f : FragStage) : Nat := below g st st.length (g f) + before g st (g f) k

theorem spot_end {g : FragStage → Nat} {st : List FragStage} {k : Nat} {f : FragStage} (at_ : st[k]? = some f) :
    spot g st k f < below g st st.length (g f + 1) := by
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have := before_mono g st (g f) (Nat.succ_le_of_lt lt)
  rw [before_step at_] at this
  simp only [spot,below]
  simp at this
  omega

/-- Two fragments never share a record. -/
theorem spot_apart {g : FragStage → Nat} {st : List FragStage} {j k : Nat} {e f : FragStage} (lt : j < k) (ae : st[j]? = some e)
    (af : st[k]? = some f) : spot g st j e ≠ spot g st k f := by
  have ends := spot_end (g := g) ae
  have ends' := spot_end (g := g) af
  rcases Nat.lt_trichotomy (g e) (g f) with less | eq | less
  · have between : below g st st.length (g e + 1) ≤ below g st st.length (g f) := below_mono g st st.length less
    have : below g st st.length (g f) ≤ spot g st k f := Nat.le_add_right _ _
    omega
  · have := before_mono g st (g f) (Nat.succ_le_of_lt lt)
    rw [before_step ae] at this
    simp only [spot,eq]
    simp [eq] at this
    omega
  · have between : below g st st.length (g f + 1) ≤ below g st st.length (g e) := below_mono g st st.length less
    have : below g st st.length (g e) ≤ spot g st j e := Nat.le_add_right _ _
    omega

theorem next_range {r : core.ops.range.Range Std.Usize} :
    Gives (core.iter.range.IteratorRange.next core.iter.range.StepUsize r) fun x =>
      (x.1 = none → r.end.val ≤ r.start.val) ∧ ∀ i, x.1 = some i → i = r.start ∧ r.start.val < r.end.val ∧
        x.2.start.val = r.start.val + 1 ∧ x.2.end = r.end := by
  intro x ran
  obtain ⟨y,run,rest⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_spec r)
  rw [show _ = ok x from ran] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨o,r'⟩ := x
  split at rest
  · rename_i lt
    obtain ⟨⟨rfl,two⟩,three⟩ := rest
    exact ⟨fun no => (by cases no),fun i eq => (by cases eq; exact ⟨rfl,lt,two,three⟩)⟩
  · obtain ⟨⟨rfl,_⟩,_⟩ := rest
    exact ⟨fun _ => (by omega),fun i eq => (by cases eq)⟩

/-- The first loop adds up the counts. -/
theorem offsets_sound {shards n : Std.Usize} (counts : Array Std.U32 shards) (g : FragStage → Nat) (st : List FragStage)
    (counted_ : ∀ s : Nat, s < shards.val → ∃ c, counts.val[s]? = some c ∧ c.val = before g st s st.length)
    (small : st.length < 2^32) (wide : n.val = shards.val + 1) :
    Ends (bucket_by_shard_loop0 ⟨0#usize,shards⟩ counts (Array.repeat n 0#u32)) fun off =>
      ∀ s : Nat, s ≤ shards.val → ∃ o, off.val[s]? = some o ∧ o.val = below g st st.length s := by
  unfold bucket_by_shard_loop0
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Array Std.U32 n => x.1.end = shards ∧ x.1.start.val ≤ shards.val ∧
    ∀ s : Nat, s ≤ x.1.start.val → ∃ o, x.2.val[s]? = some o ∧ o.val = below g st st.length s)
    (fun x => shards.val - x.1.start.val) ?_
    ⟨rfl,Nat.zero_le _,fun s le => ⟨0#u32,by
      have : s = 0 := Nat.le_zero.mp le
      subst this
      simp [Array.repeat,wide],by have : s = 0 := Nat.le_zero.mp le
                                  subst this
                                  rfl⟩⟩
  rintro ⟨iter,off⟩ ⟨ends,within,sums⟩
  dsimp only at ends within sums
  dsimp only [uncurry]
  unfold bucket_by_shard_loop0.body
  refine (range_returns iter).step fun x next => ?_
  obtain ⟨stop,go⟩ := next_range x next
  obtain ⟨o,iter1⟩ := x
  cases o with
  | none =>
    have : shards.val ≤ iter.start.val := by rw [← ends]; exact stop rfl
    refine Ends.ret ?_
    exact fun s le => sums s (by omega)
  | some sh =>
    obtain ⟨rfl,lt,fwd,ends'⟩ := go _ rfl
    dsimp only at fwd ends' ⊢
    rw [ends] at lt
    obtain ⟨o,ho,vo⟩ := sums _ (le_refl _)
    obtain ⟨c,hc,vc⟩ := counted_ _ lt
    refine (read_array (List.getElem?_eq_some_iff.mp ho).1).step fun i one => (read_array (List.getElem?_eq_some_iff.mp hc).1).step fun i1 two => ?_
    have one := at_array i one
    have two := at_array i1 two
    rw [ho] at one; cases one
    rw [hc] at two; cases two
    have most := below_all g st (iter.start.val+1) st.length (le_refl _)
    have added : below g st st.length (iter.start.val+1) = o.val + c.val := by rw [vo,vc]; rfl
    obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 o c (by scalar_tac)
    obtain ⟨z',run',wraps',sum'⟩ := Straight.plusSize iter.start 1#usize (by scalar_tac)
    simp only [run,wraps,run',wraps',lift,bind_ok]
    have sum_ : z'.val = iter.start.val + 1 := sum'
    have wide_ : off.val.length = n.val := off.property
    refine (write_array (by omega)).step fun a set_ => Ends.ret ?_
    obtain ⟨room,seta⟩ := set_array a set_
    refine ⟨⟨ends'.trans ends,by dsimp only; omega,fun s le => ?_⟩,by dsimp only; omega⟩
    dsimp only at le ⊢
    have sum' : z'.val = iter.start.val + 1 := sum'
    rw [seta,List.getElem?_set,sum']
    by_cases eq : iter.start.val + 1 = s
    · subst eq
      exact ⟨z,by simp; simp at room; omega,by rw [sum,added]⟩
    · rw [ite_eq_right eq]
      exact sums s (by omega)

theorem shard_value (shards : Std.Usize) (f : FragStage) (some_ : 0 < shards.val) :
    Gives (shard_of shards f.h) fun x => x.val = shardOf shards.val f := by
  unfold shard_of
  obtain ⟨m,run,wraps,less⟩ := Straight.minusSize shards 1#usize (by scalar_tac)
  have small32 : 0 ≤ (32#i32 : Std.I32).val ∧ (32#i32 : Std.I32).toNat < 64 := ⟨by decide,by decide⟩
  simp only [run,wraps,lift,bind_ok,Straight.shr f.h 32#i32 small32,Straight.shrU64 f.h 32#i32 small32]
  refine Gives.ret ?_
  have top : (⟨f.h.bv >>> (32#i32 : Std.I32).toNat⟩ : Std.U64).val = f.h.val / 2^32 := by
    show (f.h.bv >>> (32#i32 : Std.I32).toNat).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl
  have less : m.val = shards.val - 1 := less
  have : f.h.val < 2^64 := f.h.hBounds
  rw [UScalar.val_and,less,UScalar.cast_val_eq,top]
  unfold shardOf
  congr 1
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by omega : f.h.val / 2^32 < 2^32) (by
    have := (0#u32 : Std.U32).hBounds
    have : (4294967295#usize : Std.Usize).val = 4294967295 := by rfl
    have := (4294967295#usize : Std.Usize).hBounds
    omega))

theorem shard_small (shards : Nat) (f : FragStage) (some_ : 0 < shards) : shardOf shards f < shards :=
  Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- What the second loop has written after k fragments. -/
structure Filled {n : Std.Usize} (off : Array Std.U32 n) (st : List FragStage) (g : FragStage → Nat) (k : Nat)
    (frags : Slice FragScan) (long : List LongFrag) (cursor : Array Std.U32 n) (in_off : Std.U32) : Prop where
  size : frags.val.length = st.length
  record : ∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → ∃ (r : FragScan) (start : Std.U32),
    frags.val[spot g st j f]? = some r ∧ FragScan.new f.h f.h2 start f.len = ok r ∧ start.val = startOf st j
  long : long.map (fun l => (l.in_off.val,l.len.val)) = longs st k
  cursor : ∀ (s : Nat) (o : Std.U32), off.val[s]? = some o → ∃ x, cursor.val[s]? = some x ∧ x.val = o.val + before g st s k
  in_off : in_off.val = startOf st k

abbrev Back := core.slice.iter.IterMut Std.U16 → core.slice.iter.IterMut Std.U16

/-- The writes of the order entries that wait for the end of the loop. -/
def Waiting (st : List FragStage) (g : FragStage → Nat) (k : Nat) (back : Back) : Prop :=
  ∀ im, im.slice.val.length = st.length → (back im).slice.val.length = st.length ∧
    (∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → ∃ e : Std.U16, (back im).slice.val[j]? = some e ∧ e.val = min f.len.val 2047 * 32 + g f) ∧
    ∀ j, k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?

theorem fill_sound {n : Std.Usize} (shards : Std.Usize) (v : Slice FragStage) (order : Slice Std.U16) (frags : Slice FragScan)
    (off : Array Std.U32 n) (some_ : 0 < shards.val) (most : shards.val ≤ 32) (wide : n.val = shards.val + 1)
    (small : v.val.length < 2^32) (total : startOf v.val v.val.length < 2^32)
    (sums : ∀ s : Nat, s ≤ shards.val → ∃ o, off.val[s]? = some o ∧ o.val = below (shardOf shards.val) v.val v.val.length s)
    (len1 : order.val.length = v.val.length) (len2 : frags.val.length = v.val.length) :
    Ends (bucket_by_shard_loop1 shards ⟨order,0⟩ (fun im => im) frags (alloc.vec.Vec.new LongFrag) off 0#u32 ⟨v,0⟩) fun r =>
      (∃ cursor in_off, Filled off v.val (shardOf shards.val) v.val.length r.1 r.2.1.val cursor in_off) ∧
      r.2.2.slice.val.length = v.val.length ∧
      ∀ (j : Nat) (f : FragStage), v.val[j]? = some f → ∃ e : Std.U16, r.2.2.slice.val[j]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f := by
  unfold bucket_by_shard_loop1
  refine Ends.loops (fun x : core.slice.iter.IterMut Std.U16 × Back × Slice FragScan × alloc.vec.Vec LongFrag × Array Std.U32 n ×
      Std.U32 × core.slice.iter.Iter FragStage => ∃ k, k ≤ v.val.length ∧ x.1.slice.val.length = v.val.length ∧ x.1.i = k ∧
        x.2.2.2.2.2.2 = ⟨v,k⟩ ∧ Waiting v.val (shardOf shards.val) k x.2.1 ∧
        Filled off v.val (shardOf shards.val) k x.2.2.1 x.2.2.2.1.val x.2.2.2.2.1 x.2.2.2.2.2.1)
    (fun x => v.val.length - x.2.2.2.2.2.2.i) ?_
    ⟨0,Nat.zero_le _,len1,rfl,rfl,fun im len => ⟨len,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,
      ⟨len2,fun j f lt => absurd lt (Nat.not_lt_zero _),rfl,fun s o at_ => ⟨o,at_,rfl⟩,rfl⟩⟩
  rintro ⟨iter,back,now,long,cursor,in_off,staged⟩ ⟨k,within,len,pos,stands,waits,filled⟩
  dsimp only at len pos stands waits filled
  subst stands
  dsimp only [uncurry]
  unfold bucket_by_shard_loop1.body
  refine (element_mut_returns iter).step fun x next => ?_
  obtain ⟨y,run,same,nothing,cases_⟩ := Straight.result (core.slice.iter.IteratorIterMut.next.spec iter)
  rw [next] at run
  have : x = y := by simpa using run
  subst this
  obtain ⟨o,iter1,next_back⟩ := x
  dsimp only at same nothing cases_
  have ended (over : v.val.length ≤ k) : k = v.val.length := le_antisymm within over
  cases o with
  | none =>
    have over : v.val.length ≤ k := by rw [← len,← pos]; exact cases_.1
    obtain rfl := ended over
    dsimp only
    refine Ends.ret ?_
    dsimp only
    rw [nothing]
    obtain ⟨len_,done_,_⟩ := waits iter1 (by rw [same]; exact len)
    exact ⟨⟨_,_,filled⟩,len_,fun j f at_ => done_ j f (List.getElem?_eq_some_iff.mp at_).1 at_⟩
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
      refine (shard_returns shards fs.h some_).step fun sh shard => (entry_returns sh fs.len).step fun entry entered =>
        (new_returns fs.h fs.h2 in_off fs.len).step fun fs1 made => ?_
      have shard := shard_value shards fs some_ sh shard
      have low := shard_small shards.val fs some_
      have entered := entry_value sh fs.len (by omega) entry entered
      obtain ⟨o,ho,vo⟩ := sums _ (Nat.le_of_lt low)
      obtain ⟨c,hc,vc⟩ := filled.cursor _ o ho
      refine (read_array (by rw [shard]; exact (List.getElem?_eq_some_iff.mp hc).1)).step fun i idx => ?_
      have idx := at_array i idx
      rw [shard,hc] at idx
      cases idx
      simp only [lift,bind_ok]
      have ending := spot_end (g := shardOf shards.val) at_
      have all := below_all (shardOf shards.val) v.val (shardOf shards.val fs + 1) v.val.length (le_refl _)
      have where0 : c.val = spot (shardOf shards.val) v.val k fs := by rw [vc,vo]; rfl
      refine (write_slice (by rw [small_size,filled.size]; omega)).step fun now1 put => ?_
      obtain ⟨room,put⟩ := set_slice now1 put
      rw [small_size] at room put
      have where_ : c.val = spot (shardOf shards.val) v.val k fs := by rw [vc,vo]; rfl
      have sized := filled.size
      obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 c 1#u32 (by scalar_tac)
      simp only [run,wraps,bind_ok]
      refine (write_array (by rw [shard]; exact (List.getElem?_eq_some_iff.mp hc).1)).step fun cursor1 set_ => ?_
      obtain ⟨room',seta⟩ := set_array cursor1 set_
      simp only [order_long,bind_ok]
      have few : long.val.length < Std.Usize.max := by
        have := congrArg List.length filled.long
        rw [List.length_map] at this
        have := longs_few v.val k
        have := v.property
        omega
      refine Returns.step ?_ fun pair pushed => ?_
      · split
        · obtain ⟨w,push⟩ := push_returns (x := (⟨in_off,fs.len⟩ : LongFrag)) few
          unfold Returns; simp only [push,bind_ok]; exact ⟨_,rfl⟩
        · exact ⟨_,rfl⟩
      obtain ⟨long1,back1⟩ := pair
      have both : back1 = (fun i5 im => next_back im (some i5)) ∧ long1.val.map (fun l => (l.in_off.val,l.len.val)) = longs v.val (k+1) := by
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
          have : long2.val = long.val ++ [⟨in_off,fs.len⟩] := by
            unfold alloc.vec.Vec.push at push
            dsimp only at push
            split at push
            · have := show _ = long2 by simpa using push
              subst this
              simp
            · simp at push
          rw [this,List.map_append,filled.long,ite_eq_left big]
          simp [filled.in_off]
        · rw [ite_eq_right (fun h => big (edge.mp h))] at pushed
          simp only [ok.injEq,Prod.mk.injEq] at pushed
          obtain ⟨rfl,rfl⟩ := pushed
          exact ⟨rfl,by rw [filled.long,ite_eq_right big,List.append_nil]⟩
      obtain ⟨rfl,long_⟩ := both
      have upto := start_mono v.val (Nat.succ_le_of_lt lt)
      rw [start_step at_] at upto
      obtain ⟨t,run2,wraps2,sum2⟩ := Straight.plus32 in_off fs.len (by rw [filled.in_off]; scalar_tac)
      simp only [run2,wraps2,bind_ok]
      refine Ends.ret ⟨⟨k+1,lt,by dsimp only; rw [same]; exact len,by dsimp only; omega,?_,?_,?_⟩,by dsimp only; omega⟩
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
      · refine ⟨by dsimp only; rw [put,List.length_set]; exact sized,fun j f less at' => ?_,long_,fun s o' so => ?_,
          by dsimp only; rw [sum2,filled.in_off,start_step at_]⟩
        · dsimp only
          rw [put,List.getElem?_set,where_]
          rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · rw [ite_eq_right (Ne.symm (spot_apart less at' at_))]
            exact filled.record j f less at'
          · rw [at_] at at'
            cases at'
            rw [ite_eq_left rfl,ite_eq_left (by rw [← where_]; exact room)]
            exact ⟨fs1,in_off,rfl,made,filled.in_off⟩
        · dsimp only
          obtain ⟨y,ny,vy⟩ := filled.cursor s o' so
          rw [seta,shard,List.getElem?_set]
          by_cases eq : shardOf shards.val fs = s
          · subst eq
            rw [hc] at ny
            cases ny
            refine ⟨z,by simp at room' ⊢; omega,?_⟩
            rw [before_step at_,sum,vy]
            simp [Nat.add_assoc]
          · exact ⟨y,by simp [eq,ny],by rw [before_step at_,vy]; simp [eq]⟩

/-- The sort of a section's fragments describes them in input order. -/
theorem bucket_sound {shards : Std.Usize} (n : Std.Usize) (storage : bald_input_storage.LinkStorage) (v : Slice FragStage)
    (counts : Array Std.U32 shards) (some_ : 0 < shards.val) (most : shards.val ≤ 32) (small : v.val.length < 2^32)
    (total : startOf v.val v.val.length < 2^32) (wide : n.val = shards.val + 1)
    (counted_ : ∀ s : Nat, s < shards.val → ∃ c, counts.val[s]? = some c ∧ c.val = before (shardOf shards.val) v.val s v.val.length) :
    Ends (bucket_by_shard n storage v counts) fun sec => GoodScan sec v.val (shardOf shards.val) := by
  unfold bucket_by_shard
  obtain ⟨m,run,wraps,sum⟩ := Straight.plusSize shards 1#usize (by scalar_tac)
  simp only [run,wraps,lift,bind_ok]
  refine Returns.step ⟨(),Straight.holds _ (UScalar.eq_of_val_eq (by rw [wide]; exact sum.symm))⟩ fun _ _ => ?_
  refine Ends.step (offsets_sound counts (shardOf shards.val) v.val counted_ small wide) fun off sums => ?_
  simp only [bald_input_storage.LinkStorage.slice_sparse_prefault,bald_input_storage.LinkStorage.slice_zeroed,
    bald_input_storage.LinkStorage.boxed,bald_input_storage.LinkStorage.copy_slice,bind_ok]
  refine Returns.step ⟨_,rfl⟩ fun staged first => ?_
  have first := start_slice v staged first
  simp only [core.slice.Slice.iter_mut,bind_ok]
  subst first
  refine Ends.step (fill_sound shards v _ _ off some_ most wide small total sums
    (by simp) (by simp)) fun r ⟨⟨cursor,in_off,filled⟩,len,entries⟩ => Ends.ret ?_
  obtain ⟨frags1,long,back⟩ := r
  dsimp only at filled len entries ⊢
  refine ⟨len,filled.size,small,total,fun f _ => (shard_small shards.val f some_).trans_le most,entries,?_,fun k f at_ => ?_,fun f _ => ?_,by rw [wide]; exact runs_of_below filled.size sums⟩
  · dsimp only
    have : (alloc.vec.Vec.deref long).val = long.val := by simp [alloc.vec.Vec.deref]
    rw [this]
    exact filled.long
  · obtain ⟨o,ho,vo⟩ := sums _ (Nat.le_of_lt (shard_small shards.val f some_))
    obtain ⟨r,start,here,made,at_start⟩ := filled.record k f (List.getElem?_eq_some_iff.mp at_).1 at_
    exact ⟨o,r,start,ho,by rw [vo]; exact here,made,at_start⟩
  · obtain ⟨o,ho,vo⟩ := sums _ (Nat.le_of_lt (shard_small shards.val f some_))
    obtain ⟨p,hp,vp⟩ := sums _ (Nat.succ_le_of_lt (shard_small shards.val f some_))
    exact ⟨o,p,ho,hp,by rw [vo,vp]; rfl⟩

#print axioms spot_apart
#print axioms bucket_sound
end bald_layout_bin_merge_dedup
