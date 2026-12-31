import MergeExpand

/-! Where a relocation into a merged section goes. A lookup is right whatever
the index over the table says, since it compares offsets itself. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_merge_starts
variable {σ : Type} [Foreign σ]

/-- Where each fragment was put. -/
abbrev Put := Nat → FragStage → Std.U32 → Prop

/-- The start of each fragment, and an entry for the end of the last. -/
structure StartRows (table : List FragStart) (st : List FragStage) (put : Put) : Prop where
  size : table.length = st.length + 1
  each : ∀ (k : Nat) (f : FragStage), st[k]? = some f → ∃ s, table[k]? = some s ∧ s.in_off.val = startOf st k ∧ put k f s.out_off
  last : ∃ s, table[st.length]? = some s ∧ s.in_off.val = startOf st st.length ∧
    ∀ (k : Nat) (f : FragStage), st.length = k + 1 → st[k]? = some f → ∃ o, put k f o ∧ s.out_off.val = (o.val + f.len.val) % 2^32

/-- The input offset lies in a fragment, or it is the end of the last one. -/
def Lands (st : List FragStage) (put : Put) (off dest : Nat) : Prop :=
  (∃ k f o, st[k]? = some f ∧ put k f o ∧ startOf st k ≤ off ∧ off < startOf st k + f.len.val ∧ dest = o.val + (off - startOf st k)) ∨
    (off = startOf st st.length ∧ ∀ (k : Nat) (f : FragStage), st.length = k + 1 → st[k]? = some f →
      ∃ o, put k f o ∧ dest = (o.val + f.len.val) % 2^32)

private theorem next_two {A B : Type} {z : core.iter.adapters.zip.Zip (core.slice.iter.Iter A) (core.slice.iter.Iter B)} :
    Gives (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter A) (core.iter.traits.iterator.IteratorSliceIter B) z) fun r =>
      ∀ p, r.1 = some p → z.fst.slice.val[z.fst.i]? = some p.1 ∧ z.snd.slice.val[z.snd.i]? = some p.2 ∧
        r.2.fst.slice = z.fst.slice ∧ r.2.snd.slice = z.snd.slice ∧ r.2.fst.i = z.fst.i + 1 ∧ r.2.snd.i = z.snd.i + 1 := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  refine Gives.step fun x ran => ?_
  obtain ⟨keep,_,go⟩ := next_element x ran
  obtain ⟨o,rest⟩ := x
  cases o with
  | none => exact Gives.ret fun p eq => by cases eq
  | some a =>
    refine Gives.step fun y ran' => ?_
    obtain ⟨keep',_,go'⟩ := next_element y ran'
    obtain ⟨o',rest'⟩ := y
    cases o' with
    | none => exact Gives.ret fun p eq => by cases eq
    | some b =>
      refine Gives.ret fun p eq => ?_
      cases eq
      exact ⟨(go a rfl).1,(go' b rfl).1,keep,keep',(go a rfl).2,(go' b rfl).2⟩

/-- If the short search returns a value, it read the output offset
of a fragment starting at the requested byte, or the end label.
This does not require the radix to select the right group of four. -/
theorem try_start_sound {table : FragStarts} {st : List FragStage} {put : Put}
    (rows : StartRows table.starts.val st put) (nonempty : ∀ f ∈ st, 0 < f.len.val) (off : Std.U64) :
    Gives (FragStarts.try_start table off) fun r => ∀ dest, r = some dest → Lands st put off.val dest.val := by
  unfold FragStarts.try_start
  simp only [lift,bind_ok]
  try refine Gives.step (m := (_ >>> _ : Result _)) fun _ _ => ?_
  refine Gives.step fun first _ => ?_
  cases first with
  | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact Gives.ret fun _ eq => by cases eq
  | some first =>
  simp only [core.option.Try.branch,bind_ok]
  generalize Usize.checked_add first 1#usize = start
  cases start with
  | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact Gives.ret fun _ eq => by cases eq
  | some start =>
  simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  split
  case isFalse => simp only [core.option.FromResidual.from_residual,bind_ok]; exact Gives.ret fun _ eq => by cases eq
  simp only [core.option.Try.branch,bind_ok]
  generalize same : table.starts.drop start = rest
  have slice_ : rest.val = table.starts.val.drop start.val := by rw [← same]; simp [Slice.drop]
  unfold core.slice.Slice.first_chunk
  split
  case isFalse =>
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    exact Gives.ret fun _ eq => by cases eq
  simp only [bind_ok,core.option.Try.branch]
  refine Gives.step fun _ _ => ?_
  refine Gives.step fun _ _ => ?_
  try refine Gives.step (m := (_ + _ : Result Std.Usize)) fun _ _ => ?_
  refine Gives.step fun _ _ => ?_
  try refine Gives.step (m := (_ + _ : Result Std.Usize)) fun _ _ => ?_
  refine Gives.step fun hit ran => ?_
  have at_ := at_array hit ran
  simp only [Array.from_val,List.getElem?_take,slice_,List.getElem?_drop] at at_
  split at at_
  case isFalse => cases at_
  simp only [core.bool.Bool.then_some,decide_eq_true_eq]
  split
  case isFalse => exact Gives.ret fun _ eq => by cases eq
  rename_i matches_
  refine Gives.ret fun dest eq => ?_
  cases eq
  generalize k_ : start.val + _ = k at at_
  have size := rows.size
  rcases Nat.lt_or_ge k st.length with lt | ge
  · have found := (List.getElem?_eq_getElem lt)
    obtain ⟨entry,at_k,here,placed⟩ := rows.each k _ found
    rw [at_] at at_k
    cases at_k
    have length := nonempty _ (List.mem_of_getElem? found)
    refine .inl ⟨k,_,_,found,placed,?_,?_,?_⟩ <;> rw [← matches_] <;> simp [here,length]
  · have inside := List.getElem?_eq_some_iff.mp at_
    have last : k = st.length := by have := inside.choose; omega
    obtain ⟨entry,at_k,here,placed⟩ := rows.last
    rw [← last,at_] at at_k
    cases at_k
    refine .inr ⟨by rw [← matches_]; simpa using here,fun i f end_ at_i => ?_⟩
    obtain ⟨o,put_,result⟩ := placed i f end_ at_i
    exact ⟨o,put_,by simpa using result⟩

/-- What a lookup finds is right. -/
theorem map_offset_sound {table : FragStarts} {st : List FragStage} {put : Put} (rows : StartRows table.starts.val st put) (off : Std.U64) :
    Gives (FragStarts.map_offset table off) fun r => ∀ dest, r = some dest → Lands st put off.val dest.val := by
  unfold FragStarts.map_offset
  refine Gives.step fun first _ => ?_
  cases first with
  | none => simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]; exact Gives.ret fun _ eq => by cases eq
  | some first =>
  simp only [core.option.Try.branch,bind_ok,core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases inside : first.val ≤ table.starts.length
  swap
  · have : ¬first ≤ table.starts.len := by scalar_tac
    simp only [inside,ite_false,bind_ok,core.option.FromResidual.from_residual]
    exact Gives.ret fun _ eq => by cases eq
  simp only [inside,ite_true,bind_ok]
  generalize same : table.starts.drop first = rest
  have same : rest.val = table.starts.val.drop first.val := by rw [← same]; simp [Slice.drop]
  refine Gives.step fun it began => ?_
  have began := start_slice rest it began
  by_cases some_ : (1#usize : Std.Usize).val ≤ rest.length
  swap
  · simp only [some_,ite_false,bind_ok,core.option.FromResidual.from_residual]
    exact Gives.ret fun _ eq => by cases eq
  simp only [some_,ite_true,bind_ok]
  refine Gives.step fun pair began' => ?_
  have began' := start_pair it _ pair began'
  unfold FragStarts.map_offset_loop
  have tail : (rest.drop 1#usize).val = rest.val.drop 1 := by simp [Slice.drop]
  generalize rest.drop 1#usize = after at began' tail
  refine Gives.loops (fun z => z.fst.slice = rest ∧ z.snd.slice = after ∧ z.snd.i = z.fst.i) ?_
    (by rw [began',began]; exact ⟨rfl,rfl,rfl⟩)
  rintro z ⟨one,two,at_⟩
  unfold FragStarts.map_offset_loop.body
  refine Gives.step fun r ran => ?_
  have go := next_two r ran
  obtain ⟨o,z'⟩ := r
  dsimp only [uncurry]
  cases o with
  | none =>
    dsimp only
    simp only [core.slice.Slice.last,bind_ok]
    have some_ : 1 ≤ rest.val.length := some_
    have long : rest.val.length = table.starts.val.length - first.val := by rw [same,List.length_drop]
    have size := rows.size
    have ends : rest.val.getLast? = table.starts.val[st.length]? := by
      rw [List.getLast?_eq_getElem?,same,List.getElem?_drop,← same,long]
      congr 1
      omega
    obtain ⟨s,here,in_off,out⟩ := rows.last
    rw [here] at ends
    simp only [ends,core.option.Option.filter,FragStarts.map_offset.closure.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1FragStartBool.call_once,lift,bind_ok]
    by_cases hit : core.convert.num.FromU64U32.from s.in_off = off
    · simp only [hit,decide_true,ite_true,core.option.Option.map_some,bind_ok,
        FragStarts.map_offset.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1FragStartU64.call_once]
      refine Gives.step fun m made => ?_
      have made : some (core.convert.num.FromU64U32.from s.out_off) = m := by simpa using made
      subst made
      refine Gives.ret ?_
      intro dest eq
      cases eq
      refine .inr ⟨by rw [← hit]; simpa using in_off,fun k f last_ at' => ?_⟩
      obtain ⟨o,put_,eq⟩ := out k f last_ at'
      exact ⟨o,put_,by simpa using eq⟩
    · simp only [hit,decide_false,Bool.false_eq_true,ite_false,core.option.Option.map_none,bind_ok]
      refine Gives.ret ?_; intro _ eq; cases eq
  | some p =>
    obtain ⟨s,next⟩ := p
    obtain ⟨hs,hn,one',two',i',j'⟩ := go _ rfl
    dsimp only at hs hn one' two' i' j' ⊢
    rw [one,same,List.getElem?_drop] at hs
    rw [two,tail,at_,List.getElem?_drop,same,List.getElem?_drop] at hn
    simp only [lift,bind_ok]
    split
    · rename_i past
      have past : off.val < next.in_off.val := by simpa [UScalar.lt_equiv] using past
      have low : (core.convert.num.FromU64U32.from s.in_off).val = s.in_off.val := by simp
      have out : (core.convert.num.FromU64U32.from s.out_off).val = s.out_off.val := by simp
      have less := U64.checked_sub_bv_spec off (core.convert.num.FromU64U32.from s.in_off)
      generalize U64.checked_sub off (core.convert.num.FromU64U32.from s.in_off) = moved at less ⊢
      cases moved with
      | none => simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]; refine Gives.ret ?_; intro _ eq; cases eq
      | some v =>
        obtain ⟨le,val,_⟩ := less
        rw [low] at le val
        obtain ⟨w,run,wraps,sum⟩ := Straight.plus64 (core.convert.num.FromU64U32.from s.out_off) v (by rw [out]; scalar_tac)
        simp only [core.option.Try.branch,run,wraps,bind_ok]
        refine Gives.ret ?_
        intro dest eq
        cases eq
        have lt := (List.getElem?_eq_some_iff.mp hn).1
        have size := rows.size
        have k : first.val + z.fst.i < st.length := by omega
        have at' : st[first.val + z.fst.i]? = some st[first.val + z.fst.i] := List.getElem?_eq_getElem k
        obtain ⟨s',here,in_off,put_⟩ := rows.each _ _ at'
        rw [hs] at here
        cases here
        have ends : next.in_off.val = startOf st (first.val + z.fst.i + 1) := by
          rw [show first.val + (1 + z.fst.i) = first.val + z.fst.i + 1 by omega] at hn
          by_cases more : first.val + z.fst.i + 1 < st.length
          · obtain ⟨s',here,in_off,_⟩ := rows.each _ _ (List.getElem?_eq_getElem more)
            rw [hn] at here
            cases here
            exact in_off
          · obtain ⟨s',here,in_off,_⟩ := rows.last
            rw [show st.length = first.val + z.fst.i + 1 by omega,hn] at here
            cases here
            rw [in_off]
            congr 1
            omega
        rw [start_step at'] at ends
        exact .inl ⟨_,_,_,at',put_,by omega,by omega,by rw [sum,out,val,in_off]⟩
    · exact Gives.ret ⟨by rw [one',one],by rw [two',two],by omega⟩

/-- An iterator that gives the length and the place of each fragment. -/
def Feeds {T : Type} (inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)) (st : List FragStage) (put : Put)
    (walks : Nat → T → Prop) : Prop :=
  ∀ k it, walks k it → Gives (inst.next it) fun r => (st.length ≤ k → r.1 = none) ∧
    ∀ f, st[k]? = some f → walks (k+1) r.2 ∧ ∃ o, r.1 = some (f.len,o) ∧ put k f o

abbrev Starts := core.slice.iter.IterMut FragStart → core.slice.iter.IterMut FragStart

theorem collect_sound {T : Type} {inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)} {st : List FragStage} {put : Put}
    {walks : Nat → T → Prop} (feeds : Feeds inst st put walks) (storage : bald_input_storage.LinkStorage) (compact : Option bald_merge_radix.OrderedRadix)
    (count : Std.Usize) (all : count.val = st.length) (small : st.length + 1 < 2^32) (total : startOf st st.length < 2^32) (it : T) (start : walks 0 it) :
    Gives (bald_merge_starts.collect inst storage count it compact) fun t => StartRows t.1.val st put := by
  unfold bald_merge_starts.collect
  obtain ⟨n,run,wraps,sum⟩ := Straight.plusSize count 1#usize (by have := small_size; scalar_tac)
  simp only [run,wraps,lift,bald_input_storage.LinkStorage.slice_zeroed,core.slice.Slice.iter_mut,bind_ok]
  dsimp only [uncurry]
  generalize zero : (Slice.from (List.replicate n.val (default : FragStart)) _ : Slice FragStart) = blank
  have zeros : blank.val.length = st.length + 1 := by rw [← zero]; simp [sum,all]
  clear zero
  let Written (k : Nat) (back : Starts) : Prop := ∀ im, im.slice.val.length = st.length + 1 → (back im).slice.val.length = st.length + 1 ∧
    (∀ (j : Nat) (f : FragStage), j < k → st[j]? = some f → ∃ s, (back im).slice.val[j]? = some s ∧ s.in_off.val = startOf st j ∧ put j f s.out_off) ∧
    ∀ j, k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?
  refine Gives.step fun r ran => ?_
  unfold collect_loop at ran
  have ends := Gives.loops (post := fun r => r.2.2.2.1.val = st.length ∧ r.2.1.val = startOf st st.length ∧
      (∀ (j : Nat) (f : FragStage), st.length = j + 1 → st[j]? = some f → ∃ o, put j f o ∧ r.2.2.1.val = (o.val + f.len.val) % 2^32) ∧
      r.2.2.2.2.slice.val.length = st.length + 1 ∧
      ∀ (j : Nat) (f : FragStage), st[j]? = some f → ∃ s, r.2.2.2.2.slice.val[j]? = some s ∧ s.in_off.val = startOf st j ∧ put j f s.out_off)
    (fun x => ∃ k, k ≤ st.length ∧ x.1.slice.val.length = st.length + 1 ∧ x.1.i = k ∧ Written k x.2.1 ∧ walks k x.2.2.1 ∧
      x.2.2.2.2.1.val = startOf st k ∧ x.2.2.2.2.2.2.val = k ∧
      ∀ (j : Nat) (f : FragStage), k = j + 1 → st[j]? = some f → ∃ o, put j f o ∧ x.2.2.2.2.2.1.val = (o.val + f.len.val) % 2^32) ?_
    ⟨0,Nat.zero_le _,zeros,rfl,fun im len => ⟨len,fun j f lt => absurd lt (Nat.not_lt_zero _),fun _ _ => rfl⟩,start,rfl,rfl,fun j f eq => by omega⟩ r ran
  · obtain ⟨radix,i,o,filled,back⟩ := r
    dsimp only at ends ⊢
    obtain ⟨full,in_off,out,len,each⟩ := ends
    dsimp only [uncurry]
    split
    swap
    · exact Gives.step fun _ _ => fun x bad => by simp at bad
    refine Gives.step fun rows put_ => Gives.ret ?_
    obtain ⟨_,put_⟩ := set_slice rows put_
    dsimp only
    refine ⟨by rw [put_,List.length_set]; exact len,fun k f at_ => ?_,⟨⟨i,o⟩,by rw [put_,all]; simp [len],in_off,out⟩⟩
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [put_,all,List.getElem?_set_ne (by omega)]
    exact each k f at_
  rintro ⟨iter,back,it,radix,i,o,filled⟩ ⟨k,within,len,pos,waits,walk,in_off,count_,out⟩
  dsimp only at len pos waits walk in_off count_ out
  dsimp only [uncurry]
  unfold collect_loop.body
  refine Gives.step fun x next => ?_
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
    refine Gives.step fun x fed => ?_
    obtain ⟨stop,go⟩ := feeds k it walk x fed
    obtain ⟨item,it1⟩ := x
    dsimp only at stop go
    by_cases more : k < st.length
    · have at_ : st[k]? = some st[k] := List.getElem?_eq_getElem more
      generalize st[k] = f at at_
      obtain ⟨walk1,p,eq,put_⟩ := go f at_
      subst eq
      simp only [lift,bind_ok]
      refine Gives.step fun y wrote => ?_
      obtain ⟨radix1,rfl⟩ : ∃ r, y = (r, fun fs im => next_back im (some fs)) := by
        cases radix with
        | none => exact ⟨none,by simpa using wrote.symm⟩
        | some radix =>
          simp only [lift,bind_ok] at wrote
          obtain ⟨r,_,done_⟩ := bound wrote
          exact ⟨some r,by simpa using done_.symm⟩
      dsimp only [uncurry]
      have room : startOf st (k+1) ≤ startOf st st.length := start_mono st more
      rw [start_step at_] at room
      obtain ⟨a,run1,wraps1,sum1⟩ := Straight.plus32 i f.len (by scalar_tac)
      obtain ⟨b,run2,wraps2,sum2⟩ := Straight.plusSize filled 1#usize (by have := small_size; scalar_tac)
      simp only [run1,wraps1,run2,wraps2,bind_ok]
      refine Gives.ret ⟨k+1,more,by dsimp only; rw [same]; exact len,by dsimp only; omega,?_,walk1,by rw [start_step at_]; dsimp only; omega,
        by dsimp only; rw [sum2,count_]; rfl,?_⟩
      · intro im im_
        dsimp only
        rw [write]
        obtain ⟨len_,done_,rest_⟩ := waits { im with slice := im.slice.setAtNat iter.i ⟨i,p⟩ } (by simpa [Slice.setAtNat] using im_)
        refine ⟨len_,fun j g less at' => ?_,fun j more' => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
          · exact done_ j g less at'
          · rw [at_] at at'
            cases at'
            refine ⟨⟨i,p⟩,?_,in_off,put_⟩
            rw [rest_ _ (le_refl _)]
            simp [Slice.setAtNat,pos,im_,within]
        · rw [rest_ j (by omega)]
          have : iter.i ≠ j := by omega
          simp [Slice.setAtNat,List.getElem?_set,this]
      · intro j g eq at'
        obtain rfl : k = j := by omega
        rw [at_] at at'
        cases at'
        exact ⟨p,put_,by simp [U32.size,U32.numBits]⟩
    · obtain rfl : k = st.length := by omega
      have eq := stop (le_refl _)
      subst eq
      refine Gives.ret ?_
      rw [write]
      obtain ⟨len_,done_,_⟩ := waits { iter1 with slice := iter1.slice.setAtNat iter.i old } (by simp [Slice.setAtNat,same,len])
      exact ⟨count_,in_off,out,len_,fun j f at_ => done_ j f (List.getElem?_eq_some_iff.mp at_).1 at_⟩

theorem build_sound {T : Type} {inst : core.iter.traits.iterator.Iterator T (Std.U32 × Std.U32)} {st : List FragStage} {put : Put}
    {walks : Nat → T → Prop} (feeds : Feeds inst st put walks) (storage : bald_input_storage.LinkStorage) (compact : Bool)
    (count : Std.Usize) (all : count.val = st.length) (small : st.length + 1 < 2^32) (total : startOf st st.length < 2^32) (it : T) (start : walks 0 it) :
    Gives (FragStarts.build inst storage compact count it) fun t => StartRows t.starts.val st put := by
  unfold FragStarts.build
  refine Gives.step fun isSmall _ => ?_
  refine Gives.step fun compact _ => Gives.step fun r got => ?_
  have rows := collect_sound feeds storage compact count all small total it start r got
  obtain ⟨starts,index⟩ := r
  cases index with
  | none => split <;> exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret rows
  | some _ => exact Gives.step fun _ _ => Gives.ret rows

/-- A compact result, moved to the place of its shard. -/
def Moved {n shards : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (results : List Std.U32)
    (bases : Array Std.U32 shards) : Put := fun k f o =>
  ∃ (off word base : Std.U32), sec.offsets.val[g f]? = some off ∧ results[off.val + before g st (g f) k]? = some word ∧
    bases.val[g f]? = some base ∧ (word.val % 2^31 + base.val < 2^32 → o.val = word.val % 2^31 + base.val)

/-- The fragments in input order with the results that belong to them. -/
abbrev Results (shards n : Std.Usize) := core.iter.traits.iterator.IteratorMap (InOrder.Insts.CoreIterTraitsIteratorIteratorOrderedFrag n)
  (ordered_starts.closure.Insts.CoreOpsFunctionFnMutTupleOrderedFragPairU32U32 shards n)

theorem moved_feeds {shards n : Std.Usize} (sec : ScanSec n) (st : List FragStage) (g : FragStage → Nat) (good : GoodScan sec st g)
    (results : Slice Std.U32) (bases : Array Std.U32 shards) :
    Feeds (Results shards n) st (Moved sec st g results.val bases) fun k x => Walk sec st g k x.iter ∧ x.f = (results,bases) := by
  rintro k ⟨walker,captured⟩ ⟨walk,eq⟩
  dsimp only at walk eq
  subst eq
  dsimp only [core.iter.traits.iterator.IteratorMap,core.iter.adapters.map.Map.next]
  refine Gives.step fun x next => ?_
  obtain ⟨stop,go⟩ := walk_next good walk x next
  obtain ⟨o,walker1⟩ := x
  dsimp only at stop go
  cases o with
  | none => exact Gives.ret ⟨fun _ => rfl,fun f at_ => by obtain ⟨_,_,eq,_⟩ := go f at_; cases eq⟩
  | some o =>
    have call : Gives (ordered_starts.closure.Insts.CoreOpsFunctionFnMutTupleOrderedFragPairU32U32.call_mut shards n (results,bases) o) fun y =>
        y.2 = (results,bases) ∧ ∀ f, st[k]? = some f → ∃ w, y.1 = (f.len,w) ∧ Moved sec st g results.val bases k f w := by
      unfold ordered_starts.closure.Insts.CoreOpsFunctionFnMutTupleOrderedFragPairU32U32.call_mut
      refine Gives.step fun word word_ => ?_
      simp only [result_owned,lift,bind_ok]
      refine Gives.step fun base base_ => ?_
      have word_ := at_slice word word_
      have base_ := at_array base base_
      have low : (word &&& ~~~2147483648#u32).val = word.val % 2^31 := by
        have : (~~~2147483648#u32 : Std.U32).val = 2^31 - 1 := by decide +kernel
        rw [UScalar.val_and,this,Nat.and_two_pow_sub_one_eq_mod]
      have found (z : Std.U32) (sum : word.val % 2^31 + base.val < 2^32 → z.val = word.val % 2^31 + base.val) : ∀ f, st[k]? = some f →
          ∃ w, (o.len,z) = (f.len,w) ∧ Moved sec st g results.val bases k f w := by
        intro f at_
        obtain ⟨_,o',eq,shard,_,length,off,off_,record⟩ := go f at_
        cases eq
        exact ⟨z,by rw [length],off,word,base,off_,by rw [← record]; exact word_,by rw [← shard]; exact base_,sum⟩
      try
        refine Gives.step (m := (_ + _ : Result _)) fun z ran => ?_
        refine Gives.ret ⟨rfl,found z fun room => ?_⟩
        obtain ⟨z',run,_,sum⟩ := Straight.plus32 (word &&& ~~~2147483648#u32) base (by rw [low]; scalar_tac)
        rw [ran] at run
        have : z = z' := by simpa using run
        rw [this,sum,low]
      try
        refine Gives.ret ⟨rfl,found _ fun room => ?_⟩
        obtain ⟨z',_,run,sum⟩ := Straight.plus32 (word &&& ~~~2147483648#u32) base (by rw [low]; scalar_tac)
        rw [run,sum,low]
    refine Gives.step fun y ran => ?_
    obtain ⟨kept,made⟩ := call y ran
    refine Gives.ret ⟨fun over => ?_,fun f at_ => ?_⟩
    · exact absurd (stop over) (by simp)
    · obtain ⟨w,eq,moved⟩ := made f at_
      exact ⟨⟨(go f at_).1,kept⟩,w,by rw [eq],moved⟩

/-- The table for lookups has the results that the full table has (`expand_sound`). -/
theorem ordered_starts_sound {shards n : Std.Usize} (storage : bald_input_storage.LinkStorage) (sec : ScanSec n) (st : List FragStage)
    (g : FragStage → Nat) (good : GoodScan sec st g) (small : st.length + 1 < 2^32) (results : Slice Std.U32) (all : results.val.length = st.length)
    (bases : Array Std.U32 shards) (compact : Bool) :
    Gives (ordered_starts storage sec results bases compact) fun t => StartRows t.starts.val st (Moved sec st g results.val bases) := by
  unfold ordered_starts
  refine Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun walker started => ?_
  have started := walk_start sec st g walker started
  simp only [core.iter.traits.iterator.Iterator.map.default,bind_ok]
  exact build_sound (moved_feeds sec st g good results bases) storage compact _ (by simpa using all) small good.total _ ⟨started,rfl⟩

#print axioms try_start_sound
#print axioms map_offset_sound
#print axioms build_sound
#print axioms ordered_starts_sound
end bald_layout_bin_merge_dedup
