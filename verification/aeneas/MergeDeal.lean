import MergeFill

/-! The sort of a section that several workers scanned. It gives the same good
scan as one worker's sort of all fragments (`bucket_sound`). -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_parts
variable {σ : Type} [Foreign σ]

/-- The fragments of these parts, in order. -/
def together {shards : Std.Usize} (parts : List (Part shards)) : List FragStage := parts.flatMap (·.fragments.val)

/-- A part knows how many fragments of each shard it has. -/
def Counted {shards : Std.Usize} (p : Part shards) : Prop := ∀ s : Nat, s < shards.val → ∃ c, p.counts.val[s]? = some c ∧
  c.val = before (shardOf shards.val) p.fragments.val s p.fragments.val.length

/-- Each part starts where the fragments of the earlier ones end. -/
def Follows {shards : Std.Usize} : Nat → List (Part shards) → Prop
  | _, [] => True
  | s, p :: ps => p.range.start.val = s ∧ Follows (s + startOf p.fragments.val p.fragments.val.length) ps

def room {shards : Std.Usize} (p : Part shards) (s : Nat) : Nat := (p.counts.val[s]?.map (·.val)).getD 0

theorem room_eq {shards : Std.Usize} {p : Part shards} (c : Counted p) (s : Nat) (some_ : 0 < shards.val) :
    room p s = before (shardOf shards.val) p.fragments.val s p.fragments.val.length := by
  unfold room
  by_cases lt : s < shards.val
  · obtain ⟨c,h,v⟩ := c s lt
    rw [h]; exact v
  · rw [List.getElem?_eq_none (by have := p.counts.property; omega)]
    have none_ : ∀ k, before (shardOf shards.val) p.fragments.val s k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        simp only [before,ih]
        cases p.fragments.val[k]? with
        | none => rfl
        | some f =>
          have := shard_small shards.val f some_
          dsimp only
          rw [ite_eq_right (by omega)]
    simp [none_]

theorem together_cons {shards : Std.Usize} (p : Part shards) (ps : List (Part shards)) : together (p :: ps) = p.fragments.val ++ together ps := rfl

theorem before_cons {shards : Std.Usize} (g : FragStage → Nat) (p : Part shards) (ps : List (Part shards)) (s : Nat) :
    before g (together (p :: ps)) s (together (p :: ps)).length =
      before g p.fragments.val s p.fragments.val.length + before g (together ps) s (together ps).length := by
  rw [together_cons,List.length_append,before_append]

/-- A shard's fragments, over all parts. -/
theorem rooms {shards : Std.Usize} (some_ : 0 < shards.val) (s : Nat) : ∀ {ps : List (Part shards)}, (∀ p ∈ ps, Counted p) →
    (ps.map (room · s)).sum = before (shardOf shards.val) (together ps) s (together ps).length
  | [], _ => rfl
  | p :: ps, c => by
    rw [before_cons,List.map_cons,List.sum_cons,room_eq (c p (List.mem_cons_self ..)) s some_,
      rooms some_ s fun q mq => c q (List.mem_cons_of_mem _ mq)]

theorem firsts {shards : Std.Usize} (some_ : 0 < shards.val) {ps : List (Part shards)} (c : ∀ p ∈ ps, Counted p) : ∀ s,
    ((List.range s).map fun t => (ps.map (room · t)).sum).sum = below (shardOf shards.val) (together ps) (together ps).length s
  | 0 => rfl
  | s+1 => by
    rw [List.range_succ,List.map_append,List.sum_append,firsts some_ c s,List.map_singleton,List.sum_singleton,rooms some_ s c]
    rfl

/-- The worker of a part writes only in the runs of that part. -/
theorem part_window {shards : Std.Usize} (p : Part shards) (first used : Nat → Nat) : Window
    ⟨fun frags s at_ record => if at_.val < room p s.val then do
        let i ← bald_par.index (first s.val + used s.val + at_.val)
        Slice.update frags i record
      else fail .panic⟩ (fun s => first s + used s) (room p) := by
  intro t s at_ r t' ran
  dsimp only at ran
  split at ran
  swap
  · simp at ran
  rename_i lt
  obtain ⟨i,idx,put⟩ := bound ran
  have value : i.val = first s.val + used s.val + at_.val := by
    unfold bald_par.index at idx
    split at idx
    · have := show _ = i by simpa using idx
      rw [← this]; rfl
    · simp at idx
  obtain ⟨inside,eq⟩ := set_slice t' put
  rw [value] at inside eq
  exact ⟨lt,inside,eq⟩

theorem window_room {shards : Std.Usize} (p : Part shards) (first used : Nat → Nat) : Roomy
    ⟨fun frags s at_ record => if at_.val < room p s.val then do
        let i ← bald_par.index (first s.val + used s.val + at_.val)
        Slice.update frags i record
      else fail .panic⟩ (fun s => first s + used s) (room p) := by
  intro t s at_ r lt inside
  have := t.property
  dsimp only at inside ⊢
  rw [ite_eq_left lt]
  unfold bald_par.index
  rw [dite_eq_left (by omega)]
  simp only [bind_ok]
  exact write_slice inside

theorem go_sound {shards : Std.Usize} (some_ : 0 < shards.val) (most : shards.val ≤ 32) (first : Nat → Nat) : ∀ (ps : List (Part shards))
    (used : Nat → Nat) (frags : Slice FragScan) (order : List Std.U16) (start : Nat),
    (∀ p ∈ ps, Counted p) → Follows start ps → start + startOf (together ps) (together ps).length < 2^32 →
    order.length = (together ps).length →
    (∀ s t, s < t → first s + used s + before (shardOf shards.val) (together ps) s (together ps).length ≤ first t) →
    order.length ≤ Std.Usize.max →
    (∀ s, 0 < before (shardOf shards.val) (together ps) s (together ps).length →
      first s + used s + before (shardOf shards.val) (together ps) s (together ps).length ≤ frags.val.length) →
    Ends (fill_all.go room first ps used frags order) fun r =>
      (r.1.flatMap (·.val)).map (fun l => (l.in_off.val,l.len.val)) =
        (longs (together ps) (together ps).length).map (fun q => (start + q.1,q.2)) ∧
      r.2.1.val.length = frags.val.length ∧
      (∀ (k : Nat) (f : FragStage), (together ps)[k]? = some f → ∃ (r' : FragScan) (at_ : Std.U32),
        r.2.1.val[slot (shardOf shards.val) (together ps) (fun s => first s + used s) k f]? = some r' ∧
          FragScan.new f.h f.h2 at_ f.len = ok r' ∧ at_.val = start + startOf (together ps) k) ∧
      (∀ i, (∀ (k : Nat) (f : FragStage), (together ps)[k]? = some f → slot (shardOf shards.val) (together ps) (fun s => first s + used s) k f ≠ i) →
        r.2.1.val[i]? = frags.val[i]?) ∧
      r.2.2.length = (together ps).length ∧
      (∀ (k : Nat) (f : FragStage), (together ps)[k]? = some f → ∃ e : Std.U16, r.2.2[k]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f) ∧ r.1.length = ps.length
  | [], used, frags, order, start, _, _, _, len, _, _, _ => by
    unfold fill_all.go
    refine Ends.ret ⟨rfl,rfl,fun k f at_ => by simp [together] at at_,fun _ _ => rfl,len,fun k f at_ => by simp [together] at at_,rfl⟩
  | p :: ps, used, frags, order, start, counted_, follows, total, len, apart, sized, rooms_ => by
    have mine := counted_ p (List.mem_cons_self ..)
    obtain ⟨at_start,follows⟩ := follows
    rw [together_cons] at total len
    rw [List.length_append] at total len
    rw [start_right] at total
    unfold fill_all.go
    refine Ends.step (mid := fun piece : Slice Std.U16 => piece.val = order.take p.fragments.val.length) ?_ fun piece piece_ => ?_
    · rw [dite_eq_left ⟨by omega,sized⟩]
      exact Ends.ret (by simp)
    refine Ends.step (part_filled (part_window p first used) (by
        intro s t lt
        have := apart s t lt
        rw [before_cons] at this
        rw [room_eq mine s some_]
        omega) p piece frags some_ most (by rw [at_start]; omega) (by rw [piece_,List.length_take]; omega)
      (window_room p first used) (fun s => by rw [room_eq mine s some_]) (by
        intro s some'
        have := rooms_ s
        rw [before_cons] at this
        rw [room_eq mine s some_] at some' ⊢
        omega)) fun r filled => ?_
    obtain ⟨long,frags1,mine1⟩ := r
    obtain ⟨dealt,long_,len1,entries⟩ := filled
    dsimp only at dealt long_ len1 entries ⊢
    refine Ends.step (go_sound some_ most first ps (fun s => used s + room p s) frags1 (order.drop p.fragments.val.length)
      (start + startOf p.fragments.val p.fragments.val.length) (fun q mq => counted_ q (List.mem_cons_of_mem _ mq)) follows (by omega)
      (by rw [List.length_drop]; omega) (by
        intro s t lt
        have := apart s t lt
        rw [before_cons] at this
        rw [room_eq mine s some_]
        omega) (by rw [List.length_drop]; omega) (by
        intro s some'
        have := rooms_ s
        rw [before_cons] at this
        rw [room_eq mine s some_,dealt.size]
        omega)) fun r rest => ?_
    obtain ⟨longs1,frags2,order2⟩ := r
    obtain ⟨longs_,size,records,others,len2,entries2,lists⟩ := rest
    dsimp only at longs_ size records others len2 entries2 ⊢
    -- The slots of a later part count from the end of this one.
    have moved (k : Nat) (f : FragStage) : slot (shardOf shards.val) (together ps) (fun s => first s + (used s + room p s)) k f =
        slot (shardOf shards.val) (p.fragments.val ++ together ps) (fun s => first s + used s) (p.fragments.val.length + k) f := by
      unfold slot
      dsimp only
      rw [before_append,room_eq mine _ some_]
      omega
    have early (k : Nat) (f : FragStage) (lt : k ≤ p.fragments.val.length) : slot (shardOf shards.val) (p.fragments.val ++ together ps) (fun s => first s + used s) k f =
        slot (shardOf shards.val) p.fragments.val (fun s => first s + used s) k f := by
      unfold slot
      rw [before_left _ _ _ _ lt]
    refine Ends.ret ⟨?_,by dsimp only; rw [size,dealt.size],fun k f at_ => ?_,fun i free => ?_,?_,fun k f at_ => ?_,by dsimp only; rw [List.length_cons,List.length_cons,lists]⟩
    · dsimp only
      rw [List.flatMap_cons,List.map_append,long_,longs_,together_cons,List.length_append,longs_right,List.map_append,at_start,List.map_map]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      simp [Nat.add_assoc]
    · dsimp only
      rw [together_cons] at at_ ⊢
      by_cases lt : k < p.fragments.val.length
      · rw [List.getElem?_append_left lt] at at_
        obtain ⟨inside,r',a,here,made,begins⟩ := dealt.record k f lt at_
        refine ⟨r',a,?_,made,?_⟩
        · show frags2.val[slot (shardOf shards.val) (p.fragments.val ++ together ps) _ k f]? = _
          rw [early k f (by omega),others]
          · exact here
          · intro j e aj
            rw [moved]
            have big : p.fragments.val.length + j < (p.fragments.val ++ together ps).length := by
              have := (List.getElem?_eq_some_iff.mp aj).1
              rw [List.length_append]; omega
            have aj' : (p.fragments.val ++ together ps)[p.fragments.val.length + j]? = some e := by
              rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact aj
            have ak' : (p.fragments.val ++ together ps)[k]? = some f := by rw [List.getElem?_append_left lt]; exact at_
            have := slot_apart (g := shardOf shards.val) (room := fun s => before (shardOf shards.val) (p.fragments.val ++ together ps) s (p.fragments.val ++ together ps).length)
              (base := fun s => first s + used s) (fun s t lt => by
                have := apart s t lt
                rw [together_cons] at this
                exact this.trans (Nat.le_add_right _ _))
              (show k < p.fragments.val.length + j by omega) ak' aj' (before_lt' ak') (before_lt' aj')
            rw [early k f (by omega)] at this
            exact this.symm
        · rw [begins,at_start]
          congr 1
          exact (start_left _ _ (by omega)).symm
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp lt)
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at at_
        obtain ⟨r',a,here,made,begins⟩ := records j f at_
        rw [moved] at here
        exact ⟨r',a,here,made,by rw [begins,start_right,Nat.add_assoc]⟩
    · dsimp only
      rw [together_cons] at free
      rw [others i fun k f at_ => by
        rw [moved]
        exact free _ f (by rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; exact at_)]
      refine dealt.rest i fun j f lt at_ => ?_
      have := free j f (by rw [List.getElem?_append_left lt]; exact at_)
      rwa [early j f (by omega)] at this
    · dsimp only
      rw [List.length_append,len1,len2,together_cons,List.length_append]
    · dsimp only
      rw [together_cons] at at_
      by_cases lt : k < p.fragments.val.length
      · rw [List.getElem?_append_left lt] at at_
        rw [List.getElem?_append_left (by omega)]
        exact entries k f at_
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp lt)
        rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at at_
        rw [List.getElem?_append_right (by omega),len1,Nat.add_sub_cancel_left]
        exact entries2 j f at_

theorem fill_all_sound {shards : Std.Usize} (some_ : 0 < shards.val) (most : shards.val ≤ 32) (par : bald_par.Par) (parts : Slice (Part shards))
    (frags : Slice FragScan) (order : Slice Std.U16) (counted_ : ∀ p ∈ parts.val, Counted p) (follows : Follows 0 parts.val)
    (total : startOf (together parts.val) (together parts.val).length < 2^32) (len : order.val.length = (together parts.val).length)
    (same : frags.val.length = (together parts.val).length) :
    Ends (fill_all par parts frags order) fun r =>
      (r.1.val.flatMap (·.val)).map (fun l => (l.in_off.val,l.len.val)) = longs (together parts.val) (together parts.val).length ∧
      r.2.1.val.length = frags.val.length ∧
      (∀ (k : Nat) (f : FragStage), (together parts.val)[k]? = some f → ∃ (r' : FragScan) (at_ : Std.U32),
        r.2.1.val[spot (shardOf shards.val) (together parts.val) k f]? = some r' ∧ FragScan.new f.h f.h2 at_ f.len = ok r' ∧
          at_.val = startOf (together parts.val) k) ∧
      r.2.2.val.length = (together parts.val).length ∧
      ∀ (k : Nat) (f : FragStage), (together parts.val)[k]? = some f → ∃ e : Std.U16, r.2.2.val[k]? = some e ∧
        e.val = min f.len.val 2047 * 32 + shardOf shards.val f := by
  have start := firsts some_ counted_
  have rooms_ : (fun s => ((List.range s).map fun t => (parts.val.map fun p => room p t).sum).sum) =
      below (shardOf shards.val) (together parts.val) (together parts.val).length := funext start
  unfold fill_all
  dsimp only
  have done_ := go_sound some_ most (below (shardOf shards.val) (together parts.val) (together parts.val).length) parts.val (fun _ => 0) frags order.val 0
    counted_ follows (by omega) len (by
      intro s t lt
      exact below_mono (shardOf shards.val) _ _ (Nat.succ_le_of_lt lt)) order.property (by
      intro s _
      rw [same]
      exact below_all (shardOf shards.val) (together parts.val) (s+1) _ (le_refl _))
  obtain ⟨r,ran,done_⟩ := done_
  rw [← rooms_] at ran
  refine Ends.step (mid := fun x => r = x) ⟨r,ran,rfl⟩ fun x eq => ?_
  subst eq
  obtain ⟨longs1,frags1,order1⟩ := r
  obtain ⟨long,size,records,_,len1,entries,few⟩ := done_
  dsimp only at long size records len1 entries few ⊢
  refine Returns.step (by unfold bald_par.vec; rw [dite_eq_left (by rw [few]; exact parts.property)]; exact ⟨_,rfl⟩) fun v made => ?_
  have v_ : v.val = longs1 := by
    unfold bald_par.vec at made
    split at made
    · have := show _ = v by simpa using made
      rw [← this]; simp
    · simp at made
  rw [dite_eq_left (by rw [len1,← len]; exact order.property)]
  refine Ends.ret ⟨by dsimp only; rw [v_,long]; simp,size,fun k f at_ => ?_,by simpa using len1,fun k f at_ => by simpa using entries k f at_⟩
  obtain ⟨r',a,here,made,begins⟩ := records k f at_
  exact ⟨r',a,here,made,by simpa using begins⟩

theorem in_shard_sound {shards : Std.Usize} (some_ : 0 < shards.val) (parts : Slice (Part shards)) (counted_ : ∀ p ∈ parts.val, Counted p)
    (small : (together parts.val).length < 2^32) (s : Std.Usize) (lt : s.val < shards.val) :
    Ends (in_shard parts s) fun c => c.val = before (shardOf shards.val) (together parts.val) s.val (together parts.val).length := by
  have all := rooms some_ s.val counted_
  have few := before_le (shardOf shards.val) (together parts.val) s.val (together parts.val).length
  unfold in_shard
  refine Ends.step (mid := fun it => it = ⟨parts,0⟩) ⟨_,rfl,rfl⟩ fun it start => ?_
  subst start
  unfold in_shard_loop
  refine Ends.loops (fun x : core.slice.iter.Iter (Part shards) × Std.U32 => ∃ k, k ≤ parts.val.length ∧ x.1 = ⟨parts,k⟩ ∧
    x.2.val + ((parts.val.drop k).map (room · s.val)).sum = (parts.val.map (room · s.val)).sum) (fun x => parts.val.length - x.1.i) ?_ ⟨0,Nat.zero_le _,rfl,by simp⟩
  rintro ⟨it,count⟩ ⟨k,within,rfl,sum⟩
  dsimp only at sum
  unfold in_shard_loop.body
  refine (element_returns _).step fun x next => ?_
  obtain ⟨keep,stop,go⟩ := next_element x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    rw [List.drop_of_length_le this] at sum
    refine Ends.ret ?_
    dsimp only
    rw [← all,← sum]
    simp
  | some p =>
    obtain ⟨at_,fwd⟩ := go p rfl
    dsimp only at at_ fwd keep ⊢
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨c,hc,vc⟩ := counted_ p (List.mem_of_getElem? at_) s.val lt
    refine (read_array (List.getElem?_eq_some_iff.mp hc).1).step fun i idx => ?_
    have idx := at_array i idx
    rw [hc] at idx
    cases idx
    have mine : room p s.val = c.val := by unfold room; rw [hc]; rfl
    rw [List.drop_eq_getElem_cons inside,eq,List.map_cons,List.sum_cons,mine] at sum
    obtain ⟨z,run,wraps,sum1⟩ := Straight.plus32 count c (by rw [all] at sum; scalar_tac)
    simp only [run,wraps,lift,bind_ok]
    exact Ends.ret ⟨⟨k+1,inside,by cases rest; simp_all,by dsimp only; rw [sum1]; omega⟩,by dsimp only; omega⟩

theorem part_offsets_sound {shards n : Std.Usize} (some_ : 0 < shards.val) (parts : Slice (Part shards)) (counted_ : ∀ p ∈ parts.val, Counted p)
    (small : (together parts.val).length < 2^32) (wide : n.val = shards.val + 1) :
    Ends (bucket_loop0 ⟨0#usize,shards⟩ parts (Array.repeat n 0#u32)) fun off =>
      ∀ s : Nat, s ≤ shards.val → ∃ o, off.val[s]? = some o ∧ o.val = below (shardOf shards.val) (together parts.val) (together parts.val).length s := by
  unfold bucket_loop0
  refine Ends.loops (fun x : core.ops.range.Range Std.Usize × Array Std.U32 n => x.1.end = shards ∧ x.1.start.val ≤ shards.val ∧
    ∀ s : Nat, s ≤ x.1.start.val → ∃ o, x.2.val[s]? = some o ∧ o.val = below (shardOf shards.val) (together parts.val) (together parts.val).length s)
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
  unfold bucket_loop0.body
  refine (range_returns _).step fun x next => ?_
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
    have size_ : off.val.length = n.val := off.property
    refine (read_array (List.getElem?_eq_some_iff.mp ho).1).step fun i one => Ends.step (in_shard_sound some_ parts counted_ small _ lt) fun i1 vc => ?_
    have one := at_array i one
    rw [ho] at one; cases one
    have most := below_all (shardOf shards.val) (together parts.val) (iter.start.val+1) _ (le_refl _)
    have added : below (shardOf shards.val) (together parts.val) (together parts.val).length (iter.start.val+1) = o.val + i1.val := by rw [vo,vc]; rfl
    obtain ⟨z,run,wraps,sum⟩ := Straight.plus32 o i1 (by scalar_tac)
    obtain ⟨z',run',wraps',sum'⟩ := Straight.plusSize iter.start 1#usize (by scalar_tac)
    simp only [run,wraps,run',wraps',lift,bind_ok]
    have sum' : z'.val = iter.start.val + 1 := sum'
    refine (write_array (by omega)).step fun a set_ => Ends.ret ?_
    obtain ⟨room_,seta⟩ := set_array a set_
    refine ⟨⟨ends'.trans ends,by dsimp only; omega,fun s le => ?_⟩,by dsimp only; omega⟩
    dsimp only at le ⊢
    rw [seta,List.getElem?_set,sum']
    by_cases eq : iter.start.val + 1 = s
    · subst eq
      exact ⟨z,by simp; simp at room_; omega,by rw [sum,added]⟩
    · rw [ite_eq_right eq]
      exact sums s (by omega)

/-- The lists of long fragments, one after another. -/
theorem joined_sound (lists : alloc.vec.Vec (alloc.vec.Vec LongFrag)) (few : (lists.val.flatMap (·.val)).length ≤ Std.Usize.max) :
    Ends (bucket_loop1 ⟨alloc.vec.Vec.deref lists,0⟩ (alloc.vec.Vec.new LongFrag)) fun r => r.val = lists.val.flatMap (·.val) := by
  have deref : (alloc.vec.Vec.deref lists).val = lists.val := by simp [alloc.vec.Vec.deref]
  unfold bucket_loop1
  refine Ends.loops (fun x : core.slice.iter.Iter (alloc.vec.Vec LongFrag) × alloc.vec.Vec LongFrag => ∃ k, x.1 = ⟨alloc.vec.Vec.deref lists,k⟩ ∧
    k ≤ lists.val.length ∧ x.2.val = (lists.val.take k).flatMap (·.val)) (fun x => lists.val.length - x.1.i) ?_ ⟨0,rfl,Nat.zero_le _,by simp⟩
  rintro ⟨it,long⟩ ⟨k,rfl,within,sofar⟩
  dsimp only at sofar
  unfold bucket_loop1.body
  refine (element_returns _).step fun x next => ?_
  obtain ⟨keep,stop,go⟩ := next_element x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    rw [deref] at this
    rw [List.take_of_length_le this] at sofar
    refine Ends.ret ?_
    exact sofar
  | some p =>
    obtain ⟨at_,fwd⟩ := go p rfl
    dsimp only at at_ fwd keep ⊢
    rw [deref] at at_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have more_ : (lists.val.take (k+1)).flatMap (·.val) = long.val ++ p.val := by
      rw [sofar,List.take_add_one,at_,List.flatMap_append]; simp
    have deref' : (alloc.vec.Vec.deref p).val = p.val := by simp [alloc.vec.Vec.deref]
    obtain ⟨long1,run,added⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec LongFrag.Insts.CoreCloneClone long (alloc.vec.Vec.deref p)
      (fun _ _ => rfl) (by
        rw [deref',← List.length_append,← more_]
        refine Nat.le_trans ?_ few
        conv => rhs; rw [← List.take_append_drop (k+1) lists.val]
        rw [List.flatMap_append,List.length_append]
        exact Nat.le_add_right _ _))
    refine Ends.step (mid := fun l => l.val = long.val ++ p.val) ⟨long1,run,by show long1.val = _; rw [added,deref']⟩ fun long1 added => ?_
    exact Ends.ret ⟨⟨k+1,by cases rest; simp_all,lt,by dsimp only; rw [show long1.val = _ from added,more_]⟩,by dsimp only; omega⟩

/-- The sort of a section that was scanned in parts describes its fragments in input order. -/
theorem parts_sound {shards : Std.Usize} (n : Std.Usize) (par : bald_par.Par) (storage : bald_input_storage.LinkStorage) (parts : Slice (Part shards))
    (some_ : 0 < shards.val) (most : shards.val ≤ 32) (wide : n.val = shards.val + 1) (counted_ : ∀ p ∈ parts.val, Counted p)
    (follows : Follows 0 parts.val) (small : (together parts.val).length < 2^32) (total : startOf (together parts.val) (together parts.val).length < 2^32) :
    Ends (bucket n par storage parts) fun sec => GoodScan sec (together parts.val) (shardOf shards.val) := by
  unfold bucket
  obtain ⟨m,run,wraps,sum⟩ := Straight.plusSize shards 1#usize (by scalar_tac)
  simp only [run,wraps,lift,bind_ok]
  refine Ends.step (mid := fun _ => True) ⟨(),Straight.holds _ ((UScalar.eq_equiv _ _).mpr (by rw [wide,sum]; rfl)),trivial⟩ fun _ _ => ?_
  refine Ends.step (part_offsets_sound some_ parts counted_ small wide) fun off sums => ?_
  obtain ⟨o,ho,vo⟩ := sums _ (le_refl _)
  refine (read_array (List.getElem?_eq_some_iff.mp ho).1).step fun count last => ?_
  have last := at_array count last
  rw [ho] at last
  cases last
  have every : below (shardOf shards.val) (together parts.val) (together parts.val).length shards.val = (together parts.val).length :=
    below_every (fun f _ => shard_small shards.val f some_)
  simp only [bald_input_storage.LinkStorage.slice_zeroed,bald_input_storage.LinkStorage.boxed,bald_input_storage.LinkStorage.copy_slice,bind_ok]
  have all : (UScalar.cast .Usize o).val = (together parts.val).length := by rw [small_size,vo,every]
  refine Ends.step (fill_all_sound some_ most par parts _ _ counted_ follows total (by simp [all]) (by simp [all])) fun r ⟨long,size,records,len,entries⟩ => ?_
  obtain ⟨lists,frags,order⟩ := r
  dsimp only at long size records len entries ⊢
  refine Ends.step (mid := fun it => it = ⟨alloc.vec.Vec.deref lists,0⟩) ⟨_,rfl,rfl⟩ fun it start => ?_
  subst start
  refine Ends.step (joined_sound lists (by
    have := congrArg List.length long
    rw [List.length_map] at this
    rw [this]
    have := longs_few (together parts.val) (together parts.val).length
    have := (UScalar.cast .Usize o).hBounds
    have := order.property
    omega)) fun joined joined_ => Ends.ret ?_
  refine ⟨len,by simpa [all] using size,small,total,fun f _ => (shard_small shards.val f some_).trans_le most,entries,?_,fun k f at_ => ?_,fun f _ => ?_,
    by rw [wide]; exact runs_of_below (by simpa [all] using size) sums⟩
  · dsimp only
    have : (alloc.vec.Vec.deref joined).val = joined.val := by simp [alloc.vec.Vec.deref]
    rw [this,joined_]
    exact long
  · obtain ⟨o,ho,vo⟩ := sums _ (Nat.le_of_lt (shard_small shards.val f some_))
    obtain ⟨r,start,here,made,at_start⟩ := records k f at_
    exact ⟨o,r,start,ho,by rw [vo]; exact here,made,at_start⟩
  · obtain ⟨o,ho,vo⟩ := sums _ (Nat.le_of_lt (shard_small shards.val f some_))
    obtain ⟨p,hp,vp⟩ := sums _ (Nat.succ_le_of_lt (shard_small shards.val f some_))
    exact ⟨o,p,ho,hp,by rw [vo,vp]; rfl⟩

#print axioms fill_all_sound
#print axioms parts_sound
end bald_layout_bin_merge_dedup
