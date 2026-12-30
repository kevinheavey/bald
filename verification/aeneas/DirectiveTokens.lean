import DirectiveRuns

/-! One word of a `.drectve` text, as Bald reads it. -/
open Aeneas Aeneas.Std Result bald_coff_directives
open DirectiveWords (blank word scan)
open DirectiveRuns
namespace DirectiveTokens
set_option linter.unusedSimpArgs false

private theorem get_exact (t : Slice Std.U8) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) t i = ok (t.val[i.val]?) := by
  simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]

private theorem eq_exact (o : Option Std.U8) (k : Std.U8) : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some k) = ok (decide (o = some k)) := by
  cases o <;> simp [core.option.PartialEqOption.eq]

private theorem resized (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (k : Nat) (h : n.val = v.val.length+k) :
    ∃ w, alloc.vec.Vec.resize core.clone.CloneU8 v n 92#u8 = ok w ∧ w.val = v.val ++ List.replicate k 92#u8 := by
  obtain ⟨w,run,wv⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n 92#u8 rfl)
  refine ⟨w,run,?_⟩
  rw [wv,h]
  simp [List.resize]

private theorem extended (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length+s.val.length ≤ Usize.max) :
    ∃ w, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w ∧ w.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) room)

/-- The backslashes that Bald counts, and what follows. -/
private theorem slashes_cut {l : List Std.U8} {n : Nat} (h : Stops (fun b => b.val != 92) l n) :
    l = List.replicate n 92#u8 ++ l.drop n ∧ (l.drop n).head? ≠ some 92#u8 := by
  constructor
  · conv => lhs; rw [← List.take_append_drop n l]
    congr 1
    refine List.eq_replicate_iff.mpr ⟨by rw [List.length_take]; exact Nat.min_eq_left h.le,fun b mem => ?_⟩
    have := h.before b mem
    exact UScalar.eq_of_val_eq (by simpa using this)
  · intro is; have := h.at_ _ is; simp at this

private theorem some_slash {l : List Std.U8} {n : Nat} {r : List Std.U8} (h : Stops (fun b => b.val != 92) (92#u8 :: r) n) (_ : l = 92#u8 :: r) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · have := h.at_ 92#u8 rfl; simp at this
  · exact pos

/-- A step whose result is known, whatever matcher states it. -/
private theorem through {α β : Type} {m : Result α} {a : α} {f : α → Result β} {y : Result β} (is : m = ok a) (h : f a = y) : (m >>= f) = y := by
  rw [is,bind_tc_ok]; exact h

/-- Bald between quotation marks. -/
theorem quoted_token (t : Slice Std.U8) : ∀ (n : Nat) (i : Std.Usize) (out : alloc.vec.Vec Std.U8), t.val.length - i.val = n → i.val ≤ t.val.length → out.val.length ≤ i.val →
    ∃ e o, quoted_loop t i out = ok (e,o) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧ o.val.length ≤ e.val ∧
      ∀ d, scan true (word out.val) d (t.val.drop i.val) = scan false (word o.val) d (t.val.drop e.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i out left le small
  have top := t.property
  by_cases more : i.val < t.val.length
  · have in_ : i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    obtain ⟨b,read,is⟩ := Straight.result (Slice.index_usize_spec t i more)
    have cons : t.val.drop i.val = b :: t.val.drop (i.val+1) := by rw [is]; exact List.drop_eq_getElem_cons more
    -- A round that goes on.
    have goes : ∀ (j : Std.Usize) (w : alloc.vec.Vec Std.U8), quoted_loop.body t i out = ok (.cont (j,w)) → i.val < j.val → j.val ≤ t.val.length → w.val.length ≤ j.val →
        (∀ d, scan true (word out.val) d (t.val.drop i.val) = scan true (word w.val) d (t.val.drop j.val)) →
        ∃ e o, quoted_loop t i out = ok (e,o) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧ o.val.length ≤ e.val ∧
          ∀ d, scan true (word out.val) d (t.val.drop i.val) = scan false (word o.val) d (t.val.drop e.val) := by
      intro j w round lt le' small' same
      obtain ⟨e,o,run,a,b,c,all⟩ := ih (t.val.length-j.val) (by omega) j w rfl le' small'
      refine ⟨e,o,?_,by omega,b,c,fun d => (same d).trans (all d)⟩
      rw [← run]; unfold quoted_loop; exact LoopRounds.more round
    by_cases s : b = 92#u8
    · subst s
      obtain ⟨r,count,stops⟩ := backslashes_exact t i le
      have pos := some_slash (by rw [← cons]; exact stops) cons
      obtain ⟨cut,other⟩ := slashes_cut stops
      have rl := stops.le
      rw [List.length_drop] at rl
      rw [List.drop_drop] at cut other
      obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i r (by omega)
      by_cases m : t.val[j.val]? = some 34#u8
      · obtain ⟨jlt,jis⟩ := List.getElem?_eq_some_iff.mp m
        have rest : t.val.drop j.val = 34#u8 :: t.val.drop (j.val+1) := by rw [← jis]; exact List.drop_eq_getElem_cons jlt
        rw [← jv,rest] at cut
        obtain ⟨h,q1,hv⟩ := UScalar.div_spec r (y := 2#usize) (by simp)
        obtain ⟨m',q2,mv⟩ := Straight.result (UScalar.rem_spec r (y := 2#usize) (by simp))
        simp only [UScalar.ofNatCore_val_eq] at hv mv
        obtain ⟨k,k1,k2,kv⟩ := Straight.plusSize out.len h (by simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length]; omega)
        simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at kv
        obtain ⟨w,grow,wv⟩ := resized out k h.val kv
        have wl : w.val.length = out.val.length+h.val := by rw [wv]; simp
        by_cases odd : r.val%2 = 1
        · have one : m' = 1#usize := UScalar.eq_of_val_eq (by rw [mv,odd]; rfl)
          obtain ⟨w',push,wv'⟩ := Straight.result (alloc.vec.Vec.push_spec w 34#u8 (by omega))
          obtain ⟨j',j1,j2,jv'⟩ := Straight.plusSize j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
          simp only [UScalar.ofNatCore_val_eq] at jv'
          refine goes j' w' ?_ (by omega) (by omega) (by rw [wv',List.length_append,wl]; simp only [List.length_singleton]; omega) fun d => ?_
          · simp only [quoted_loop.body,in_,ite_true,read,count,lift,p1,p2,get_exact,eq_exact,m,decide_true,q1,q2,one,k1,k2,grow,push,j1,j2,bind_ok,bind_tc_ok]
          · rw [cut,DirectiveWords.scan_marked,ite_eq_left odd,← hv,← wv,← wv',jv']
        · have one : m' ≠ 1#usize := fun e => odd (by rw [← mv,e]; rfl)
          refine goes j w ?_ (by omega) (by omega) (by omega) fun d => ?_
          · simp only [quoted_loop.body,in_,ite_true,read,count,lift,p1,p2,get_exact,eq_exact,m,decide_true,q1,q2,one,ite_false,k1,k2,grow,bind_ok,bind_tc_ok]
          · rw [cut,DirectiveWords.scan_marked,ite_eq_right odd,← hv,← wv,rest]
      · obtain ⟨p,part,pv⟩ := Stub.middle t i j (by omega) (by omega)
        have ps : p.val = List.replicate r.val 92#u8 := by
          rw [pv,cut,show j.val-i.val = r.val by omega]; simp
        obtain ⟨w,grow,wv⟩ := extended out p (by rw [ps,List.length_replicate]; omega)
        refine goes j w ?_ (by omega) (by omega) (by rw [wv,List.length_append,ps,List.length_replicate]; omega) fun d => ?_
        · simp only [quoted_loop.body,in_,ite_true,read,count,lift,p1,p2,get_exact,eq_exact,m,decide_false,Bool.false_eq_true,ite_false,core.slice.index.Slice.index,part,grow,bind_ok,bind_tc_ok]
        · rw [cut,DirectiveWords.scan_slashes _ _ _ _ _ other (by rw [List.head?_drop,← jv]; exact m),← ps,← wv,jv]
    · by_cases q : b = 34#u8
      · subst q
        obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        simp only [UScalar.ofNatCore_val_eq] at jv
        by_cases m : t.val[j.val]? = some 34#u8
        · obtain ⟨jlt,jis⟩ := List.getElem?_eq_some_iff.mp m
          have rest : t.val.drop j.val = 34#u8 :: t.val.drop (j.val+1) := by rw [← jis]; exact List.drop_eq_getElem_cons jlt
          obtain ⟨w,push,wv⟩ := Straight.result (alloc.vec.Vec.push_spec out 34#u8 (by omega))
          obtain ⟨j',j1,j2,jv'⟩ := Straight.plusSize i 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
          simp only [UScalar.ofNatCore_val_eq] at jv'
          refine goes j' w ?_ (by omega) (by omega) (by rw [wv,List.length_append]; simp only [List.length_singleton]; omega) fun d => ?_
          · simp only [quoted_loop.body,in_,ite_true,read,s,ite_false,lift,p1,p2,get_exact,eq_exact,m,decide_true,push,j1,j2,bind_ok,bind_tc_ok]
          · rw [cons,← jv,rest,DirectiveWords.scan_twice,← wv,jv']; congr 2; omega
        · refine ⟨j,out,?_,by omega,by omega,by omega,fun d => ?_⟩
          · unfold quoted_loop
            exact LoopRounds.last (by simp only [quoted_loop.body,in_,ite_true,read,s,ite_false,lift,p1,p2,get_exact,eq_exact,m,decide_false,Bool.false_eq_true,bind_ok,bind_tc_ok])
          · rw [cons,DirectiveWords.scan_close _ _ _ (by rw [List.head?_drop,← jv]; exact m),jv]
      · obtain ⟨u,tail,uv⟩ := Stub.tail t i le
        have plain : marked b = false := by
          have a : b.val ≠ 92 := fun e => s (UScalar.eq_of_val_eq e)
          have c : b.val ≠ 34 := fun e => q (UScalar.eq_of_val_eq e)
          simp [marked,a,c]
        obtain ⟨r,run,pos,stops⟩ := quoted_exact u (by rw [uv,cons]; simp) (fun x h => by rw [uv,cons] at h; cases h; exact plain)
        have rl := stops.le
        rw [uv,List.length_drop] at rl
        obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i r (by omega)
        obtain ⟨p,part,pv⟩ := Stub.middle t i j (by omega) (by omega)
        have ps : p.val = u.val.take r.val := by rw [pv,uv]; congr 1; omega
        have pl : p.val.length = r.val := by rw [ps,List.length_take,uv,List.length_drop]; omega
        obtain ⟨w,grow,wv⟩ : ∃ w, (if p.len = 1#usize then (do let a ← Slice.index_usize p 0#usize; alloc.vec.Vec.push out a)
            else if p.len = 2#usize then (do
              let a ← Slice.index_usize p 0#usize; let b ← Slice.index_usize p 1#usize
              let s1 ← lift (Array.to_slice (Array.make 2#usize [a,b]))
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1)
            else if p.len = 3#usize then (do
              let a ← Slice.index_usize p 0#usize; let b ← Slice.index_usize p 1#usize; let c ← Slice.index_usize p 2#usize
              let s1 ← lift (Array.to_slice (Array.make 3#usize [a,b,c]))
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1)
            else alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out p) = ok w ∧ w.val = out.val ++ p.val := by
          have len : ∀ k : Std.Usize, p.len = k ↔ p.val.length = k.val := fun k => ⟨fun h => by rw [← h]; simp,fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
          simp only [len,UScalar.ofNatCore_val_eq]
          have item : ∀ (k : Std.Usize) (lt : k.val < p.val.length), Slice.index_usize p k = ok p.val[k.val] := fun k lt => by
            obtain ⟨x,run,is⟩ := Straight.result (Slice.index_usize_spec p k lt); rw [run,is]
          split
          · rename_i l1
            obtain ⟨x,px⟩ := List.length_eq_one_iff.mp l1
            obtain ⟨w,push,wv⟩ := Straight.result (alloc.vec.Vec.push_spec out x (by omega))
            rw [item 0#usize (by rw [l1]; simp)]
            simp only [px,bind_ok,bind_tc_ok]
            exact ⟨w,push,wv⟩
          · split
            · rename_i _ l2
              obtain ⟨x,y,pxy⟩ := List.length_eq_two.mp l2
              rw [item 0#usize (by rw [l2]; simp),item 1#usize (by rw [l2]; simp)]
              obtain ⟨w,push,wv⟩ := extended out (Array.to_slice (Array.make 2#usize [x,y])) (by simp; omega)
              simp only [pxy,bind_ok,bind_tc_ok,lift]
              exact ⟨w,push,by rw [wv]; simp⟩
            · split
              · rename_i _ _ l3
                obtain ⟨x,y,z,pxyz⟩ := List.length_eq_three.mp l3
                rw [item 0#usize (by rw [l3]; simp),item 1#usize (by rw [l3]; simp),item 2#usize (by rw [l3]; simp)]
                obtain ⟨w,push,wv⟩ := extended out (Array.to_slice (Array.make 3#usize [x,y,z])) (by simp; omega)
                simp only [pxyz,bind_ok,bind_tc_ok,lift]
                exact ⟨w,push,by rw [wv]; simp⟩
              · exact extended out p (by omega)
        refine goes j w ?_ (by omega) (by omega) (by rw [wv,List.length_append]; omega) fun d => ?_
        · simp only [quoted_loop.body,in_,ite_true,read,s,q,ite_false,core.slice.index.Slice.index,tail,run,lift,p1,p2,part,bind_ok,bind_tc_ok]
          simp only [lift,bind_ok,bind_tc_ok] at grow
          simp only [grow,bind_ok]
        · have split_ : t.val.drop i.val = p.val ++ t.val.drop j.val := by
            rw [ps,uv,jv,← List.drop_drop]; exact (List.take_append_drop _ _).symm
          rw [split_,DirectiveWords.scan_plain p.val (fun x mem => by
            have := stops.before x (by rw [← ps]; exact mem)
            simp only [marked,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at this
            exact ⟨this.1,this.2,by simp⟩),← wv]
  · have out_ : ¬ i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    refine ⟨i,out,?_,le_refl _,le,small,fun d => ?_⟩
    · unfold quoted_loop; exact LoopRounds.last (by simp only [quoted_loop.body,out_,ite_false])
    · rw [List.drop_eq_nil_of_le (by omega)]; exact DirectiveWords.scan_unclosed _ _

/-- The word so far. Bald copies nothing until marks are left out. -/
private def so_far (t : Slice Std.U8) (start : Std.Usize) (out : Option (alloc.vec.Vec Std.U8)) (i : Nat) : List Std.U8 :=
  match out with
  | none => (t.val.drop start.val).take (i-start.val)
  | some v => v.val

private theorem so_far_more (t : Slice Std.U8) (start : Std.Usize) (i r : Nat) (le : start.val ≤ i) : so_far t start none (i+r) = so_far t start none i ++ (t.val.drop i).take r := by
  simp only [so_far]
  rw [show i+r-start.val = (i-start.val)+r by omega,List.take_add,List.drop_drop,show start.val+(i-start.val) = i by omega]

/-- Add bytes of the text to the word, if it is a copy. -/
private theorem adds (t : Slice Std.U8) (start i j : Std.Usize) (out : Option (alloc.vec.Vec Std.U8)) (le : start.val ≤ i.val) (order : i.val ≤ j.val) (fits : j.val ≤ t.val.length)
    (small : (so_far t start out i.val).length ≤ i.val) :
    ∃ out', (match out with
      | none => ok none
      | some v => do
        let s ← core.slice.index.SliceIndexRangeUsizeSlice.index {start := i, «end» := j} t
        let w ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s
        ok (some w)) = ok out' ∧ so_far t start out' j.val = so_far t start out i.val ++ (t.val.drop i.val).take (j.val-i.val) := by
  have top := t.property
  cases out with
  | none => exact ⟨none,rfl,by rw [← so_far_more _ _ _ _ le]; congr 1; omega⟩
  | some v =>
    obtain ⟨p,part,pv⟩ := Stub.middle t i j order fits
    obtain ⟨w,grow,wv⟩ := extended v p (by rw [pv,List.length_take,List.length_drop]; simp only [so_far] at small; omega)
    exact ⟨some w,by simp only [part,grow,bind_ok,bind_tc_ok],by simp only [so_far]; rw [wv,pv]⟩

/-- The copy that marks make necessary. -/
private theorem copies {F : Type} (inst : core.ops.function.FnOnce F Unit (alloc.vec.Vec Std.U8)) (f : F) (t : Slice Std.U8) (start i : Std.Usize) (out : Option (alloc.vec.Vec Std.U8)) (le : start.val ≤ i.val) (fits : i.val ≤ t.val.length)
    (makes : inst.call_once f () = (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) t {start, «end» := i}
      alloc.slice.Slice.to_vec core.clone.CloneU8 s)) :
    ∃ v, core.option.Option.get_or_insert_with inst out f = ok (v,some) ∧ v.val = so_far t start out i.val := by
  unfold core.option.Option.get_or_insert_with
  cases out with
  | none =>
    obtain ⟨p,part,pv⟩ := Stub.middle t start i le fits
    obtain ⟨v,made,vv⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 p (fun _ _ => rfl))
    refine ⟨v,by simp only [makes,core.slice.index.Slice.index,part,made,bind_ok,bind_tc_ok],?_⟩
    simp only [so_far]; rw [← pv,vv]; rfl
  | some v => exact ⟨v,rfl,rfl⟩

private theorem token_rounds (t : Slice Std.U8) (start : Std.Usize) : ∀ (n : Nat) (out : Option (alloc.vec.Vec Std.U8)) (i : Std.Usize), t.val.length - i.val = n → start.val ≤ i.val → i.val ≤ t.val.length →
    (so_far t start out i.val).length ≤ i.val →
    ∃ out' e, token_loop t start out i = ok (out',e) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧ (∀ b, (t.val.drop e.val).head? = some b → blank b = true) ∧
      ∀ d, scan false (word (so_far t start out i.val)) d (t.val.drop i.val) = scan false (word (so_far t start out' e.val)) d (t.val.drop e.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro out i left from_ le small
  have top := t.property
  by_cases more : i.val < t.val.length
  · have in_ : i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    obtain ⟨u,tail,uv⟩ := Stub.tail t i le
    obtain ⟨r,run,stops⟩ := plain_exact u
    have rl := stops.le
    rw [uv,List.length_drop] at rl
    obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i r (by omega)
    obtain ⟨mid,add,mids⟩ := adds t start i j out from_ (by omega) (by omega) small
    rw [show j.val-i.val = r.val by omega] at mids
    have midl : (so_far t start mid j.val).length ≤ j.val := by rw [mids,List.length_append,List.length_take]; omega
    have first : ∀ d, scan false (word (so_far t start out i.val)) d (t.val.drop i.val) = scan false (word (so_far t start mid j.val)) d (t.val.drop j.val) := by
      intro d
      conv => lhs; rw [← List.take_append_drop r.val (t.val.drop i.val)]
      rw [DirectiveWords.scan_plain _ (fun x mem => by
        have := stops.before x (by rw [uv]; exact mem)
        simp only [special,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at this
        exact ⟨this.1.2,this.2,fun _ => this.1.1⟩),← mids,List.drop_drop,← jv]
    have body : token_loop.body t start out i = (if j = t.len then ok (.done (mid,j)) else token_loop.body t start out i) := by
      split
      · rename_i all
        simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
        refine through add ?_
        simp only [all,ite_true,bind_ok,bind_tc_ok]
      · rfl
    have goes : ∀ (w : Option (alloc.vec.Vec Std.U8)) (k : Std.Usize), token_loop.body t start out i = ok (.cont (w,k)) → j.val < k.val → k.val ≤ t.val.length → (so_far t start w k.val).length ≤ k.val →
        (∀ d, scan false (word (so_far t start mid j.val)) d (t.val.drop j.val) = scan false (word (so_far t start w k.val)) d (t.val.drop k.val)) →
        ∃ out' e, token_loop t start out i = ok (out',e) ∧ i.val ≤ e.val ∧ e.val ≤ t.val.length ∧ (∀ b, (t.val.drop e.val).head? = some b → blank b = true) ∧
          ∀ d, scan false (word (so_far t start out i.val)) d (t.val.drop i.val) = scan false (word (so_far t start out' e.val)) d (t.val.drop e.val) := by
      intro w k round lt le' small' same
      obtain ⟨o,e,run,a,b,c,all⟩ := ih (t.val.length-k.val) (by omega) w k rfl (by omega) le' small'
      refine ⟨o,e,?_,by omega,b,c,fun d => (first d).trans ((same d).trans (all d))⟩
      rw [← run]; unfold token_loop; exact LoopRounds.more round
    by_cases all : j = t.len
    · have jl : j.val = t.val.length := by rw [all]; simp
      refine ⟨mid,j,?_,by omega,by omega,fun b h => ?_,first⟩
      · unfold token_loop
        exact LoopRounds.last (by rw [ite_eq_left all] at body; exact body)
      · rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
    · have jlt : j.val < t.val.length := by
        have : j.val ≠ t.val.length := fun h => all (UScalar.eq_of_val_eq (by simpa using h))
        omega
      obtain ⟨b,read,is⟩ := Straight.result (Slice.index_usize_spec t j jlt)
      have cons : t.val.drop j.val = b :: t.val.drop (j.val+1) := by rw [is]; exact List.drop_eq_getElem_cons jlt
      have mark : special b = true := stops.at_ b (by rw [uv,List.drop_drop,← jv,cons,List.head?_cons])
      -- What a round does after the plain bytes.
      have after : token_loop.body t start out i = (do
          let c ← separator b
          if c then ok (.done (mid,j)) else (token_loop.body t start out i)) ∨ blank b = false := by
        cases bl : blank b with
        | false => exact .inr rfl
        | true =>
          left
          rw [separator_exact,bl]
          simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
          refine through add ?_
          simp only [all,ite_false,read,separator_exact,bl,ite_true,bind_ok,bind_tc_ok]
      cases bl : blank b with
      | true =>
        refine ⟨mid,j,?_,by omega,by omega,fun x h => ?_,first⟩
        · unfold token_loop
          refine LoopRounds.last ?_
          rcases after with h | h
          · rw [separator_exact,bl] at h; simp only [bind_ok,ite_true] at h; exact h
          · rw [bl] at h; exact absurd h (by decide)
        · rw [cons] at h; cases h; exact bl
      | false =>
        clear after
        by_cases s : b = 92#u8
        · subst s
          obtain ⟨r',count,stops'⟩ := backslashes_exact t j (by omega)
          have pos := some_slash (by rw [← cons]; exact stops') cons
          obtain ⟨cut,other⟩ := slashes_cut stops'
          have rl' := stops'.le
          rw [List.length_drop] at rl'
          rw [List.drop_drop] at cut other
          obtain ⟨k,k1,k2,kv⟩ := Straight.plusSize j r' (by omega)
          by_cases m : t.val[k.val]? = some 34#u8
          · obtain ⟨klt,kis⟩ := List.getElem?_eq_some_iff.mp m
            have rest : t.val.drop k.val = 34#u8 :: t.val.drop (k.val+1) := by rw [← kis]; exact List.drop_eq_getElem_cons klt
            rw [← kv,rest] at cut
            obtain ⟨v,copy,vv⟩ := copies token.closure.Insts.CoreOpsFunctionFnOnceTupleVecU8 (t,start,j) t start j mid (by omega) (by omega) rfl
            obtain ⟨h,q1,hv⟩ := UScalar.div_spec r' (y := 2#usize) (by simp)
            obtain ⟨m',q2,mv⟩ := Straight.result (UScalar.rem_spec r' (y := 2#usize) (by simp))
            simp only [UScalar.ofNatCore_val_eq] at hv mv
            have vl : v.val.length ≤ j.val := by rw [vv]; exact midl
            obtain ⟨z,z1,z2,zv⟩ := Straight.plusSize v.len h (by simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length]; omega)
            simp only [alloc.vec.Vec.len_val,alloc.vec.Vec.length] at zv
            obtain ⟨w,grow,wv⟩ := resized v z h.val zv
            have wl : w.val.length = v.val.length+h.val := by rw [wv]; simp
            by_cases odd : r'.val%2 = 1
            · have one : m' = 1#usize := UScalar.eq_of_val_eq (by rw [mv,odd]; rfl)
              obtain ⟨w',push,wv'⟩ := Straight.result (alloc.vec.Vec.push_spec w 34#u8 (by omega))
              obtain ⟨k',j1,j2,kv'⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
              simp only [UScalar.ofNatCore_val_eq] at kv'
              refine goes (some w') k' ?_ (by omega) (by omega) (by show w'.val.length ≤ _; rw [wv',List.length_append,wl]; simp only [List.length_singleton]; omega) fun d => ?_
              · simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
                refine through add ?_
                simp only [all,ite_false,read,separator_exact,bl,Bool.false_eq_true,ite_true,count,k1,k2,get_exact,eq_exact,m,decide_true,copy,uncurry_apply_pair,q1,q2,one,z1,z2,grow,push,j1,j2,bind_ok,bind_tc_ok]
              · rw [cut,DirectiveWords.scan_marked,ite_eq_left odd,← hv,← vv,← wv,← wv',kv']; rfl
            · have one : m' ≠ 1#usize := fun e => odd (by rw [← mv,e]; rfl)
              refine goes (some w) k ?_ (by omega) (by omega) (by show w.val.length ≤ _; omega) fun d => ?_
              · simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
                refine through add ?_
                simp only [all,ite_false,read,separator_exact,bl,Bool.false_eq_true,ite_true,count,k1,k2,get_exact,eq_exact,m,decide_true,copy,uncurry_apply_pair,q1,q2,one,z1,z2,grow,bind_ok,bind_tc_ok]
              · rw [cut,DirectiveWords.scan_marked,ite_eq_right odd,← hv,← vv,← wv,rest]; rfl
          · obtain ⟨w,add',ws⟩ := adds t start j k mid (by omega) (by omega) (by omega) midl
            have slash : (t.val.drop j.val).take (k.val-j.val) = List.replicate r'.val 92#u8 := by
              rw [cut,show k.val-j.val = r'.val by omega]; simp
            rw [slash] at ws
            refine goes w k ?_ (by omega) (by omega) (by rw [ws,List.length_append,List.length_replicate]; omega) fun d => ?_
            · simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
              refine through add ?_
              simp only [all,ite_false,read,separator_exact,bl,Bool.false_eq_true,ite_true,count,k1,k2,get_exact,eq_exact,m,decide_false,bind_ok,bind_tc_ok]
              exact through add' rfl
            · rw [cut,DirectiveWords.scan_slashes _ _ _ _ _ other (by rw [List.head?_drop,← kv]; exact m),← ws,kv]
        · have q : b = 34#u8 := by
            have a : b.val ≠ 92 := fun e => s (UScalar.eq_of_val_eq e)
            simp only [special,bl,Bool.false_or,Bool.or_eq_true,beq_iff_eq,a,false_or] at mark
            exact UScalar.eq_of_val_eq mark
          subst q
          obtain ⟨v,copy,vv⟩ := copies token.closure_1.Insts.CoreOpsFunctionFnOnceTupleVecU8 (t,start,j) t start j mid (by omega) (by omega) rfl
          have vl : v.val.length ≤ j.val := by rw [vv]; exact midl
          obtain ⟨k,k1,k2,kv⟩ := Straight.plusSize j 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
          simp only [UScalar.ofNatCore_val_eq] at kv
          obtain ⟨e,o,inner,a,c,ol,same⟩ := quoted_token t _ k v rfl (by omega) (by omega)
          refine goes (some o) e ?_ (by omega) c ol fun d => ?_
          · simp only [token_loop.body,in_,ite_true,core.slice.index.Slice.index,tail,run,lift,p1,p2,bind_ok,bind_tc_ok]
            refine through add ?_
            simp only [all,ite_false,read,separator_exact,bl,Bool.false_eq_true,s,ite_true,copy,uncurry_apply_pair,k1,k2,quoted,inner,bind_ok,bind_tc_ok]
          · rw [cons,DirectiveWords.scan_open,← vv,← kv]; exact same d
  · have out_ : ¬ i < t.len := by rw [UScalar.lt_equiv]; simpa using more
    refine ⟨out,i,?_,le_refl _,le,fun b h => ?_,fun d => rfl⟩
    · unfold token_loop; exact LoopRounds.last (by simp only [token_loop.body,out_,ite_false])
    · rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h

/-- What a word is, whether or not Bald copied it. -/
def held (c : alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)) : List Std.U8 :=
  match c with
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- One word: Bald and the Lean linker end it at the same byte, with the same text. -/
theorem token_exact (t : Slice Std.U8) (start : Std.Usize) (b : Std.U8) (l : List Std.U8) (here : t.val.drop start.val = b :: l) (no : blank b = false) :
    ∃ e c, token t start = ok (e,c) ∧ start.val < e.val ∧ e.val ≤ t.val.length ∧
      ∀ d, scan false none d (t.val.drop start.val) = scan false none (DirectiveWords.text (held c) :: d) (t.val.drop e.val) := by
  have lt : start.val < t.val.length := by
    by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at here; simp at here
  obtain ⟨out,e,run,a,c,ends,same⟩ := token_rounds t start _ none start rfl (le_refl _) (by omega) (by simp [so_far])
  have moved : start.val < e.val := by
    rcases Nat.lt_or_eq_of_le a with h | h
    · exact h
    · have := ends b (by rw [← h,here]; rfl); rw [no] at this; simp at this
  have whole : ∀ d, scan false none d (t.val.drop start.val) = scan false none (DirectiveWords.text (so_far t start out e.val) :: d) (t.val.drop e.val) := by
    intro d
    rw [← DirectiveWords.scan_ends _ _ _ ends,← same d,here,DirectiveWords.scan_starts _ _ _ no]
    simp [so_far]
  unfold token
  simp only [run,bind_ok,bind_tc_ok,uncurry_apply_pair]
  cases out with
  | none =>
    obtain ⟨p,part,pv⟩ := Stub.middle t start e (by omega) c
    refine ⟨e,.Borrowed p,by simp only [core.slice.index.Slice.index,part,bind_ok,bind_tc_ok],moved,c,fun d => ?_⟩
    rw [whole d]; simp only [so_far,held,pv]
  | some v => exact ⟨e,.Owned v,rfl,moved,c,whole⟩

#print axioms quoted_token
#print axioms token_exact

end DirectiveTokens
