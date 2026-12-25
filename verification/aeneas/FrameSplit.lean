import FrameWrittenRun
import ParLaws
import LoopEnds
import FrameCount

/-! `cut` of `bald-output-eh-record` gives each thread some records in a row and room for their bytes. What the threads leave there
comes back to its place in the section. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
open bald_output_eh_record bald_output_eh_record.runs
open FrameWriteRun (spans)
namespace FrameSplit
variable {σ : Type} [Foreign σ] [Calls σ]

theorem fits_drop {size : Nat} : ∀ (n : Nat) {ps : FrameRuns.Spans}, FrameRuns.Fits size 0 ps → FrameRuns.Fits size 0 (ps.drop n)
  | 0, _, h => h
  | _+1, [], h => h
  | n+1, _ :: _, h => fits_drop n (FrameWriteRun.lower (Nat.zero_le _) h.2.2)

theorem fits_take {size : Nat} : ∀ (n : Nat) {at_ : Nat} {ps : FrameRuns.Spans}, FrameRuns.Fits size at_ ps → FrameRuns.Fits size at_ (ps.take n)
  | 0, _, _, h => h.bound
  | _+1, _, [], h => h
  | n+1, _, _ :: _, h => ⟨h.1,h.2.1,fits_take n h.2.2⟩

/-- Byte `k` stays, or becomes zero. -/
def Kept (old new : List Std.U8) (k : Nat) : Prop := new[k]? = old[k]? ∨ new[k]? = some 0#u8

/-- A run has room for exactly its records, in the section `o`. -/
structure Room (o : List Std.U8) (r : Run) : Prop where
  fits : FrameRuns.Fits o.length 0 (spans r.frags)
  own : r.bytes.val = (o.drop r.start.val).take r.bytes.val.length
  inside : ∀ f ∈ r.frags.val, r.start.val ≤ f.out_off.val ∧ f.out_off.val+f.len.val ≤ r.start.val+r.bytes.val.length
  short : r.start.val+r.bytes.val.length ≤ o.length

/-- The runs `v` have as many bytes as `runs`. -/
def Same (runs v : List Run) : Prop := v.map (·.bytes.val.length) = runs.map (·.bytes.val.length)

theorem Same.length {runs v : List Run} (h : Same runs v) : v.length = runs.length := by simpa using congrArg List.length h

/-- `out` has the bytes of `v`, each where the run of `runs` starts. -/
def Joined (runs v : List Run) (out : List Std.U8) : Prop :=
  ∀ (k : Nat) r r', runs[k]? = some r → v[k]? = some r' → (out.drop r.start.val).take r.bytes.val.length = r'.bytes.val

/-- Byte `k` belongs to no run. -/
def Between (runs : List Run) (k : Nat) : Prop := ∀ r ∈ runs, ¬(r.start.val ≤ k ∧ k < r.start.val+r.bytes.val.length)

/-- How the borrows end: `s` goes to `at_`, and the bytes of each run to its start. -/
def Ends_ (o : List Std.U8) (at_ : Nat) (runs : List Run) (back : Slice Std.U8 → alloc.vec.Vec Run → Slice Std.U8 × alloc.vec.Vec Run) : Prop :=
  ∀ s v, at_+s.val.length = o.length → Same runs v.val →
    (back s v).1.val.length = o.length ∧ Joined runs v.val (back s v).1.val ∧ (back s v).1.val.drop at_ = s.val ∧
      ∀ k < at_, Between runs k → Kept o (back s v).1.val k

/-- One more run `r` after a gap. -/
theorem Ends_.next {o : List Std.U8} {at_ : Nat} {runs : List Run} {back : Slice Std.U8 → alloc.vec.Vec Run → Slice Std.U8 × alloc.vec.Vec Run}
    (h : Ends_ o at_ runs back) (r : Run) (gap : List Std.U8) (start : r.start.val = at_+gap.length)
    (keeps : ∀ k < gap.length, Kept (o.drop at_) gap k)
    {back' : Slice Std.U8 → alloc.vec.Vec Run → Slice Std.U8 × alloc.vec.Vec Run}
    (is : ∀ s v (r' : Run) (v1 : alloc.vec.Vec Run), v.val = v1.val ++ [r'] → r'.bytes.val.length = r.bytes.val.length →
      r.start.val+r.bytes.val.length+s.val.length = o.length → ∃ t, t.val = gap ++ r'.bytes.val ++ s.val ∧ back' s v = back t v1) :
    Ends_ o (r.start.val+r.bytes.val.length) (runs ++ [r]) back' := by
  intro s v len same
  have some_ : v.val ≠ [] := fun e => by have := same.length; simp [e] at this
  obtain ⟨v1,r',split⟩ : ∃ v1 : List Run, ∃ r', v.val = v1 ++ [r'] := ⟨_,_,(List.dropLast_append_getLast some_).symm⟩
  have few : v1.length ≤ Std.Usize.max := by have := v.property; rw [split] at this; simp at this; omega
  unfold Same at same
  rw [split,List.map_append,List.map_append] at same
  obtain ⟨before,last⟩ := List.append_inj' same rfl
  have last : r'.bytes.val.length = r.bytes.val.length := by simpa using last
  obtain ⟨t,isT,run⟩ := is s v r' (.from v1 few) (by rw [split,alloc.vec.Vec.from_val]) last len
  obtain ⟨size_,joined,rest,quiet⟩ := h t (.from v1 few) (by rw [isT]; simp; omega) (by rw [alloc.vec.Vec.from_val]; exact before)
  rw [run]
  rw [alloc.vec.Vec.from_val] at joined
  have there : (back t (.from v1 few)).1.val.drop r.start.val = r'.bytes.val ++ s.val := by
    rw [start,← List.drop_drop,rest,isT,List.append_assoc,List.drop_left]
  have count : v1.length = runs.length := by simpa using congrArg List.length before
  refine ⟨size_,fun k a b ha hb => ?_,?_,fun k lt free => ?_⟩
  rotate_left 2
  · rcases Nat.lt_or_ge k at_ with less | ge
    · exact quiet k less fun q m => free q (List.mem_append_left _ m)
    have := free r (by simp)
    have here : (back t (.from v1 few)).1.val[k]? = gap[k-at_]? := by
      have := congrArg (·[k-at_]?) rest
      simp only [List.getElem?_drop,isT,List.append_assoc] at this
      rw [show at_+(k-at_) = k by omega,List.getElem?_append_left (by omega)] at this
      exact this
    have := keeps (k-at_) (by omega)
    unfold Kept at this ⊢
    rw [here]
    rwa [List.getElem?_drop,show at_+(k-at_) = k by omega] at this
  · rcases Nat.lt_or_ge k runs.length with lt | ge
    · rw [List.getElem?_append_left lt] at ha
      rw [split,List.getElem?_append_left (by omega)] at hb
      exact joined k a b ha hb
    · have bound := (List.getElem?_eq_some_iff.mp ha).1
      obtain rfl : k = runs.length := by simp at bound; omega
      rw [List.getElem?_append_right (Nat.le_refl _)] at ha
      rw [split,← count,List.getElem?_append_right (Nat.le_refl _)] at hb
      simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at ha hb
      subst ha hb
      rw [there,← last,List.take_left]
  · rw [← List.drop_drop,there,← last,List.drop_left]

/-- The records of `Written` are where the plan says. Bald rewrites none of them. -/
def Plain (e : bald_layout_script_types.EhFrames) (frags : List bald_layout_script_types.Frag) : Prop :=
  ∀ f ∈ frags, bald_layout_script_types.EhFrames.output_len e f = ok (core.convert.num.FromU64U32.from f.len)

/-- This translation has its own copy of the trait. -/
abbrev records : _root_.bald_eh_frame_runs.Records (Written true) :=
  ⟨Written.Insts.Bald_eh_frame_runsRecords.count,Written.Insts.Bald_eh_frame_runsRecords.span⟩

theorem same_run (r : Written true) (first limit : Std.Usize) : bald_output_eh_record.bald_eh_frame_runs.run (Written.Insts.Bald_eh_frame_runsRecords true) r first limit =
    (do let x ← _root_.bald_eh_frame_runs.run records r first limit; ok ⟨x.last,x.start,x.end⟩) := by
  unfold bald_output_eh_record.bald_eh_frame_runs.run _root_.bald_eh_frame_runs.run
  simp only [Aeneas.Std.bind_assoc]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_,_⟩ => ?_)))))
  simp only [uncurry_apply_pair,Aeneas.Std.bind_assoc]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_,_⟩ => ?_))
  simp only [uncurry_apply_pair,Aeneas.Std.bind_assoc]
  exact congrArg _ (funext fun _ => by rw [Aeneas.Std.bind_ok])

theorem same_order (r : Written true) (size : Std.U64) : bald_output_eh_record.bald_eh_frame_runs.in_order (Written.Insts.Bald_eh_frame_runsRecords true) r size =
    _root_.bald_eh_frame_runs.in_order records r size := rfl

theorem lists {e : bald_layout_script_types.EhFrames} {frags : Slice bald_layout_script_types.Frag} (plain : Plain e frags.val) :
    FrameRuns.Lists records ({ eh := e, frags } : Written true) (spans frags) := by
  refine ⟨⟨_,rfl,by simp [spans]⟩,fun i p h => ?_⟩
  simp only [spans,List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨f,g,rfl⟩ := h
  simp only [Written.Insts.Bald_eh_frame_runsRecords.span,FrameRender.index_ g rfl,bind_ok,lift,ite_true,
    plain f (List.mem_of_getElem? g)]

theorem clear_gap_exact (s : Slice Std.U8) : ∃ s', bald_output_compare.scratch.clear_gap s = ok s' ∧ s'.val.length = s.val.length ∧
    ∀ k < s.val.length, Kept s.val s'.val k := by
  obtain ⟨z,run,is⟩ := FrameWriteRun.clear_exact s
  exact ⟨z,run,by rw [is]; simp,fun k lt => .inr (by rw [is]; simp [lt])⟩

theorem cut_at {T : Type} (s : Slice T) (n : Std.Usize) (h : n.val ≤ s.val.length) :
    ∃ a b back, core.slice.Slice.split_at_mut s n = ok ((a,b),back) ∧ a.val = s.val.take n.val ∧ b.val = s.val.drop n.val ∧
      ∀ a' b' : Slice T, a'.val.length = n.val → b'.val.length = s.val.length-n.val → (back (a',b')).val = a'.val ++ b'.val := by
  have le : n ≤ s.length := by simp only [Slice.length]; scalar_tac
  unfold core.slice.Slice.split_at_mut
  rw [dite_eq_left le]
  refine ⟨_,_,_,rfl,by simp,by simp,fun a' b' ha hb => ?_⟩
  simp only [List.splitAt_eq]
  rw [dite_eq_left ⟨by simp only [Slice.length,ha,List.length_take]; omega,by simp only [Slice.length,hb,List.length_drop]⟩,Slice.from_val]

theorem part {T : Type} (s : Slice T) (a b : Std.Usize) (order : a.val ≤ b.val) (room : b.val ≤ s.val.length) :
    ∃ w, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s {start := a, «end» := b} = ok w ∧
      w.val = (s.val.drop a.val).take (b.val-a.val) := by
  obtain ⟨w,run,is⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec {start := a, «end» := b} s order room)
  exact ⟨w,run,by simpa [List.slice,List.take_drop] using is.1⟩

/-- Where the loop stands. -/
structure Inv (frags : Slice bald_layout_script_types.Frag) (o : List Std.U8)
    (x : (Slice Std.U8 → alloc.vec.Vec Run → Slice Std.U8 × alloc.vec.Vec Run) × Slice Std.U8 × alloc.vec.Vec Run × Std.Usize × Std.Usize) : Prop where
  left : x.2.2.2.1.val+x.2.1.val.length = o.length
  rest : x.2.1.val = o.drop x.2.2.2.1.val
  some_ : x.2.2.2.2.val ≤ frags.val.length
  few : x.2.2.1.val.length ≤ x.2.2.2.2.val
  rooms : ∀ r ∈ x.2.2.1.val, Room o r
  all : x.2.2.1.val.flatMap (·.frags.val) = frags.val.take x.2.2.2.2.val
  after_ : ∀ (i : Nat) f, x.2.2.2.2.val ≤ i → frags.val[i]? = some f → x.2.2.2.1.val ≤ f.out_off.val
  ends : Ends_ o x.2.2.2.1.val x.2.2.1.val x.1

theorem loop_exact {e : bald_layout_script_types.EhFrames} {frags : Slice bald_layout_script_types.Frag} (plain : Plain e frags.val) (preserve : Bool)
    (out : Slice Std.U8) (fits : FrameRuns.Fits out.val.length 0 (spans frags)) :
    Ends (cut_loop ({ eh := e, frags } : Written true) (fun s v => (s,v)) out preserve (alloc.vec.Vec.new Run) 0#usize 0#usize) fun r =>
      (∀ q ∈ r.2.1.val, Room out.val q) ∧ r.2.1.val.flatMap (·.frags.val) = frags.val ∧
      ∀ s v, s.val.length = r.1.val.length → Same r.2.1.val v.val → (r.2.2 s v).1.val.length = out.val.length ∧ Joined r.2.1.val v.val (r.2.2 s v).1.val ∧
        ((∀ k < s.val.length, Kept r.1.val s.val k) → ∀ k < out.val.length, Between r.2.1.val k → Kept out.val (r.2.2 s v).1.val k) := by
  have small := out.property
  have many := frags.property
  unfold cut_loop
  refine Ends.loops (Inv frags out.val) (fun x => frags.val.length-x.2.2.2.2.val) ?_ ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩
  · rintro ⟨back,rest,runs,base,first⟩ inv
    obtain ⟨left,isRest,some_,few,rooms,all,after_,ends⟩ := inv
    simp only at left isRest some_ few rooms all after_ ends ⊢
    unfold cut_loop.body
    simp only [show (first < Slice.len frags) = (first.val < frags.val.length) from by simp [Slice.len]]
    split
    case isFalse no =>
      have e : first.val = frags.val.length := by omega
      refine Ends.ret ⟨rooms,by rw [all,e,List.take_length],fun s v len same => ?_⟩
      have := ends s v (by simp only at len; omega) same
      refine ⟨this.1,this.2.1,fun keeps k lt free => ?_⟩
      rcases Nat.lt_or_ge k base.val with less | ge
      · exact this.2.2.2 k less free
      have here := congrArg (·[k-base.val]?) this.2.2.1
      simp only [List.getElem?_drop,show base.val+(k-base.val) = k by omega] at here
      have := keeps (k-base.val) (by simp only at len; omega)
      unfold Kept at this ⊢
      rw [here]
      simpa only [isRest,List.getElem?_drop,show base.val+(k-base.val) = k by omega] using this
    case isTrue more =>
    have lenS : (spans frags).length = frags.val.length := by simp [spans]
    have runLit : RUN.val = 4096 := by simp [RUN]
    obtain ⟨r,run,last,⟨p,at0,isStart⟩,_,order,inSize,inside,beyond⟩ :=
      FrameRuns.run_exact (lists plain) out.val.length fits first RUN (by omega) (by omega)
    rw [lenS] at last
    simp only [same_run,run,bind_ok,lift]
    have cast (x : Std.U64) (h : x.val ≤ Std.Usize.max) : (UScalar.cast .Usize x).val = x.val := by
      rw [UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h ?_)
      have e : UScalarTy.Usize.numBits = Std.Usize.numBits := by simp [Std.Usize.numBits]
      have : 0 < 2^Std.Usize.numBits := Nat.two_pow_pos _
      rw [e]; simp only [Std.Usize.max]; omega
    have cs := cast r.start (by omega)
    have ce := cast r.end (by omega)
    generalize UScalar.cast .Usize r.start = start at cs ⊢
    generalize UScalar.cast .Usize r.end = stop at ce ⊢
    -- The first record of the run starts at or after `base`.
    obtain ⟨f0,g0,rfl⟩ : ∃ f, frags.val[first.val]? = some f ∧ p = (f.out_off,core.convert.num.FromU64U32.from f.len) := by
      simp only [spans,List.getElem?_map,Option.map_eq_some_iff] at at0
      obtain ⟨f,g,h⟩ := at0; exact ⟨f,g,h.symm⟩
    have low : base.val ≤ start.val := by have := after_ _ _ (Nat.le_refl _) g0; rw [cs,isStart]; exact this
    obtain ⟨d,sub,wrap,isD⟩ := Straight.minusSize start base low
    obtain ⟨d2,sub2,wrap2,isD2⟩ := Straight.minusSize stop start (by omega)
    -- A record of the run, and of the rest.
    have span_ (i : Nat) f (h : frags.val[i]? = some f) : (spans frags)[i]? = some (f.out_off,core.convert.num.FromU64U32.from f.len) := by
      simp [spans,h]
    have wide_ (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
    obtain ⟨gap,tail,backG,runG,isGap,isTail,putG⟩ := cut_at rest d (by omega)
    obtain ⟨gap1,clear,lenGap,keepsGap⟩ : ∃ g, (if preserve = true then bald_output_compare.scratch.clear_gap gap else ok gap) = ok g ∧ g.val.length = gap.val.length ∧ ∀ k < gap.val.length, Kept gap.val g.val k := by
      split
      · exact clear_gap_exact gap
      · exact ⟨_,rfl,rfl,fun _ _ => .inl rfl⟩
    have lenTail : tail.val.length = rest.val.length-d.val := by rw [isTail,List.length_drop]
    obtain ⟨bytes,tail1,backB,runB,isBytes,isTail1,putB⟩ := cut_at tail d2 (by omega)
    obtain ⟨own,index,isOwn⟩ := part frags first r.last (by omega) (by omega)
    obtain ⟨runs1,push,isRuns⟩ := FrameCount.push runs ({ frags := own, start, bytes } : Run) (by omega)
    have lenBytes : bytes.val.length = d2.val := by rw [isBytes,List.length_take]; omega
    have lenTail1 : tail1.val.length = tail.val.length-d2.val := by rw [isTail1,List.length_drop]
    have lenGap1 : gap1.val.length = d.val := by rw [lenGap,isGap,List.length_take]; omega
    -- Without overflow checks the translation wraps.
    have all_ := And.intro (And.intro sub wrap) (And.intro sub2 wrap2)
    simp only [all_,runG,clear,runB,index,alloc.vec.Vec.push_borrowed,push,bind_ok,uncurry_apply_pair]
    have stops : start.val+bytes.val.length = stop.val := by omega
    refine Ends.ret ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> dsimp only
    · omega
    · rw [isTail1,isTail,isRest,List.drop_drop,List.drop_drop]; congr 1; omega
    · omega
    · rw [isRuns,List.length_append,List.length_singleton]; omega
    · intro q mem
      rw [isRuns,List.mem_append,List.mem_singleton] at mem
      rcases mem with old | rfl
      · exact rooms q old
      · refine ⟨?_,?_,fun f m => ?_,by simp only; omega⟩
        rotate_left
        · simp only
          rw [lenBytes,isBytes,isTail,isRest,List.drop_drop]; congr 2; omega
        rotate_right
        · have : spans own = ((spans frags).drop first.val).take (r.last.val-first.val) := by
            simp only [spans,isOwn,List.map_take,List.map_drop]
          rw [this]; exact fits_take _ (fits_drop _ fits)
        · simp only at m ⊢
          rw [isOwn] at m
          obtain ⟨j,hj⟩ := List.getElem?_of_mem m
          rw [List.getElem?_take] at hj
          split at hj
          · rw [List.getElem?_drop] at hj
            have := inside _ _ (Nat.le_add_right _ _) (by omega) (span_ _ f hj)
            simp only [wide_] at this
            omega
          · cases hj
    · rw [isRuns,List.flatMap_append,all]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,isOwn]
      rw [← List.take_add,show first.val+(r.last.val-first.val) = r.last.val by omega]
    · intro i f ge h
      have := beyond i _ ge (span_ i f h)
      simp only at this; omega
    · rw [isRuns,← stops]
      refine ends.next ({ frags := own, start, bytes } : Run) gap1.val (by simp only; omega) (fun k lt => by
        have := keepsGap k (by omega)
        unfold Kept at this ⊢
        rwa [isGap,isRest,List.getElem?_take_of_lt (by omega)] at this) fun s v r' v1 split_ same len => ?_
      simp only at same len
      have lenAll := congrArg List.length split_
      have last_ : v.val.getLast?.getD ({ frags := own, start, bytes } : Run) = r' := by rw [split_]; simp
      have front : v.shorter v.val.dropLast (by simp) = v1 := by
        apply alloc.vec.Vec.ext; simp [alloc.vec.Vec.shorter,split_]
      have b1 := putB r'.bytes s (by omega) (by omega)
      have b2 := putG gap1 (backB (r'.bytes,s)) lenGap1 (by rw [b1,List.length_append]; omega)
      refine ⟨backG (gap1,backB (r'.bytes,s)),by rw [b2,b1,List.append_assoc],?_⟩
      simp only [last_,front]
    · omega
  · intro s v len same
    have : v.val = [] := by simpa [Same] using same
    exact ⟨by simpa using len,fun k r r' h => by simp at h,by simp,fun k lt => by simp at lt⟩

/-- **Threads get runs that have all records in order, each with exactly its bytes**, and what they leave there is what the section gets. -/
theorem cut_exact {e : bald_layout_script_types.EhFrames} {frags : Slice bald_layout_script_types.Frag} (plain : Plain e frags.val) (disjoint preserve : Bool)
    (out : Slice Std.U8) (fits : FrameRuns.Fits out.val.length 0 (spans frags)) :
    Ends (cut ({ eh := e, frags } : Written true) out disjoint preserve) fun r =>
      (∀ q ∈ r.1.val, Room out.val q) ∧ r.1.val.flatMap (·.frags.val) = frags.val ∧
      ∀ v, Same r.1.val v.val → (r.2 v).val.length = out.val.length ∧ Joined r.1.val v.val (r.2 v).val ∧
        ∀ k < out.val.length, Between r.1.val k → Kept out.val (r.2 v).val k := by
  have whole : Ends (do
      let (runs,back) ← alloc.vec.Vec.push_borrowed (alloc.vec.Vec.new Run) ({ frags, start := 0#usize, bytes := out } : Run)
      ok (runs,fun v => (back v).2.bytes)) fun r => (∀ q ∈ r.1.val, Room out.val q) ∧ r.1.val.flatMap (·.frags.val) = frags.val ∧
        ∀ v, Same r.1.val v.val → (r.2 v).val.length = out.val.length ∧ Joined r.1.val v.val (r.2 v).val ∧
          ∀ k < out.val.length, Between r.1.val k → Kept out.val (r.2 v).val k := by
    obtain ⟨runs,push,is⟩ := FrameCount.push (alloc.vec.Vec.new Run) ({ frags, start := 0#usize, bytes := out } : Run) (by simp; scalar_tac)
    simp only [alloc.vec.Vec.push_borrowed,push,bind_ok,uncurry_apply_pair]
    have is : runs.val = [{ frags, start := 0#usize, bytes := out }] := by simpa using is
    refine Ends.ret ⟨fun q m => ?_,by simp [is],fun v same => ?_⟩
    · obtain rfl : q = { frags, start := 0#usize, bytes := out } := by simpa [is] using m
      refine ⟨fits,by simp,fun f mem => ?_,by simp⟩
      obtain ⟨j,hj⟩ := List.getElem?_of_mem mem
      have := fits.member j (f.out_off,core.convert.num.FromU64U32.from f.len) (by simp only at hj; simp [spans,hj])
      have wide_ (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
      simp only [wide_] at this
      have zero : (0#usize : Std.Usize).val = 0 := by simp
      simp only [zero]
      omega
    · obtain ⟨r,isV⟩ := List.length_eq_one_iff.mp (show v.val.length = 1 by have := same.length; simpa [is] using this)
      have size : r.bytes.val.length = out.val.length := by simpa [Same,is,isV] using same
      simp only [isV,List.getLast?_singleton,Option.getD_some]
      refine ⟨size,fun k a b ha hb => ?_,fun k lt free => absurd ⟨by simp,by simpa using lt⟩ (free { frags, start := 0#usize, bytes := out } (by simp [is]))⟩
      have k0 : k = 0 := by have := (List.getElem?_eq_some_iff.mp ha).1; simp [is] at this; omega
      subst k0
      rw [is] at ha
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha hb
      subst ha hb
      simp [← size]
  unfold cut
  dsimp only
  split
  · split
    · exact whole
    · obtain ⟨⟨rest,runs,back⟩,run,rooms,all,back_⟩ := loop_exact plain preserve out fits
      simp only at rooms all back_
      simp only [run,bind_ok,uncurry_apply_pair]
      split
      · obtain ⟨rest2,clear,len,keeps⟩ := clear_gap_exact rest
        simp only [clear,bind_ok]
        exact Ends.ret ⟨rooms,all,fun v same => by
          obtain ⟨a,b,d⟩ := back_ rest2 v len same
          exact ⟨a,b,d fun k lt => keeps k (by omega)⟩⟩
      · exact Ends.ret ⟨rooms,all,fun v same => by
          obtain ⟨a,b,d⟩ := back_ rest v rfl same
          exact ⟨a,b,d fun _ _ => .inl rfl⟩⟩
  · exact whole

#print axioms loop_exact
#print axioms cut_exact
end FrameSplit
