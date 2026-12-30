import DirectiveWords

/-! How far Bald's searches in a `.drectve` text go. -/
open Aeneas Aeneas.Std Result bald_coff_directives
namespace DirectiveRuns
set_option linter.unusedSimpArgs false
open DirectiveWords (blank)

/-- `n` is the place of the first such byte, or the end. -/
structure Stops (key : Std.U8 → Bool) (l : List Std.U8) (n : Nat) : Prop where
  le : n ≤ l.length
  before : ∀ b ∈ l.take n, key b = false
  at_ : ∀ b, (l.drop n).head? = some b → key b = true

theorem stops_find (key : Std.U8 → Bool) (l : List Std.U8) : Stops key l (l.findIdx key) := by
  refine ⟨List.findIdx_le_length,fun b mem => ?_,fun b h => ?_⟩
  · obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
    rw [List.length_take] at lt
    rw [List.getElem_take] at is
    have := List.not_of_lt_findIdx (p := key) (xs := l) (i := i) (by omega)
    rw [is] at this; simpa using this
  · rw [List.head?_drop] at h
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
    rw [← is]; exact List.findIdx_getElem (w := lt)

/-- Where a search in a slice ends. -/
theorem search {F : Type} (inst : core.ops.function.FnMut F Std.U8 Bool) (state : F) (key : Std.U8 → Bool) (pure : ∀ b, inst.call_mut state b = ok (key b,state))
    (t : Slice Std.U8) : ∃ o it, core.slice.iter.IteratorSliceIter.position inst ⟨t,0⟩ state = ok (o,it) ∧
      ((∃ k, o = some k ∧ Stops key t.val k.val ∧ k.val < t.val.length) ∨ o = none ∧ Stops key t.val t.val.length) := by
  have run := core.slice.iter.IteratorSliceIter.position_eq inst state key pure t
  have stops := stops_find key t.val
  by_cases h : t.val.findIdx key < t.val.length
  · rw [dite_eq_left h] at run
    exact ⟨_,_,run,.inl ⟨_,rfl,by simpa using stops,by simpa using h⟩⟩
  · rw [dite_eq_right h] at run
    have all : t.val.findIdx key = t.val.length := by have := stops.le; omega
    exact ⟨_,_,run,.inr ⟨rfl,by rw [all] at stops; exact stops⟩⟩

/-- A search that has found nothing at first goes on behind that. -/
theorem Stops.later {key : Std.U8 → Bool} {l : List Std.U8} {k n : Nat} (le : k ≤ l.length) (no : ∀ b ∈ l.take k, key b = false) (h : Stops key (l.drop k) n) : Stops key l (k+n) := by
  have len := h.le
  rw [List.length_drop] at len
  refine ⟨by omega,fun b mem => ?_,fun b is => h.at_ b (by rw [List.drop_drop]; exact is)⟩
  rw [List.take_add] at mem
  exact (List.mem_append.mp mem).elim (no b) (h.before b)

theorem min_exact (a b : Std.Usize) : (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  split <;> rename_i h <;> rw [UScalar.lt_equiv] at h <;> omega

def special (b : Std.U8) : Bool := blank b || b.val == 92 || b.val == 34

theorem separator_exact (byte : Std.U8) : separator byte = ok (blank byte) := by
  unfold separator blank
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i a b c d e
    have no : ∀ {k : Std.U8}, (byte = k → False) → byte.val ≠ k.val := fun h e => h (UScalar.eq_of_val_eq e)
    have a : byte.val ≠ 32 := no a
    have b : byte.val ≠ 9 := no b
    have c : byte.val ≠ 13 := no c
    have d : byte.val ≠ 10 := no d
    have e : byte.val ≠ 0 := no e
    simp [a,b,c,d,e]

/-- The table says of each byte whether it ends a plain run. -/
theorem table_exact : ∃ t, SPECIAL = ok t ∧ ∀ b : Std.U8, t.val[b.val]? = some (special b) := by
  have rounds : ∀ (n : Nat) (t : Std.Array Bool 256#usize) (i : Std.Usize), 256 - i.val = n → i.val ≤ 256 →
      (∀ b : Std.U8, b.val < i.val → t.val[b.val]? = some (special b)) → ∃ u, SPECIAL_loop t i = ok u ∧ ∀ b : Std.U8, u.val[b.val]? = some (special b) := by
    intro n
    induction n with
    | zero =>
      intro t i left le done_
      have out : ¬ i < 256#usize := by rw [UScalar.lt_equiv]; simp only [UScalar.ofNatCore_val_eq]; omega
      refine ⟨t,?_,fun b => done_ b (by scalar_tac)⟩
      unfold SPECIAL_loop
      exact LoopRounds.last (by simp only [SPECIAL_loop.body,out,ite_false])
    | succ n ih =>
      intro t i left le done_
      have lt : i.val < 256 := by omega
      have in_ : i < 256#usize := by rw [UScalar.lt_equiv]; simpa using lt
      have cv : (UScalar.cast .U8 i : Std.U8).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt lt
      have asks : ∀ k : Std.U8, i = (UScalar.cast .Usize k : Std.Usize) ↔ i.val = k.val := by
        intro k
        have kv : (UScalar.cast .Usize k : Std.Usize).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
        exact ⟨fun h => by rw [h,kv],fun h => UScalar.eq_of_val_eq (by rw [kv,h])⟩
      have flag : (if blank (UScalar.cast .U8 i) = true then ok true else do
          let i1 ← lift (UScalar.cast .Usize 92#u8 : Std.Usize)
          if i = i1 then ok true else let i2 ← lift (UScalar.cast .Usize 34#u8 : Std.Usize); ok (decide (i = i2))) = ok (special (UScalar.cast .U8 i)) := by
        simp only [lift,bind_ok,bind_tc_ok,asks,special,cv,UScalar.ofNatCore_val_eq]
        by_cases a : blank (UScalar.cast .U8 i) = true
        · simp [a]
        · by_cases b : i.val = 92 <;> simp [a,b,Bool.beq_eq_decide_eq]
      obtain ⟨u,put,uv⟩ := Straight.result (Array.update_spec t i (special (UScalar.cast .U8 i)) (by simpa using lt))
      obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
      simp only [UScalar.ofNatCore_val_eq] at jv
      obtain ⟨w,run,all⟩ := ih u j (by omega) (by omega) (fun b h => by
        rw [uv,Std.Array.set_val_eq]
        by_cases same : b.val = i.val
        · rw [same,List.getElem?_set_self (by simpa using lt),UScalar.eq_of_val_eq (cv.trans same.symm)]
        · rw [List.getElem?_set_ne (fun h => same h.symm)]; exact done_ b (by omega))
      refine ⟨w,?_,all⟩
      rw [← run]; unfold SPECIAL_loop
      refine LoopRounds.more ?_
      unfold SPECIAL_loop.body
      dsimp only
      rw [ite_eq_left in_]
      simp only [separator_exact,bind_tc_ok,lift,bind_ok] at flag ⊢
      rw [flag]
      simp only [bind_tc_ok,bind_ok,put,p1,p2]
  obtain ⟨u,run,all⟩ := rounds 256 (Array.repeat 256#usize false) 0#usize (by simp) (by simp) (fun b h => absurd h (by simp))
  exact ⟨u,by unfold SPECIAL; exact run,all⟩

theorem plain_exact (t : Slice Std.U8) : ∃ n, plain_len t = ok n ∧ Stops special t.val n.val := by
  obtain ⟨a,table,is⟩ := table_exact
  have pure : ∀ b, plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut () b = ok (special b,()) := by
    intro b
    unfold plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut
    have cast : (core.convert.num.FromUsizeU8.from b).val = b.val := by simp
    obtain ⟨v,read,vv⟩ := Straight.result (Array.index_usize_spec a (core.convert.num.FromUsizeU8.from b) (by scalar_tac))
    have := is b
    have same : v = special b := by
      rw [← cast] at this
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp this
      rw [vv]; exact e
    simp only [table,lift,bind_ok,bind_tc_ok,read,same]
  obtain ⟨u,cut,uv⟩ := Stub.tail t 0#usize (by simp)
  have u_is : u = t := (Slice.eq_iff u t).mpr (by rw [uv]; rfl)
  subst u_is
  clear uv
  have top := u.property
  obtain ⟨o,it,run,found⟩ := search plain_len.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () special pure u
  obtain ⟨z,m1,m2,mv⟩ := Straight.minusSize u.len 0#usize (by simp)
  have zv : z = u.len := UScalar.eq_of_val_eq (by simpa using mv)
  obtain ⟨v,is_v,stops⟩ : ∃ v, core.option.Option.unwrap_or o u.len = v ∧ Stops special u.val v.val := by
    rcases found with ⟨k,rfl,stops,_⟩ | ⟨rfl,stops⟩
    · exact ⟨k,rfl,stops⟩
    · exact ⟨u.len,rfl,by simpa using stops⟩
  have := stops.le
  obtain ⟨w,p1,p2,pv⟩ := Straight.plusSize 0#usize v (by simp only [UScalar.ofNatCore_val_eq]; omega)
  refine ⟨w,?_,by rw [pv]; simpa using stops⟩
  unfold plain_len
  simp only [core.slice.index.Slice.index,cut,core.slice.Slice.iter,run,lift,bind_ok,bind_tc_ok,uncurry_apply_pair,m1,m2,zv,is_v,p1,p2]

/-- The bytes that count inside quotation marks. -/
def marked (b : Std.U8) : Bool := b.val == 92 || b.val == 34

theorem backslashes_exact (t : Slice Std.U8) (at_ : Std.Usize) (le : at_.val ≤ t.val.length) :
    ∃ n, backslashes t at_ = ok n ∧ Stops (fun b => b.val != 92) (t.val.drop at_.val) n.val := by
  have rounds : ∀ (n : Nat) (i : Std.Usize), t.val.length - i.val = n → i.val ≤ t.val.length →
      ∃ e : Std.Usize, backslashes_loop t i = ok e ∧ i.val ≤ e.val ∧ Stops (fun b => b.val != 92) (t.val.drop i.val) (e.val-i.val) := by
    intro n
    induction n with
    | zero =>
      intro i left le
      have out : ¬ i < t.len := by rw [UScalar.lt_equiv]; simp; omega
      refine ⟨i,?_,le_refl _,?_⟩
      · unfold backslashes_loop
        exact LoopRounds.last (by simp only [backslashes_loop.body,out,ite_false])
      · rw [List.drop_eq_nil_of_le (by omega)]; exact ⟨by simp,by simp,by simp⟩
    | succ n ih =>
      intro i left le
      have lt : i.val < t.val.length := by omega
      have in_ : i < t.len := by rw [UScalar.lt_equiv]; simpa using lt
      obtain ⟨b,read,is⟩ := Straight.result (Slice.index_usize_spec t i lt)
      have cons : t.val.drop i.val = b :: t.val.drop (i.val+1) := by rw [is]; exact List.drop_eq_getElem_cons lt
      by_cases s : b = 92#u8
      · obtain ⟨j,p1,p2,jv⟩ := Straight.plusSize i 1#usize (by have := t.property; simp only [UScalar.ofNatCore_val_eq]; omega)
        simp only [UScalar.ofNatCore_val_eq] at jv
        obtain ⟨e,run,ge,stops⟩ := ih j (by omega) (by omega)
        refine ⟨e,?_,by omega,?_⟩
        · rw [← run]; unfold backslashes_loop
          exact LoopRounds.more (by simp only [backslashes_loop.body,in_,ite_true,read,s,lift,p1,p2,bind_ok,bind_tc_ok])
        · have := Stops.later (key := fun b => b.val != 92) (l := t.val.drop i.val) (k := 1) (n := e.val-j.val) (by rw [cons]; simp) (by rw [cons,s]; simp) (by rw [List.drop_drop,← jv]; exact stops)
          rwa [show 1+(e.val-j.val) = e.val-i.val by omega] at this
      · refine ⟨i,?_,le_refl _,?_⟩
        · unfold backslashes_loop
          exact LoopRounds.last (by simp only [backslashes_loop.body,in_,ite_true,read,s,ite_false,bind_ok,bind_tc_ok])
        · rw [Nat.sub_self,cons]
          exact ⟨by simp,by simp,fun x h => by
            have : x = b := by simpa using h.symm
            subst this
            simpa using fun h => s (UScalar.eq_of_val_eq h)⟩
  obtain ⟨e,run,ge,stops⟩ := rounds _ at_ rfl le
  obtain ⟨n,m1,m2,nv⟩ := Straight.minusSize e at_ ge
  exact ⟨n,by simp only [backslashes,run,bind_ok,bind_tc_ok,m1,m2],by rw [nv]; exact stops⟩

/-- A run inside quotation marks has a byte and goes to the next that counts. -/
theorem quoted_exact (t : Slice Std.U8) (some_ : t.val ≠ []) (first : ∀ b, t.val.head? = some b → marked b = false) :
    ∃ n, quoted_run t = ok n ∧ 0 < n.val ∧ Stops marked t.val n.val := by
  have pure : ∀ b, quoted_run.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut () b = ok (marked b,()) := by
    intro byte
    unfold quoted_run.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool.call_mut marked
    split
    · rfl
    · rfl
    · rename_i a b
      have a : byte.val ≠ 92 := fun e => a (UScalar.eq_of_val_eq e)
      have b : byte.val ≠ 34 := fun e => b (UScalar.eq_of_val_eq e)
      simp [a,b]
  have pos : 0 < t.val.length := List.length_pos_iff.mpr some_
  have top := t.property
  have one : ∀ b ∈ t.val.take 1, marked b = false := by
    intro b mem
    cases h : t.val with
    | nil => exact absurd h some_
    | cons x l => rw [h] at mem first; simp only [List.take_succ_cons,List.take_zero,List.mem_singleton] at mem; subst mem; exact first _ rfl
  have pv := min_exact t.len 16#usize
  generalize pe : core.cmp.impls.OrdUsize.min t.len 16#usize = p at pv
  simp only [Slice.len_val,Slice.length,UScalar.ofNatCore_val_eq] at pv
  obtain ⟨s,cut,sv⟩ := Stub.middle t 1#usize p (by simp only [UScalar.ofNatCore_val_eq]; omega) (by omega)
  simp only [UScalar.ofNatCore_val_eq] at sv
  obtain ⟨o,it,run,found⟩ := search quoted_run.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () marked pure s
  have slen : s.val.length = p.val-1 := by rw [sv,List.length_take,List.length_drop]; omega
  have inside : ∀ k, k ≤ p.val-1 → s.val.take k = (t.val.drop 1).take k := fun k le => by rw [sv,List.take_take]; congr 1; omega
  unfold quoted_run
  simp only [pe,lift,bind_ok,bind_tc_ok,core.slice.index.Slice.index,cut,core.slice.Slice.iter,run,uncurry_apply_pair]
  rcases found with ⟨k,rfl,stops,lt⟩ | ⟨rfl,stops⟩
  · obtain ⟨w,p1,p2,wv⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at wv
    refine ⟨w,by simp only [p1,p2],by omega,?_⟩
    rw [wv,Nat.add_comm]
    refine Stops.later (by omega) one ⟨by rw [List.length_drop]; omega,fun b mem => stops.before b (by rw [inside _ (by omega)]; exact mem),fun b h => stops.at_ b ?_⟩
    rw [sv,List.head?_drop,List.getElem?_take_of_lt (by omega),← List.head?_drop]; exact h
  · have none_ : ∀ b ∈ t.val.take p.val, marked b = false := by
      intro b mem
      rw [show p.val = 1+(p.val-1) by omega,List.take_add] at mem
      refine (List.mem_append.mp mem).elim (one b) fun mem => stops.before b ?_
      rw [slen,inside _ (le_refl _)]; exact mem
    by_cases all : p = t.len
    · have pl : p.val = t.val.length := by rw [all]; simp
      refine ⟨p,by simp only [all,ite_true],by omega,⟨by omega,none_,fun b h => ?_⟩⟩
      rw [List.drop_eq_nil_of_le (by omega)] at h; simp at h
    · obtain ⟨r,cut',rv⟩ := Stub.tail t p (by omega)
      have rest := stops_find marked r.val
      have rlen : r.val.length = t.val.length-p.val := by rw [rv,List.length_drop]
      obtain ⟨z,m1,m2,mv⟩ := Straight.minusSize t.len p (by simp only [Slice.len_val,Slice.length]; omega)
      simp only [Slice.len_val,Slice.length] at mv
      obtain ⟨o,search_,v,is_v,stops'⟩ : ∃ o, memchr_1.memchr.memchr2 92#u8 34#u8 r = ok o ∧ ∃ v, core.option.Option.unwrap_or o z = v ∧ Stops marked r.val v.val := by
        have key : (fun b : Std.U8 => b == 92#u8 || b == 34#u8) = marked := by
          funext b
          have : ∀ k : Std.U8, (b == k) = (b.val == k.val) := fun k => by
            rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; exact ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩
          simp only [this]; rfl
        unfold memchr_1.memchr.memchr2
        simp only [key]
        by_cases h : r.val.findIdx marked < r.val.length
        · rw [dite_eq_left h]; exact ⟨_,rfl,_,rfl,by simpa using rest⟩
        · rw [dite_eq_right h]
          have all : r.val.findIdx marked = z.val := by have := rest.le; omega
          exact ⟨_,rfl,_,rfl,by rw [all] at rest; exact rest⟩
      have := stops'.le
      obtain ⟨w,p1,p2,wv⟩ := Straight.plusSize p v (by omega)
      refine ⟨w,by simp only [all,ite_false,cut',search_,is_v,m1,m2,p1,p2,bind_ok,bind_tc_ok],by omega,?_⟩
      rw [wv]; exact Stops.later (by omega) none_ (by rw [← rv]; exact stops')

#print axioms separator_exact
#print axioms table_exact
#print axioms backslashes_exact

end DirectiveRuns
