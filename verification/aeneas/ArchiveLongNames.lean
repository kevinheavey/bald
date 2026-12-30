import ArchiveEntry

/-! **Names in the table of a GNU archive.** A header can lead to a line of the table, which ends with a slash and a newline. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open CoreLink.Archive (value ascii value_digits value_more)
open ArchiveFields ArchiveEntry
namespace ArchiveLongNames
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem first_kept {f : Nat → Option Std.Usize} {x : Std.Usize} : ∀ {n k m : Nat}, (∀ i, n ≤ i → i < n+k → f i = none) → f (n+k) = some x → k < m → ((List.range' n m).filterMap f).head? = some x := by
  intro n k
  induction k generalizing n with
  | zero =>
    intro m _ yes lt
    obtain ⟨m,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
    rw [List.range'_succ,List.filterMap_cons,show f n = some x from yes]; rfl
  | succ k ih =>
    intro m no yes lt
    obtain ⟨m,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
    rw [List.range'_succ,List.filterMap_cons,no n (Nat.le_refl _) (by omega)]
    exact ih (fun i a b => no i (by omega) (by omega)) (by rw [← yes]; congr 1; omega) (by omega)

theorem less_checked {a c : Std.Usize} (h : a - 1#usize = ok c) : c.val = a.val - 1 := by
  have total := UScalar.sub_equiv a 1#usize
  rw [h] at total
  simp at total
  omega

theorem less_wrapped {a c : Std.Usize} (h : lift (Std.Usize.wrapping_sub a 1#usize) = ok c) (le : 1 ≤ a.val) : c.val = a.val - 1 := by
  have high := a.hBounds
  rw [← same h,Std.Usize.wrapping_sub_val_eq]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  have size : UScalar.size UScalarTy.Usize = 2^UScalarTy.Usize.numBits := UScalar.size_def _
  rw [one,size,show a.val + (2^UScalarTy.Usize.numBits - 1) = (a.val - 1) + 2^UScalarTy.Usize.numBits by omega,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Bald ends a line before its slash. -/
theorem line_ok {e : Slice Std.U8} {o} (h : bald_ar.long_name_end 10#u8 e = ok o) {pre post : List Nat} (shape : nums e.val = pre ++ 47 :: 10 :: post) (plain : 10 ∉ pre) :
    ∃ n, o = some n ∧ n.val = pre.length := by
  have at_ (i : Nat) : (e.val[i]?).map (·.val) = (pre ++ 47 :: 10 :: post)[i]? := by rw [← shape]; simp [nums]
  have long : e.val.length = pre.length+2+post.length := by have := congrArg List.length shape; simp [nums] at this; omega
  have top := e.property
  -- The first newline.
  have head_ : ((List.range e.val.length).filterMap fun i => if e.val[i]? = some 10#u8 then some (⟨BitVec.ofNat _ i⟩ : Std.Usize) else none).head? = some ⟨BitVec.ofNat _ (pre.length+1)⟩ := by
    rw [List.range_eq_range']
    refine first_kept (k := pre.length+1) (fun i _ lt => ?_) ?_ (by omega)
    · refine ite_eq_right fun hit => ?_
      have a := at_ i
      rw [hit] at a
      rcases Nat.lt_or_ge i pre.length with less | ge
      · rw [List.getElem?_append_left less] at a
        exact plain (List.mem_of_getElem? a.symm)
      · rw [List.getElem?_append_right ge,show i-pre.length = 0 by omega] at a
        cases a
    · rw [Nat.zero_add]
      refine ite_eq_left ?_
      have a := at_ (pre.length+1)
      rw [List.getElem?_append_right (by omega),show pre.length+1-pre.length = 1 by omega] at a
      obtain ⟨x,x1,x2⟩ := Option.map_eq_some_iff.mp a
      rw [x1]; exact congrArg some (UScalar.eq_of_val_eq x2)
  have place : (⟨BitVec.ofNat _ (pre.length+1)⟩ : Std.Usize).val = pre.length+1 := by
    show (BitVec.ofNat _ _).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
                               omega)
  unfold bald_ar.long_name_end at h
  rcases tested h with ⟨no,_⟩ | ⟨_,h⟩
  · exact absurd no (by decide)
  peel h with m hm
  unfold memchr_1.memchr.memchr_iter at hm
  cases same hm
  replace h := bind_ok.mp h
  obtain ⟨⟨o1,rest⟩,hf,h⟩ := h
  generalize (⟨BitVec.ofNat _ (pre.length+1)⟩ : Std.Usize) = at_first at head_ place
  -- It has a slash in front, so it is the one.
  have o1_ : o1 = some at_first := by
    unfold core.iter.traits.iterator.Iterator.find.default at hf
    rw [loop.eq_1] at hf
    replace hf := bind_ok.mp hf
    obtain ⟨r,hb,hf⟩ := hf
    replace hb := bind_ok.mp hb
    obtain ⟨⟨x,l⟩,hn,hb⟩ := hb
    have hn := same hn
    rw [head_] at hn
    cases hn
    dsimp only at hb
    replace hb := bind_ok.mp hb
    obtain ⟨⟨yes,p⟩,hc,hb⟩ := hb
    have yes_ : yes = true := by
      unfold bald_ar.long_name_end.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2UsizeBool.call_mut at hc
      rcases tested hc with ⟨_,hc⟩ | ⟨no,_⟩
      · peel hc with i hi
        peel hc with b hx
        have i_ : i.val = pre.length := by
          have : i.val = at_first.val-1 := by
            first
              | exact less_checked hi
              | exact less_wrapped hi (by omega)
          omega
        have a := at_ pre.length
        rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at a
        obtain ⟨y,y1,y2⟩ := Option.map_eq_some_iff.mp a
        have b_ : b = y := by
          unfold Slice.index_usize at hx
          have : e[i]? = some y := by show e.val[i.val]? = _; rw [i_]; exact y1
          rw [this] at hx
          exact (same hx).symm
        have : b = 47#u8 := UScalar.eq_of_val_eq (by rw [b_]; exact y2)
        have hc := same hc
        cases hc
        simpa using this
      · exact absurd (show (0#usize : Std.Usize).val < at_first.val by rw [place]; simp) no
    subst yes_
    cases same hb
    cases same hf
    rfl
  subst o1_
  peel h with o2 hm
  unfold core.option.Option.map at hm
  dsimp only at hm
  peel hm with n hn
  cases same hm
  have n_ : n.val = at_first.val-1 := by
    unfold bald_ar.long_name_end.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once at hn
    first
      | exact less_checked hn
      | exact less_wrapped hn (by omega)
  exact ⟨n,(same h).symm,by omega⟩

/-- The name that a slash and digits lead to. -/
theorem long_ok {f l : Slice Std.U8} {o} (h : bald_ar.gnu_member_name f l = ok (some o)) (slash : (nums f.val)[0]? = some 47) {pre post : List Nat}
    (shape : (nums l.val).drop (value ((nums f.val).drop 1)) = pre ++ 47 :: 10 :: post) (plain : 10 ∉ pre) : nums o.val = pre := by
  unfold bald_ar.gnu_member_name at h
  peel h with r e1
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 1#usize [47#u8]).to_slice rfl] at e1
  have e1 := same e1
  have one : (Std.Array.make 1#usize [47#u8]).to_slice.length = 1 := by decide +kernel
  have mark : (Std.Array.make 1#usize [47#u8]).to_slice.val = [47#u8] := by decide +kernel
  rw [one,mark] at e1
  obtain ⟨b,t,shape'⟩ : ∃ b t, f.val = b::t := by
    cases e : f.val with
    | nil => rw [e] at slash; cases slash
    | cons b t => exact ⟨b,t,rfl⟩
  have b_ : b = 47#u8 := by
    rw [shape'] at slash
    exact UScalar.eq_of_val_eq (by simpa [nums] using slash)
  split at e1
  rotate_left
  · rename_i no; exact absurd (by rw [shape',b_]; rfl) no
  subst e1
  try dsimp only at h
  peel h with o1 e2
  pick h with v e3
  subst e3
  have t_ : (f.cutAt 1).2.val = t := by simp [Slice.cutAt,shape']
  have v_ : v.val = value ((nums f.val).drop 1) := by
    unfold bald_ar.leading_decimal at e2
    peel e2 with o2 e4
    cases o2 with
    | none => cases same e2
    | some vc =>
      obtain ⟨some_,fits,digits,number,stop⟩ := prefix_ok e4 _ _ rfl
      obtain rfl : vc.1 = v := by
        unfold core.option.Option.map at e2
        dsimp only at e2
        peel e2 with w hw
        have hw : vc.1 = w := by
          unfold bald_ar.leading_decimal.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsizeUsize.call_once at hw
          exact same hw
        exact hw.trans (Option.some.inj (same e2))
      rw [t_] at digits number stop
      rw [number,shape']
      show _ = value (nums t)
      have whole : nums t = nums (t.take vc.2.val) ++ nums (t.drop vc.2.val) := by rw [← List.map_append,List.take_append_drop]
      rw [whole,value_more fun c h => ?_]
      · have := value_digits (ws := []) digits (by intro c m; cases m)
        rw [List.append_nil] at this
        exact this.symm
      · refine stop c ?_
        rw [List.head?_eq_getElem?] at h
        simpa [nums,List.getElem?_drop] using h
  peel h with o3 e5
  peel h with cf1 go
  rcases tried.mp go with ⟨rest,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · cases same h
  try dsimp only at h
  have rest_ : rest.val = l.val.drop v.val := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get] at e5
    rcases tested e5 with ⟨_,e5⟩ | ⟨_,e5⟩
    · cases same e5; simp
    · cases same e5
  peel h with o4 e6
  have shape2 : nums rest.val = pre ++ 47 :: 10 :: post := by rw [rest_,v_,← shape,nums,List.map_drop]
  obtain ⟨n,rfl,n_⟩ := line_ok e6 shape2 plain
  peel h with stop e7
  have stop_ : stop = n := (same e7).symm
  subst stop_
  peel h with cut e8
  cases same h
  rw [upto_ok e8,nums,List.map_take]
  show (nums rest.val).take stop.val = pre
  rw [shape2,n_,List.take_left]
#print axioms line_ok
#print axioms long_ok

end ArchiveLongNames
