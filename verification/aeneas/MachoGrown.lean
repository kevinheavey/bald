import MachoSpans
import EachMut

/-! What `bald-macho-layout` does to sections before it gives them addresses: they keep their atoms, and only become larger and more aligned. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open LoopInverse (step got rounds)
open EachMut (put next_mut drop_set)
open MachoGroups (bytes)
namespace MachoGrown
set_option linter.unusedSimpArgs false

/-- **A section that has only grown.** Constants of `__DATA` can move to `__DATA_CONST`. -/
structure Grown (s t : bald_macho_core.OutSec) : Prop where
  parts : t.parts = s.parts
  sect : t.sectname = s.sectname
  segment : t.segname = s.segname ∨ (s.segname = "__DATA" ∧ t.segname = "__DATA_CONST")
  flags : t.flags = s.flags
  zeros : t.zerofill = s.zerofill
  align : s.align_pow2.val ≤ t.align_pow2.val
  /-- What the header says of its size covers what it had. -/
  size : s.extent.size.val+t.extent.private_tail.val ≤ t.extent.size.val+s.extent.private_tail.val

theorem Grown.rfl {s : bald_macho_core.OutSec} : Grown s s := ⟨by rfl,by rfl,.inl (by rfl),by rfl,by rfl,Nat.le_refl _,Nat.le_refl _⟩

theorem Grown.trans {s t u : bald_macho_core.OutSec} (h : Grown s t) (k : Grown t u) : Grown s u := by
  refine ⟨k.parts.trans h.parts,k.sect.trans h.sect,?_,k.flags.trans h.flags,k.zeros.trans h.zeros,Nat.le_trans h.align k.align,by have := h.size; have := k.size; omega⟩
  rcases h.segment with a | ⟨a,b⟩ <;> rcases k.segment with c | ⟨c,d⟩
  · exact .inl (c.trans a)
  · exact .inr ⟨a.symm.trans c,d⟩
  · exact .inr ⟨a,c.trans b⟩
  · exact .inr ⟨a,d⟩

/-- All sections of a list. -/
abbrev All := List.Forall₂ Grown

theorem All.rfl : ∀ {l : List bald_macho_core.OutSec}, All l l
  | [] => .nil
  | _ :: _ => .cons Grown.rfl All.rfl

theorem All.trans : ∀ {l m n : List bald_macho_core.OutSec}, All l m → All m n → All l n
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons a h, .cons b k => .cons (a.trans b) (All.trans h k)

/-! ## A loop that changes one element after another -/

/-- What `back` makes of a state: `done`, and then the state's own elements from `i` on. -/
def Behind {T I : Type} (view : I → List T) (back : I → I) (i len : Nat) (done : List T) : Prop :=
  ∀ t, (view t).length = len → view (back t) = done ++ (view t).drop i

theorem each_is {T I β : Type} {view : I → List T} {pos : I → Nat} {s : List T} {R : T → T → Prop} {post : β → Prop} {body : I × (I → I) → Result (ControlFlow (I × (I → I)) β)}
    (go : ∀ x y, view x.1 = s → body x = ok (.cont y) → ∃ a b, s[pos x.1]? = some a ∧ R a b ∧ view y.1 = s ∧ pos y.1 = pos x.1+1 ∧
      ∀ t, ∃ t', y.2 t = x.2 t' ∧ view t' = (view t).set (pos x.1) b)
    (stop : ∀ x r out, view x.1 = s → body x = ok (.done r) → List.Forall₂ R (s.take (pos x.1)) out → Behind view x.2 (pos x.1) s.length out → post r)
    {x : I} (vx : view x = s) (px : pos x = 0) {r : β} (run : loop body (x,fun t => t) = ok r) : post r := by
  refine rounds (left := fun x => s.length-pos x.1) (keeps := fun x => view x.1 = s ∧ ∃ out, List.Forall₂ R (s.take (pos x.1)) out ∧ Behind view x.2 (pos x.1) s.length out)
    ?_ (fun x r ⟨v,out,made,h⟩ one => stop x r out v one made h) _ _ ⟨vx,[],by simp [px],fun t _ => by simp [px]⟩ run
  rintro x y ⟨v,out,made,behind⟩ one
  obtain ⟨a,b,a_,rel,v',p',puts⟩ := go x y v one
  obtain ⟨less,at_⟩ := List.getElem?_eq_some_iff.mp a_
  refine ⟨⟨v',out ++ [b],?_,?_⟩,by rw [p']; omega⟩
  · rw [p',List.take_succ_eq_append_getElem less,at_]
    exact List.rel_append made (.cons rel .nil)
  · intro t long
    obtain ⟨t',same,set⟩ := puts t
    rw [same,behind t' (by rw [set,List.length_set]; exact long),set,drop_set _ _ _ (by omega),p']
    simp

/-! ## The steps -/

theorem data_is {o : Option Bool} {d : Bool} {seg sect : Str} (run : bald_macho_section_renames.const_data o d seg sect = ok true) : seg = toStr "__DATA_CONST" ∨ seg = toStr "__DATA" := by
  by_cases h1 : seg = toStr "__DATA_CONST"
  · exact .inl h1
  by_cases h2 : seg = toStr "__DATA"
  · exact .inr h2
  exfalso
  unfold bald_macho_section_renames.const_data core.str.traits.PartialEqStr.eq at run
  simp only [bind_ok,h1,h2,decide_false,Bool.false_eq_true,ite_false] at run
  obtain ⟨_,_,last_⟩ := step run
  cases o with
  | none => cases d <;> simp at last_
  | some b => cases b <;> simp at last_

theorem named {x : String} {t : Str} (run : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref x = ok t) {l : String} {h} (lit : bytes l = (toStr l h).val) (is : t = toStr l h) : x = l :=
  MachoGroups.bytes_inj ((alloc.string.String.bytes_of_borrow run).trans (is ▸ lit.symm))

theorem constants {x : String} (run : Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "__DATA_CONST") = ok x) : x = "__DATA_CONST" := by
  obtain ⟨t,t_,same⟩ := Str.owned_borrow (toStr "__DATA_CONST") (by decide +kernel)
  obtain rfl := got (t_.symm.trans run)
  exact MachoGroups.bytes_inj ((alloc.string.String.bytes_of_borrow same).trans (by decide +kernel))

theorem adjust_one_is {s t : bald_macho_core.OutSec} {d a} (run : adjust_one s d a = ok t) : Grown s t := by
  unfold adjust_one at run
  obtain ⟨k,_,run1⟩ := step run
  obtain ⟨al,al_,run2⟩ := step run1
  obtain ⟨seg,seg_,run3⟩ := step run2
  obtain ⟨_,_,run4⟩ := step run3
  obtain ⟨asked,_,run5⟩ := step run4
  obtain ⟨m,m_,run6⟩ := step run5
  obtain rfl := got run6
  have more : s.align_pow2.val ≤ al.val := by
    split at al_ <;> rw [← got al_]; simp
  refine ⟨rfl,rfl,?_,rfl,rfl,?_,Nat.le_refl _⟩
  · show seg = s.segname ∨ _
    cases d with
    | none => exact .inl (got seg_).symm
    | some p =>
      obtain ⟨o,b⟩ := p
      obtain ⟨c,_,seg1⟩ := step (show (alloc.string.String.Insts.CoreCmpPartialEqShared0Str.ne _ _ >>= _) = ok seg from seg_)
      cases c with
      | false => exact .inl (got (show ok s.segname = ok seg from seg1)).symm
      | true =>
        obtain ⟨u,u_,seg2⟩ := step (show (alloc.string.String.Insts.CoreOpsDerefDerefStr.deref _ >>= _) = ok seg from seg1)
        obtain ⟨v,v_,seg3⟩ := step seg2
        obtain ⟨w,w_,seg4⟩ := step seg3
        cases w with
        | false => exact .inl (got (show ok s.segname = ok seg from seg4)).symm
        | true =>
          have new := constants (show Str.Insts.AllocBorrowToOwnedString.to_owned (toStr "__DATA_CONST") = ok seg from seg4)
          rcases data_is w_ with e | e
          · exact .inl (new.trans (named u_ (by decide +kernel) e).symm)
          · exact .inr ⟨named u_ (by decide +kernel) e,new⟩
  · show s.align_pow2.val ≤ m.val
    rw [← got m_]
    exact Nat.le_trans more (by simp)

theorem view_next {T : Type} {it it' : core.slice.iter.IterMut T} {o back} (run : core.slice.iter.IteratorIterMut.next it = ok (o,it',back)) :
    (o = none ∧ it.slice.val.length ≤ it.i ∧ it' = it ∧ ∀ t, back t none = t) ∨
      ∃ a, o = some a ∧ it.slice.val[it.i]? = some a ∧ it' = ⟨it.slice,it.i+1⟩ ∧ ∀ t b, (back t (some b)).slice.val = t.slice.val.set it.i b := by
  have := next_mut it.slice it.i
  rw [run] at this
  cases e : it.slice.val[it.i]? with
  | none =>
    simp only [e] at this
    obtain ⟨rfl,rfl,rfl⟩ : o = none ∧ it' = _ ∧ back = _ := by simpa using got this
    exact .inl ⟨rfl,List.getElem?_eq_none_iff.mp e,rfl,fun _ => rfl⟩
  | some a =>
    simp only [e] at this
    obtain ⟨rfl,rfl,rfl⟩ : o = some a ∧ it' = _ ∧ back = _ := by simpa using got this
    exact .inr ⟨a,rfl,rfl,rfl,fun t b => by simp [put,Slice.setAtNat]⟩

theorem adjust_is {old new : Slice bald_macho_core.OutSec} {d a} (run : adjust old d a = ok new) : All old.val new.val := by
  unfold adjust at run
  obtain ⟨⟨it,back⟩,begin_,run1⟩ := step run
  obtain ⟨rfl,rfl⟩ : (⟨old,0⟩ : core.slice.iter.IterMut _) = it ∧ _ = back := by simpa using got begin_
  obtain ⟨last,run2,run3⟩ := step run1
  obtain rfl := got run3
  unfold adjust_loop at run2
  refine each_is (view := fun it : core.slice.iter.IterMut bald_macho_core.OutSec => it.slice.val) (pos := fun it => it.i) (s := old.val) (R := Grown)
    (post := fun r => All old.val r.slice.val) ?_ ?_ rfl rfl run2
  · rintro ⟨it,back⟩ ⟨it',back'⟩ v one
    change adjust_loop.body _ _ _ _ = _ at one
    unfold adjust_loop.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases view_next next with ⟨rfl,_⟩ | ⟨a,rfl,a_,rfl,puts⟩
    · simp at one1
    obtain ⟨b,b_,one2⟩ := step one1
    obtain ⟨rfl,rfl⟩ : _ = it' ∧ _ = back' := by simpa using got one2
    exact ⟨a,b,by rw [← v]; exact a_,adjust_one_is b_,v,rfl,fun t => ⟨_,rfl,puts t b⟩⟩
  · rintro ⟨it,back⟩ r out v one made behind
    change adjust_loop.body _ _ _ _ = _ at one
    unfold adjust_loop.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases view_next next with ⟨rfl,past,rfl,none_⟩ | ⟨a,rfl,a_,rfl,puts⟩
    · obtain rfl : _ = r := by simpa using got one1
      have v : it1.slice.val = old.val := v
      have past : old.val.length ≤ it1.i := by rw [← v]; exact past
      have := behind it1 (congrArg _ v)
      show All old.val (back (nb it1 none)).slice.val
      rw [none_]
      change (back it1).slice.val = out ++ it1.slice.val.drop it1.i at this
      rw [this,v,List.drop_eq_nil_of_le past,List.append_nil]
      rwa [List.take_of_length_le past] at made
    · obtain ⟨b,b_,one2⟩ := step one1
      simp at one2

/-- The largest alignment of the thread-local sections. -/
theorem widest_is {s : Slice bald_macho_core.OutSec} {a} (run : align_threads_loop0 ⟨s,0⟩ 0#u32 = ok a) :
    ∀ t ∈ s.val, is_thread_data t = ok true → t.align_pow2.val ≤ a.val := by
  unfold align_threads_loop0 at run
  refine rounds (left := fun x => s.val.length-x.1.i) (keeps := fun x => x.1.slice = s ∧ ∀ t ∈ s.val.take x.1.i, is_thread_data t = ok true → t.align_pow2.val ≤ x.2.val)
    (post := fun r => ∀ t ∈ s.val, is_thread_data t = ok true → t.align_pow2.val ≤ r.val) ?_ ?_ _ _ ⟨rfl,by simp⟩ run
  · rintro ⟨it,a⟩ ⟨it',a'⟩ ⟨sl,all⟩ one
    change align_threads_loop0.body _ _ = _ at one
    unfold align_threads_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases MachoGroups.next_is next with ⟨rfl,_⟩ | ⟨x,rfl,x_,sl',i'⟩
    · simp at one1
    have sl : it.slice = s := sl
    rw [sl] at x_
    have less := (List.getElem?_eq_some_iff.mp x_).1
    obtain ⟨b,b_,one2⟩ := step one1
    have grow : ∀ c : Std.U32, a.val ≤ c.val → (b = true → x.align_pow2.val ≤ c.val) → ∀ t ∈ s.val.take (it.i+1), is_thread_data t = ok true → t.align_pow2.val ≤ c.val := by
      intro c old mine t m yes
      rw [List.take_add_one,x_] at m
      rcases List.mem_append.mp m with m | m
      · exact Nat.le_trans (all t m yes) old
      · obtain rfl : t = x := by simpa using m
        exact mine (got (b_.symm.trans yes))
    cases b with
    | true =>
      obtain ⟨c,c_,one3⟩ := step (show (lift (core.cmp.impls.OrdU32.max a x.align_pow2) >>= _) = ok _ from one2)
      obtain ⟨rfl,rfl⟩ : it1 = it' ∧ c = a' := by simpa using got one3
      refine ⟨⟨sl'.trans sl,?_⟩,by have i' : it1.i = it.i+1 := i'; change s.val.length-it1.i < s.val.length-it.i; omega⟩
      rw [i',← got c_]
      exact grow _ (by simp) fun _ => by simp
    | false =>
      obtain ⟨rfl,rfl⟩ : it1 = it' ∧ a = a' := by simpa using got (show ok _ = ok _ from one2)
      refine ⟨⟨sl'.trans sl,?_⟩,by have i' : it1.i = it.i+1 := i'; change s.val.length-it1.i < s.val.length-it.i; omega⟩
      rw [i']
      exact grow _ (Nat.le_refl _) (by simp)
  · rintro ⟨it,a⟩ r ⟨sl,all⟩ one
    change align_threads_loop0.body _ _ = _ at one
    unfold align_threads_loop0.body at one
    obtain ⟨⟨o,it1⟩,next,one1⟩ := step one
    rcases MachoGroups.next_is next with ⟨rfl,past⟩ | ⟨x,rfl,x_,sl',i'⟩
    · obtain rfl : a = r := by simpa using got one1
      have sl : it.slice = s := sl
      rw [List.take_of_length_le (by rw [← sl]; exact past)] at all
      exact all
    · obtain ⟨b,b_,one2⟩ := step one1
      cases b with
      | true => simp [lift] at one2
      | false => simp at one2

theorem align_is {old new : Slice bald_macho_core.OutSec} (run : align_threads old = ok new) : All old.val new.val := by
  unfold align_threads at run
  obtain ⟨it0,begin0,run1⟩ := step run
  obtain rfl : (⟨old,0⟩ : core.slice.iter.Iter _) = it0 := got begin0
  obtain ⟨a,a_,run2⟩ := step run1
  have wide := widest_is a_
  obtain ⟨⟨it,back⟩,begin_,run3⟩ := step run2
  obtain ⟨rfl,rfl⟩ : (⟨old,0⟩ : core.slice.iter.IterMut _) = it ∧ _ = back := by simpa using got begin_
  obtain ⟨⟨last,back'⟩,run4,run5⟩ := step run3
  obtain rfl := got run5
  unfold align_threads_loop1 at run4
  refine each_is (view := fun it : core.slice.iter.IterMut bald_macho_core.OutSec => it.slice.val) (pos := fun it => it.i) (s := old.val) (R := Grown)
    (post := fun r => All old.val (r.2 r.1).slice.val) ?_ ?_ rfl rfl run4
  · rintro ⟨it,back⟩ ⟨it',back'⟩ v one
    change align_threads_loop1.body _ _ _ = _ at one
    unfold align_threads_loop1.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases view_next next with ⟨rfl,_⟩ | ⟨x,rfl,x_,rfl,puts⟩
    · simp at one1
    have v : it.slice.val = old.val := v
    rw [v] at x_
    obtain ⟨b,b_,one2⟩ := step one1
    cases b with
    | true =>
      obtain ⟨rfl,rfl⟩ : _ = it' ∧ _ = back' := by simpa using got (show ok _ = ok _ from one2)
      exact ⟨x,{ x with align_pow2 := a },x_,⟨rfl,rfl,.inl rfl,rfl,rfl,wide x (List.mem_of_getElem? x_) b_,Nat.le_refl _⟩,v,rfl,fun t => ⟨_,rfl,puts t _⟩⟩
    | false =>
      obtain ⟨rfl,rfl⟩ : _ = it' ∧ _ = back' := by simpa using got (show ok _ = ok _ from one2)
      exact ⟨x,x,x_,Grown.rfl,v,rfl,fun t => ⟨_,rfl,puts t x⟩⟩
  · rintro ⟨it,back⟩ r out v one made behind
    change align_threads_loop1.body _ _ _ = _ at one
    unfold align_threads_loop1.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases view_next next with ⟨rfl,past,rfl,none_⟩ | ⟨a,rfl,a_,rfl,puts⟩
    · obtain rfl : _ = r := by simpa using got one1
      have v : it1.slice.val = old.val := v
      have past : old.val.length ≤ it1.i := by rw [← v]; exact past
      have := behind it1 (congrArg _ v)
      show All old.val (back (nb it1 none)).slice.val
      rw [none_]
      change (back it1).slice.val = out ++ it1.slice.val.drop it1.i at this
      rw [this,v,List.drop_eq_nil_of_le past,List.append_nil]
      rwa [List.take_of_length_le past] at made
    · obtain ⟨b,b_,one2⟩ := step one1
      cases b <;> simp at one2

theorem reserve_one_is {s t : bald_macho_core.OutSec} {room : Std.U64} {a : Std.U32} (run : reserve_one s room a = ok (.Ok (),t)) : Grown s t := by
  unfold reserve_one at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨_,_,run2⟩ := step run1
  obtain ⟨_,_,run3⟩ := step run2
  obtain ⟨exact_,_,run4⟩ := step run3
  obtain ⟨o,o_,run5⟩ := step run4
  cases o with
  | none => simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run5
  | some e =>
  have size : s.extent.size.val+e.private_tail.val ≤ e.size.val := by
    unfold bald_macho_core.SectionExtent.with_reserve at o_
    simp only [lift,bind_ok] at o_
    have sum := Std.U64.checked_add_bv_spec s.extent.size room
    cases more : Std.U64.checked_add s.extent.size room with
    | none => simp [more,core.option.Try.branch,core.option.FromResidual.from_residual] at o_
    | some z =>
      rw [more] at sum
      obtain ⟨_,sum,_⟩ := sum
      simp only [more,core.option.Try.branch,bind_ok] at o_
      cases exact_ <;> obtain rfl := Option.some.inj (got (show ok (some _) = ok (some e) from o_)) <;> show _+_ ≤ z.val <;> rw [sum]
      · show _+0 ≤ _; omega
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run5
  have plain : ∀ {t : bald_macho_core.OutSec}, { s with extent := e } = t → Grown s t := by
    rintro t rfl
    exact ⟨rfl,rfl,.inl rfl,rfl,rfl,Nat.le_refl _,by show _+e.private_tail.val ≤ e.size.val+_; omega⟩
  obtain ⟨b,_,run6⟩ := step run5
  cases b with
  | false => exact plain (Prod.mk.inj (got (show ok _ = ok _ from run6))).2
  | true =>
  obtain ⟨c,_,run7⟩ := step (show (alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq _ _ >>= _) = ok _ from run6)
  cases c with
  | false => exact plain (Prod.mk.inj (got (show ok _ = ok _ from run7))).2
  | true =>
  obtain ⟨m,m_,run8⟩ := step (show (lift (core.cmp.impls.OrdU32.max _ _) >>= _) = ok _ from run7)
  cases shl : U64.checked_shl 1#u64 a with
  | none => simp [shl,lift,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run8
  | some one =>
  simp only [shl,lift,bind_ok,bald_macho_core.SectionExtent.allocated] at run8
  obtain ⟨u,u_,run9⟩ := step run8
  cases u with
  | none => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run9
  | some u =>
  simp only [bind_ok,core.convert.IntoFrom.into,bald_macho_core.SectionExtent.Insts.CoreConvertFromU64,bald_macho_core.SectionExtent.Insts.CoreConvertFromU64.from] at run9
  obtain rfl := (Prod.mk.inj (got run9)).2
  have up : e.size.val ≤ u.val := by
    have shl' := UScalar.checked_shl_spec 1#u64 a
    rw [show UScalar.checked_shl 1#u64 a = some one from shl] at shl'
    obtain ⟨small,_,one_⟩ := shl'
    have small : a.val < 64 := small
    have one_ : one.val = 2^a.val := by
      rw [one_]
      show 1*_%2^64 = _
      rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]
    obtain ⟨r,r_,spec,_⟩ := MachoStack.upward e.size one ⟨_,small,one_⟩
    obtain rfl := got (r_.symm.trans u_)
    exact (spec u rfl).1
  refine ⟨rfl,rfl,.inl rfl,rfl,rfl,?_,?_⟩
  · show _ ≤ m.val
    rw [← got m_]; simp
  · show _+0 ≤ u.val+_
    omega

theorem counted {T : Type} {it it' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut T)} {o back}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut T) it = ok (o,it',back)) :
    (o = none ∧ it.iter.slice.val.length ≤ it.iter.i ∧ it' = it ∧ ∀ t, back t none = t) ∨
      ∃ i a n, o = some (i,a) ∧ it.iter.slice.val[it.iter.i]? = some a ∧ it' = ⟨⟨it.iter.slice,it.iter.i+1⟩,n⟩ ∧
        ∀ t j b, (back t (some (j,b))).iter.slice.val = t.iter.slice.val.set it.iter.i b := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next_mut at run
  obtain ⟨⟨x,rest,nb⟩,next,run1⟩ := step run
  rcases view_next next with ⟨rfl,past,rfl,none_⟩ | ⟨a,rfl,a_,rfl,puts⟩
  · obtain ⟨rfl,rfl,rfl⟩ : none = o ∧ _ = it' ∧ _ = back := by simpa using got run1
    exact .inl ⟨rfl,past,rfl,fun t => by simp [none_]⟩
  · obtain ⟨n,_,run2⟩ := step run1
    obtain ⟨rfl,rfl,rfl⟩ : _ = o ∧ _ = it' ∧ _ = back := by simpa using got run2
    exact .inr ⟨_,a,n,rfl,a_,rfl,fun t j b => by simp [puts]⟩

theorem reserve_is {F : Type} {fn : core.ops.function.Fn F bald_macho_core.OutSec Std.U64} {old new : Slice bald_macho_core.OutSec} {bounded} {room : F}
    (run : reserve fn old bounded room = ok (.Ok (),new)) : All old.val new.val := by
  unfold reserve at run
  obtain ⟨_,_,run1⟩ := step run
  obtain ⟨a,_,run2⟩ := step run1
  obtain ⟨⟨it,back⟩,begin_,run3⟩ := step run2
  obtain ⟨rfl,rfl⟩ : (⟨old,0⟩ : core.slice.iter.IterMut _) = it ∧ _ = back := by simpa using got begin_
  obtain ⟨⟨it,back⟩,begin_,run4⟩ := step run3
  obtain ⟨rfl,rfl⟩ : (⟨⟨old,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut _)) = it ∧ _ = back := by simpa using got begin_
  obtain ⟨⟨r,last⟩,run5,run6⟩ := step run4
  obtain ⟨rfl,rfl⟩ : r = .Ok () ∧ _ = new := by simpa using got run6
  unfold reserve_loop1 at run5
  refine each_is (view := fun it : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut bald_macho_core.OutSec) => it.iter.slice.val) (pos := fun it => it.iter.i)
    (s := old.val) (R := Grown) (post := fun r => r.1 = .Ok () → All old.val r.2.iter.slice.val) ?_ ?_ rfl rfl run5 rfl
  · rintro ⟨it,back⟩ ⟨it',back'⟩ v one
    change reserve_loop1.body _ _ _ _ _ _ = _ at one
    unfold reserve_loop1.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases counted next with ⟨rfl,_⟩ | ⟨i,x,n,rfl,x_,rfl,puts⟩
    · simp at one1
    have v : it.iter.slice.val = old.val := v
    rw [v] at x_
    obtain ⟨_,_,one2⟩ := step one1
    obtain ⟨b,_,one3⟩ := step one2
    cases b with
    | true =>
      obtain ⟨rfl,rfl⟩ : _ = it' ∧ _ = back' := by simpa using got (show ok _ = ok _ from one3)
      exact ⟨x,x,x_,Grown.rfl,v,rfl,fun t => ⟨_,rfl,puts t i x⟩⟩
    | false =>
      obtain ⟨r,_,one4⟩ := step (show (fn.call room x >>= _) = ok _ from one3)
      obtain ⟨⟨u,y⟩,y_,one5⟩ := step one4
      cases u with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one5
      | Ok u =>
      simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at one5
      obtain ⟨rfl,rfl⟩ : _ = it' ∧ _ = back' := by simpa using got one5
      exact ⟨x,y,x_,reserve_one_is y_,v,rfl,fun t => ⟨_,rfl,puts t i y⟩⟩
  · rintro ⟨it,back⟩ ⟨r,last⟩ out v one made behind fine
    obtain rfl : r = .Ok () := fine
    change reserve_loop1.body _ _ _ _ _ _ = _ at one
    unfold reserve_loop1.body at one
    obtain ⟨⟨o,it1,nb⟩,next,one1⟩ := step one
    rcases counted next with ⟨rfl,past,rfl,none_⟩ | ⟨i,x,n,rfl,x_,rfl,puts⟩
    · obtain rfl : _ = last := by simpa using got one1
      have v : it1.iter.slice.val = old.val := v
      have past : old.val.length ≤ it1.iter.i := by rw [← v]; exact past
      have := behind it1 (congrArg _ v)
      show All old.val (back (nb it1 none)).iter.slice.val
      rw [none_]
      change (back it1).iter.slice.val = out ++ it1.iter.slice.val.drop it1.iter.i at this
      rw [this,v,List.drop_eq_nil_of_le past,List.append_nil]
      rwa [List.take_of_length_le past] at made
    · obtain ⟨_,_,one2⟩ := step one1
      obtain ⟨b,_,one3⟩ := step one2
      cases b with
      | true => simp at one3
      | false =>
        obtain ⟨r,_,one4⟩ := step (show (fn.call room x >>= _) = ok _ from one3)
        obtain ⟨⟨u,y⟩,y_,one5⟩ := step one4
        cases u <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at one5

#print axioms adjust_is
#print axioms align_is
#print axioms reserve_is
end MachoGrown
