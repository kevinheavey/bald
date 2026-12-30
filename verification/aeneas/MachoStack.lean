import MachoLayout
import RunPacking
import AlignUp
import Straight
import LoopInverse
import MachoLinkBaldAddresses

/-! `stack` in `bald-macho-layout` gives the sections of a segment their addresses: aligned, in order and apart, behind the start. Bald uses it for `__TEXT`
and for each segment of data. -/
open Aeneas Aeneas.Std Result bald_macho_layout
open AlignUp LoopInverse RunPacking
namespace MachoStack
set_option linter.unusedSimpArgs false

/-- Section `t` is `s` at the address `a`. -/
def moved (s : bald_macho_core.OutSec) (a : Std.U64) : bald_macho_core.OutSec := { s with addr := a }

/-- **The sections `l` lie behind each other** from `start` to `stop` in `new`, and those with bytes in the file end by `filled`. The others are as in `old`. -/
structure Set (start : Nat) (l : List Nat) (old new : List bald_macho_core.OutSec) (stop filled : Nat) : Prop where
  size : new.length = old.length
  same : ∀ (k : Nat) s, old[k]? = some s → ∃ a, new[k]? = some (moved s a) ∧ (k ∉ l → a = s.addr)
  spots : ∀ k ∈ l, ∃ s, new[k]? = some s ∧ start ≤ s.addr.val ∧ s.addr.val+s.extent.size.val ≤ stop ∧ s.align_pow2.val < 64 ∧ s.addr.val%2^s.align_pow2.val = 0 ∧
    (s.zerofill = false → s.addr.val+s.extent.size.val ≤ filled)
  order : l.Pairwise fun j k => ∀ s t, new[j]? = some s → new[k]? = some t → s.addr.val+s.extent.size.val ≤ t.addr.val
  ends : start ≤ filled ∧ filled ≤ stop

/-- Rounding up fails only if the result is too large. -/
theorem upward (x a : Std.U64) (h : Power a) : ∃ r : Option Std.U64, bald_arithmetic.checked_align_up_pow2 x a = ok r ∧
    (∀ p : Std.U64, r = some p → x.val ≤ p.val ∧ a.val ∣ p.val ∧ p.val < x.val+a.val) ∧ (r = none → 2^64 ≤ x.val+a.val) := by
  have two : core.num.U64.is_power_of_two a = ok true := by
    simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,(power_iff a).mpr h,decide_true]
  obtain ⟨m,minus,minus',mv⟩ := Straight.minus64 a 1#u64 (by have := h.pos; show 1 ≤ a.val; omega)
  have mv : m.val = a.val-1 := by simpa using mv
  have sum := Std.U64.checked_add_bv_spec x m
  cases e : Std.U64.checked_add x m with
  | none =>
    rw [e] at sum
    exact ⟨none,by simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,bald_arithmetic.Pow2Alignment.checked_align_up,two,minus,minus',e,lift],
      by simp,fun _ => by scalar_tac⟩
  | some y =>
    rw [e] at sum
    refine ⟨some (y &&& ~~~m),by simp [bald_arithmetic.checked_align_up_pow2,bald_arithmetic.Pow2Alignment.new,bald_arithmetic.Pow2Alignment.checked_align_up,
      bald_arithmetic.Pow2Alignment.align_down,two,minus,minus',e,lift],?_,by simp⟩
    rintro p ⟨⟩
    rw [masked h mv sum.2.1]
    obtain ⟨le,dvd,less⟩ := up_spec h.pos x.val
    exact ⟨le,Nat.dvd_of_mod_eq_zero dvd,less⟩

theorem took_back {α} {v : Slice α} {i : Std.Usize} {x : α} {back : α → Slice α} (run : Slice.index_mut_usize v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold Slice.index_mut_usize at run
  obtain ⟨y,one,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : y = x ∧ Slice.set v i = back := by simpa using run
  exact ⟨indexed one,fun y => by simp⟩

theorem fails {β : Type} (e : Misfit) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame Misfit) (.Err e) =
    ok (.Err e) := Straight.pass (x := e) rfl _

theorem Set.start {start : Nat} {l : List bald_macho_core.OutSec} : Set start [] l l start start where
  size := rfl
  same _ s h := ⟨s.addr,h,fun _ => rfl⟩
  spots _ h := nomatch h
  order := .nil
  ends := ⟨Nat.le_refl _,Nat.le_refl _⟩

/-- One more section goes to the end. -/
theorem Set.next {start stop filled : Nat} {l : List Nat} {old new : List bald_macho_core.OutSec} (h : Set start l old new stop filled) {k : Nat} (fresh : k ∉ l)
    {s : bald_macho_core.OutSec} (at_ : new[k]? = some s) {a : Std.U64} (after : stop ≤ a.val) (small : s.align_pow2.val < 64) (aligned : a.val%2^s.align_pow2.val = 0)
    {filled' : Nat} (fills : (s.zerofill = false → filled' = a.val+s.extent.size.val) ∧ (s.zerofill = true → filled' = filled)) :
    Set start (l ++ [k]) old (new.set k (moved s a)) (a.val+s.extent.size.val) filled' := by
  have less := (List.getElem?_eq_some_iff.mp at_).1
  have here : (new.set k (moved s a))[k]? = some (moved s a) := by rw [List.getElem?_set_self less]
  have there {j : Nat} (ne : j ≠ k) : (new.set k (moved s a))[j]? = new[j]? := List.getElem?_set_ne (Ne.symm ne)
  have low := h.ends
  have full : filled ≤ filled' ∧ filled' ≤ a.val+s.extent.size.val := by
    cases z : s.zerofill with
    | true => rw [fills.2 z]; omega
    | false => rw [fills.1 z]; omega
  refine ⟨by rw [List.length_set]; exact h.size,?_,?_,?_,by omega⟩
  · intro j t t_
    obtain ⟨b,b_,keeps⟩ := h.same j t t_
    by_cases e : j = k
    · subst e
      obtain rfl := Option.some.inj (at_.symm.trans b_)
      exact ⟨a,here,fun no => absurd (by simp) no⟩
    · exact ⟨b,(there e).trans b_,fun no => keeps fun m => no (List.mem_append_left _ m)⟩
  · intro j hj
    rcases List.mem_append.mp hj with hj | hj
    · obtain ⟨t,t_,b1,b2,b3,b4,b5⟩ := h.spots j hj
      exact ⟨t,(there fun e => fresh (e ▸ hj)).trans t_,b1,by omega,b3,b4,fun z => by have := b5 z; omega⟩
    · obtain rfl := List.mem_singleton.mp hj
      exact ⟨moved s a,here,by show start ≤ a.val; omega,Nat.le_refl _,small,aligned,fun z => by rw [fills.1 z]; exact Nat.le_refl _⟩
  · refine List.pairwise_append.mpr ⟨?_,List.pairwise_singleton ..,?_⟩
    · refine h.order.imp_of_mem fun {i j} hi hj before s t s_ t_ => ?_
      rw [there fun e => fresh (e ▸ hi)] at s_
      rw [there fun e => fresh (e ▸ hj)] at t_
      exact before s t s_ t_
    · intro j hj i hi u t u_ t_
      obtain rfl := List.mem_singleton.mp hi
      rw [there fun e => fresh (e ▸ hj)] at u_
      obtain rfl := Option.some.inj (here.symm.trans t_)
      obtain ⟨w,w_,_,b2,_⟩ := h.spots j hj
      obtain rfl := Option.some.inj (w_.symm.trans u_)
      show _ ≤ a.val; omega

/-- **`stack` is right**, if it succeeds and no section is listed twice. -/
theorem stack_is {old new : Slice bald_macho_core.OutSec} {members : Slice Std.U32} {start stop filled : Std.U64} (once : (members.val.map (·.val)).Nodup)
    (run : stack old members start = ok (.Ok (stop,filled),new)) : Set start.val (members.val.map (·.val)) old.val new.val stop.val filled.val := by
  unfold stack stack_loop at run
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok] at run
  refine rounds (left := fun x => members.val.length-x.1.i)
    (keeps := fun x => x.1.slice = members ∧ x.1.i ≤ members.val.length ∧ Set start.val ((members.val.take x.1.i).map (·.val)) old.val x.2.1.val x.2.2.1.val x.2.2.2.val)
    (post := fun r => ∀ e f, r.1 = .Ok (e,f) → Set start.val (members.val.map (·.val)) old.val r.2.val e.val f.val) ?_ ?_ _ _ ⟨rfl,Nat.zero_le _,?_⟩ run stop filled rfl
  · rintro ⟨it,secs,e,f⟩ ⟨it',secs',e',f'⟩ ⟨rfl,most,k⟩ body
    dsimp only at *
    unfold stack_loop.body core.slice.iter.IteratorSliceIter.next at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    simp only [uncurry,bind_ok,bald_macho_ids.OutputSectionId.index,lift] at body
    obtain ⟨⟨s,back⟩,took,body⟩ := step body
    simp only [uncurry] at body
    obtain ⟨at_,back_⟩ := took_back took
    have less' : it.i < it.slice.val.length := less
    have wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
    rw [wide] at at_ back_
    have at_ : secs.val[(it.slice.val[it.i]).val]? = some s := at_
    have back_ : ∀ y, (back y).val = secs.val.set (it.slice.val[it.i]).val y := back_
    have shl := UScalar.checked_shl_spec 1#u64 s.align_pow2
    cases pow : U64.checked_shl 1#u64 s.align_pow2 with
    | none => simp [pow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,fails] at body
    | some one =>
    rw [show UScalar.checked_shl 1#u64 s.align_pow2 = some one from pow] at shl
    obtain ⟨small,_,one_⟩ := shl
    have small : s.align_pow2.val < 64 := small
    have one_ : one.val = 2^s.align_pow2.val := by
      rw [one_]
      show 1*_%2^64 = _
      rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]
    simp only [pow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
    obtain ⟨r,up,spec⟩ := upward e one ⟨_,small,one_⟩
    rw [up] at body
    cases r with
    | none => simp [fails] at body
    | some a =>
    obtain ⟨after,dvd,_⟩ := spec.1 a rfl
    simp only [bind_ok] at body
    obtain ⟨z,z_,body⟩ := step body
    obtain rfl : s.extent.size = z := got z_
    have sum := Std.U64.checked_add_bv_spec a s.extent.size
    cases more : Std.U64.checked_add a s.extent.size with
    | none => simp [more,fails] at body
    | some stop' =>
    rw [more] at sum
    obtain ⟨_,sum,_⟩ := sum
    simp only [more,bind_ok] at body
    have next (g : Nat) (fills) := k.next (k := it.slice.val[it.i].val) (by
      intro m
      rw [List.map_take] at m
      obtain ⟨j,hj,e⟩ := List.getElem_of_mem m
      simp at hj e
      have := (List.nodup_iff_injective_getElem.mp once) (a₁ := ⟨j,by simp; omega⟩) (a₂ := ⟨it.i,by simpa using less'⟩) (by simp [e])
      simp at this; omega) at_ after small (by rw [← one_]; exact Nat.mod_eq_zero_of_dvd dvd) (filled' := g) fills
    have taken : (it.slice.val.take (it.i+1)).map (·.val) = (it.slice.val.take it.i).map (·.val) ++ [it.slice.val[it.i].val] := by
      rw [List.take_succ_eq_append_getElem less',List.map_append]; rfl
    split at body
    · rename_i zeros
      obtain ⟨rfl,rfl,rfl,rfl⟩ : _ = it' ∧ back (moved s a) = secs' ∧ stop' = e' ∧ f = f' := by simpa [moved] using body
      refine ⟨⟨rfl,less',?_⟩,by show it.slice.val.length-(it.i+1) < _; omega⟩
      rw [taken,back_,sum]
      exact next _ ⟨fun no => absurd (zeros.symm.trans no) (by decide),fun _ => rfl⟩
    · rename_i zeros
      obtain ⟨rfl,rfl,rfl,rfl⟩ : _ = it' ∧ back (moved s a) = secs' ∧ stop' = e' ∧ stop' = f' := by simpa [moved] using body
      refine ⟨⟨rfl,less',?_⟩,by show it.slice.val.length-(it.i+1) < _; omega⟩
      rw [taken,back_,sum]
      exact next _ ⟨fun _ => rfl,fun yes => absurd yes zeros⟩
  · rintro ⟨it,secs,e,f⟩ ⟨r,secs'⟩ ⟨rfl,most,k⟩ body e' f' ok_
    dsimp only at *
    unfold stack_loop.body core.slice.iter.IteratorSliceIter.next at body
    dsimp only at body
    split at body
    · -- An item that doesn't fit ends the loop with an error.
      exfalso
      subst ok_
      simp only [uncurry,bind_ok,bald_macho_ids.OutputSectionId.index,lift] at body
      obtain ⟨⟨s,back⟩,_,body⟩ := step body
      simp only [uncurry] at body
      cases pow : U64.checked_shl 1#u64 s.align_pow2 with
      | none => simp [pow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,fails] at body
      | some one =>
      simp only [pow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at body
      obtain ⟨r,_,body⟩ := step body
      cases r with
      | none => simp [fails] at body
      | some a =>
      simp only [bind_ok] at body
      obtain ⟨z,_,body⟩ := step body
      cases more : Std.U64.checked_add a z with
      | none => simp [more,fails] at body
      | some _ =>
      simp only [more,bind_ok] at body
      split at body <;> simp at body
    · rename_i done_
      have done_ : ¬ it.i < it.slice.val.length := done_
      subst ok_
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ : (e = e' ∧ f = f') ∧ secs = secs' := by simpa using body
      rwa [List.take_of_length_le (by omega)] at k
  · simpa using Set.start

/-- A section as a `Band` that holds the atoms `parts`. -/
def bandOf (parts : List MachoLink.Bald.Part) (s : bald_macho_core.OutSec) : MachoLink.Bald.Band :=
  ⟨s.addr.val,s.extent.size.val,s.align_pow2.val,s.zerofill,parts⟩

/-- **The sections of a segment**, in plain terms. `parts k` are the atoms in section `k`. -/
theorem stack_bands {old new : Slice bald_macho_core.OutSec} {members : Slice Std.U32} {start stop filled : Std.U64} (once : (members.val.map (·.val)).Nodup)
    (run : stack old members start = ok (.Ok (stop,filled),new)) (parts : Nat → List MachoLink.Bald.Part) :
    MachoLink.Bald.Stacked start.val stop.val filled.val ((members.val.map (·.val)).filterMap fun k => (new.val[k]?).map (bandOf (parts k))) := by
  have h := stack_is once run
  have spot : ∀ s ∈ (members.val.map (·.val)).filterMap (fun k => (new.val[k]?).map (bandOf (parts k))), ∃ k ∈ members.val.map (·.val), ∃ t, new.val[k]? = some t ∧
      s = bandOf (parts k) t := by
    intro s hs
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hs
    obtain ⟨t,t_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨k,hk,t,t_,rfl⟩
  refine ⟨fun s hs => ?_,?_,fun s hs => ?_,fun s hs z => ?_,h.ends⟩
  · obtain ⟨k,hk,t,t_,rfl⟩ := spot s hs
    obtain ⟨u,u_,b1,b2,_⟩ := h.spots k hk
    obtain rfl := Option.some.inj (t_.symm.trans u_)
    exact ⟨b1,b2⟩
  · rw [List.pairwise_filterMap]
    refine h.order.imp fun {j k} before s s_ t t_ => ?_
    obtain ⟨u,u_,rfl⟩ := Option.map_eq_some_iff.mp s_
    obtain ⟨v,v_,rfl⟩ := Option.map_eq_some_iff.mp t_
    exact before u v u_ v_
  · obtain ⟨k,hk,t,t_,rfl⟩ := spot s hs
    obtain ⟨u,u_,_,_,_,b4,_⟩ := h.spots k hk
    obtain rfl := Option.some.inj (t_.symm.trans u_)
    exact b4
  · obtain ⟨k,hk,t,t_,rfl⟩ := spot s hs
    obtain ⟨u,u_,_,_,_,_,b5⟩ := h.spots k hk
    obtain rfl := Option.some.inj (t_.symm.trans u_)
    exact b5 z

/-! ## An example: a segment with two sections, of which the second has only zeros -/

/-- A round succeeds if there is room. -/
theorem goes {it : core.slice.iter.Iter bald_macho_ids.OutputSectionId} {secs : Slice bald_macho_core.OutSec} {e f : Std.U64} (more : it.i < it.slice.val.length)
    {s : bald_macho_core.OutSec} (at_ : secs.val[(it.slice.val[it.i]).val]? = some s) (small : s.align_pow2.val < 64)
    (room : e.val+2^s.align_pow2.val+s.extent.size.val < 2^64) : ∃ (it' : core.slice.iter.Iter bald_macho_ids.OutputSectionId) (secs' : Slice bald_macho_core.OutSec) (e' f' : Std.U64),
      stack_loop.body it secs e f = ok (.cont (it',secs',e',f')) ∧ it'.slice = it.slice ∧ it'.i = it.i+1 ∧ e'.val < e.val+2^s.align_pow2.val+s.extent.size.val ∧
        ∃ a, secs'.val = secs.val.set (it.slice.val[it.i]).val (moved s a) := by
  have wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
  have shl := UScalar.checked_shl_spec 1#u64 s.align_pow2
  cases pow : U64.checked_shl 1#u64 s.align_pow2 with
  | none => rw [show UScalar.checked_shl 1#u64 s.align_pow2 = none from pow] at shl; exact absurd small (Nat.not_lt.mpr shl)
  | some one =>
  rw [show UScalar.checked_shl 1#u64 s.align_pow2 = some one from pow] at shl
  have one_ : one.val = 2^s.align_pow2.val := by
    rw [shl.2.2]
    show 1*_%2^64 = _
    rw [Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) small)]
  obtain ⟨r,up,spec,full⟩ := upward e one ⟨_,small,one_⟩
  cases r with
  | none => exact absurd (full rfl) (by rw [one_]; omega)
  | some a =>
  obtain ⟨_,_,less⟩ := spec a rfl
  rw [one_] at less
  have sum := Std.U64.checked_add_bv_spec a s.extent.size
  cases stop : Std.U64.checked_add a s.extent.size with
  | none => rw [stop] at sum; exact absurd sum (by scalar_tac)
  | some z =>
  rw [stop] at sum
  obtain ⟨_,z_,_⟩ := sum
  obtain ⟨back,took,back_⟩ : ∃ back, Slice.index_mut_usize secs (UScalar.cast .Usize (it.slice.val[it.i])) = ok (s,back) ∧ ∀ y, (back y).val = secs.val.set (it.slice.val[it.i]).val y := by
    obtain ⟨t,got_,t_⟩ := Straight.result (Slice.index_usize_spec secs (UScalar.cast .Usize (it.slice.val[it.i])) (by
      rw [wide]; exact (List.getElem?_eq_some_iff.mp at_).1))
    have same : t = s := by
      have := indexed got_
      rw [wide,at_] at this
      exact (Option.some.inj this).symm
    subst same
    exact ⟨Slice.set secs (UScalar.cast .Usize (it.slice.val[it.i])),by unfold Slice.index_mut_usize; rw [got_]; simp,fun y => by simp⟩
  refine ⟨⟨it.slice,it.i+1⟩,back (moved s a),z,if s.zerofill then f else z,?_,rfl,rfl,by omega,a,back_ _⟩
  unfold stack_loop.body core.slice.iter.IteratorSliceIter.next
  dsimp only
  rw [dite_eq_left (show it.i < (Slice.len it.slice).val from more)]
  simp only [uncurry,bind_ok,bald_macho_ids.OutputSectionId.index,lift]
  refine (Straight.pass took _).trans ?_
  simp only [bind_ok,uncurry,pow,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,up,bald_macho_core.SectionExtent.allocated,stop]
  by_cases zeros : s.zerofill = true
  · rw [ite_eq_left zeros,ite_eq_left zeros]; rfl
  · rw [ite_eq_right zeros,ite_eq_right zeros]; rfl

/-- The last round. -/
theorem ends {it : core.slice.iter.Iter bald_macho_ids.OutputSectionId} {secs : Slice bald_macho_core.OutSec} {e f : Std.U64} (done_ : it.slice.val.length ≤ it.i) :
    stack_loop.body it secs e f = ok (.done (.Ok (e,f),secs)) := by
  unfold stack_loop.body core.slice.iter.IteratorSliceIter.next
  dsimp only
  rw [dite_eq_right (show ¬ it.i < (Slice.len it.slice).val from Nat.not_lt.mpr done_)]
  simp only [uncurry,bind_ok]

theorem two_sections : ∃ (stop filled : Std.U64) (s t : MachoLink.Bald.Band), MachoLink.Bald.Stacked 0x1001 stop.val filled.val [s,t] ∧
    s.size = 5 ∧ t.size = 7 ∧ t.zeros = true ∧ t.address%16 = 0 := by
  let s : bald_macho_core.OutSec := ⟨"__DATA","__data",0#u32,0#u32,⟨5#u64,0#u64⟩,0#u64,0#u32,false,0#u32,0#u32,alloc.vec.Vec.new _⟩
  let t : bald_macho_core.OutSec := ⟨"__DATA","__bss",1#u32,4#u32,⟨7#u64,0#u64⟩,0#u64,0#u32,true,0#u32,0#u32,alloc.vec.Vec.new _⟩
  let old : Slice bald_macho_core.OutSec := .from [s,t] (by simp; scalar_tac)
  let members : Slice Std.U32 := .from [0#u32,1#u32] (by simp; scalar_tac)
  have old_ : old.val = [s,t] := Slice.from_val _ _
  have members_ : members.val = [0#u32,1#u32] := Slice.from_val _ _
  obtain ⟨i1,n1,e1,f1,run1,m1,k1,l1,a,n1_⟩ := goes (it := ⟨members,0⟩) (secs := old) (e := 0x1001#u64) (f := 0x1001#u64) (s := s)
    (by show 0 < members.val.length; rw [members_]; decide) (by simp only [members_,old_]; rfl) (by decide) (by decide)
  have l1 : e1.val < 0x1001+2^0+5 := l1
  have n1_ : n1.val = [moved s a,t] := by rw [n1_,old_]; simp only [members_]; rfl
  have k1 : i1.i = 1 := k1
  have m1 : i1.slice.val = [0#u32,1#u32] := by rw [m1]; exact members_
  obtain ⟨i2,n2,e2,f2,run2,m2,k2,_,b,n2_⟩ := goes (it := i1) (secs := n1) (e := e1) (f := f1) (s := t)
    (by rw [m1,k1]; decide) (by simp only [m1,k1,n1_]; rfl) (by decide) (by show e1.val+2^4+7 < 2^64; omega)
  have n2_ : n2.val = [moved s a,moved t b] := by rw [n2_,n1_]; simp only [m1,k1]; rfl
  have run : stack old members 0x1001#u64 = ok (.Ok (e2,f2),n2) := by
    unfold stack stack_loop
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rw [LoopRounds.more run1,LoopRounds.more run2,LoopRounds.last (ends (by rw [m2,m1,k2,k1]; decide))]
  have h := stack_bands (by rw [members_]; decide) run fun _ => []
  rw [members_] at h
  have both : ([0#u32,1#u32].map (·.val)).filterMap (fun k => (n2.val[k]?).map (bandOf [])) = [bandOf [] (moved s a),bandOf [] (moved t b)] := by rw [n2_]; rfl
  rw [both] at h
  exact ⟨e2,f2,_,_,h,rfl,rfl,rfl,h.aligned _ (by simp)⟩

#print axioms stack_is
#print axioms stack_bands
#print axioms two_sections
end MachoStack
