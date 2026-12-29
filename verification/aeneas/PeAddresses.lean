import PeImageSectionLayout
import PartialLoop
import PeLinkRoom

/-! The addresses of a PE file's output sections. Each is a multiple of the section's alignment, and the sections follow each other in the
order that Bald gives them. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_section_layout PartialLoop
open bald_pe_write_plan (OutSec)
namespace PeAddresses
-- Each overflow mode has its own spelling of a difference.
set_option linter.unusedSimpArgs false

/-! ## `?` -/

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem went_on {α ε : Type} {r : core.result.Result α ε} {x : α}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue x)) : r = .Ok x := by
  cases r <;> simp_all [core.result.Result.Insts.CoreOpsTry.branch]

private theorem gave_up {β ε ζ : Type} {f : core.convert.From ζ ε} {e : core.result.Result Never ε} {r : core.result.Result β ζ}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β f e = ok r) (x : β) : r ≠ .Ok x := by
  rintro rfl
  cases e with
  | Ok n => cases n
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    obtain ⟨_,_,h⟩ := bound h
    simp at h

/-- After `?` the value is there, or the function returns an error. -/
macro "tried " x:Lean.binderIdent h:ident : tactic => `(tactic| (
  refine Gives.step fun r ran => Gives.step fun flow went => ?_
  split
  rotate_left
  · exact Gives.step fun _ up => Gives.ret fun _ e => (gave_up up _ e).elim
  rename_i $x went
  have $h := went_on went
  subst $h
  replace $h := ran
  clear went ran))

/-- The same, for a value that another step returned. -/
macro "onward " x:Lean.binderIdent : tactic => `(tactic| (
  refine Gives.step fun flow went => ?_
  split
  rotate_left
  · exact Gives.step fun _ up => Gives.ret fun _ e => (gave_up up _ e).elim
  rename_i $x went
  have went := went_on went
  subst went))

/-- The least multiple of the alignment from `v` on, whatever the alignment is. -/
theorem aligned (v a : Std.U64) :
    Gives (bounds.checked_align_up v a) fun r => ∀ x, r = .Ok x → a.val ∣ x.val ∧ v.val ≤ x.val ∧ x.val < v.val+a.val := by
  unfold bounds.checked_align_up
  split
  · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by simp)
  rename_i some_
  have pos : 0 < a.val := Nat.pos_of_ne_zero fun h => some_ (by scalar_tac)
  refine Gives.step fun o ho => fun r hr x e => ?_
  subst e
  have ho' : o = some x := by
    cases o <;> simp_all [core.option.Option.Insts.AnyhowContextTNever.context]
  subst ho'
  unfold bald_arithmetic.checked_align_up at ho
  rw [ite_eq_right some_] at ho
  obtain ⟨m,hm,ho⟩ := bound ho
  obtain ⟨m',hm',mv⟩ := Straight.result (Std.U64.rem_spec v (y := a) (by omega))
  have hm := hm.symm.trans hm'
  obtain rfl : m = m' := by simpa using hm
  split at ho
  · have : v = x := by simpa using ho
    subst this
    exact ⟨Nat.dvd_of_mod_eq_zero (mv.symm.trans rfl),Nat.le_refl _,by omega⟩
  · rename_i no
    have less := Nat.mod_lt v.val pos
    have low : 0 < m.val := Nat.pos_of_ne_zero fun h => no (UScalar.eq_of_val_eq (h.trans rfl))
    obtain ⟨i,one,two,iv⟩ := Straight.minus64 a m (by omega)
    have add : Std.U64.checked_add v i = some x := by simp_all [lift]
    have s := Std.U64.checked_add_bv_spec v i
    rw [add] at s
    have xv : x.val = v.val+i.val := s.2.1
    refine ⟨?_,by omega,by omega⟩
    have := Nat.mod_add_div v.val a.val
    exact ⟨v.val/a.val+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩

/-- What `place_next` does to a section, given the free address before and after it. -/
structure Next (s t : OutSec) (align before after : Nat) : Prop where
  same : t = {s with rva := t.rva, file_off := t.file_off}
  align : align ∣ t.rva.val
  before : before ≤ t.rva.val
  after : after = t.rva.val+s.size.val

theorem next_ok (s : OutSec) (room : addresses.Room) (align : Std.U64) (alignments : addresses.Alignments) :
    Gives (addresses.place_next s room align alignments) fun r => ∀ next, r.1 = .Ok next → Next s r.2 align.val room.rva.val next.rva.val := by
  unfold addresses.place_next
  tried a ha
  obtain ⟨dvd,from_,_⟩ := aligned _ _ _ ha _ rfl
  refine Gives.step fun o sum => ?_
  tried e he
  have sum : Std.U64.checked_add a s.size = some e := by
    cases o <;> simp_all [core.option.Option.Insts.AnyhowContextTNever.context,lift]
  have ev : e.val = a.val+s.size.val := by
    have h := Std.U64.checked_add_bv_spec a s.size
    rw [sum] at h
    exact h.2.1
  refine Gives.step fun raw _ => ?_
  split
  · refine Gives.step fun _ _ => ?_
    tried f hf
    tried n hn
    refine Gives.step fun _ _ => ?_
    tried g hg
    tried _ h1
    refine Gives.step fun _ _ => ?_
    tried _ h2
    tried _ h3
    refine Gives.ret fun next h => ?_
    cases h
    exact ⟨rfl,dvd,from_,ev⟩
  · refine Gives.step fun _ _ => ?_
    tried _ h1
    refine Gives.step fun _ _ => ?_
    tried _ h2
    tried _ h3
    refine Gives.ret fun next h => ?_
    cases h
    exact ⟨rfl,dvd,from_,ev⟩

/-! ## The sections of the image, in order -/

/-- The number of an output section. -/
def number (id : bald_pe_write_types.OutputSectionId) : Nat := (UScalar.cast .Usize id : Std.Usize).val

/-- The sections with these numbers get their addresses one after another, from `a` on. `page` is the alignment that all have. -/
inductive Run (page : Nat) : List Nat → List OutSec → Nat → List OutSec → Nat → Prop
  | nil {os a} : Run page [] os a os a
  | cons {i is os a s t b os' c} (here : os[i]? = some s) (next : Next s t (max page s.align.val) a b) (rest : Run page is (os.set i t) b os' c) :
      Run page (i::is) os a os' c

private theorem set_some {α : Type} : ∀ (l : List α) (i : Nat) (x : α), l.set_opt i (some x) = l.set i x
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, i+1, x => by
    rw [List.set_opt_cons_nzero' _ _ _ _ (Nat.succ_pos i),List.set_cons_succ]
    exact congrArg _ (set_some l i x)

theorem in_order (os : Slice OutSec) (order : Slice bald_pe_write_types.OutputSectionId) (room : addresses.Room) (alignments : addresses.Alignments) :
    Gives (addresses.place_in_order os order room alignments) fun r => ∀ last, r.1 = .Ok last →
      Run alignments.section.val (order.val.map number) os.val room.rva.val r.2.val last.rva.val := by
  unfold addresses.place_in_order
  refine Gives.step fun it hit => ?_
  have start : it = ⟨order,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using hit.symm
  subst start
  unfold addresses.place_in_order_loop
  -- Whatever completes the rest completes the whole.
  refine Gives.loops (fun (x : core.slice.iter.Iter bald_pe_write_types.OutputSectionId × Slice OutSec × addresses.Room) => x.1.slice = order ∧ ∀ os' c,
    Run alignments.section.val ((order.val.drop x.1.i).map number) x.2.1.val x.2.2.rva.val os' c →
    Run alignments.section.val (order.val.map number) os.val room.rva.val os' c) ?_ ⟨rfl,fun _ _ h => by simpa using h⟩
  rintro ⟨it,os1,room1⟩ ⟨rfl,whole⟩
  dsimp only at whole ⊢
  unfold addresses.place_in_order_loop.body
  refine Gives.step fun ⟨o,it1⟩ hn => ?_
  obtain ⟨same,stop,go⟩ := next_element _ hn
  dsimp only at same stop go ⊢
  cases o with
  | none =>
    obtain ⟨past,_⟩ := stop rfl
    refine Gives.ret fun last h => ?_
    cases h
    refine whole _ _ ?_
    rw [List.drop_eq_nil_of_le past]
    exact .nil
  | some id =>
    obtain ⟨at_,step⟩ := go id rfl
    refine Gives.step fun i hi => ?_
    have iv : i.val = number id := by
      have : UScalar.cast .Usize id = i := by simpa [bald_pe_write_types.OutputSectionId.index] using hi
      exact this ▸ rfl
    refine Gives.step fun ⟨o1,back⟩ hg => ?_
    have hg : (os1.val[i.val]?,os1.set_opt i) = (o1,back) := by simpa [core.slice.Slice.get_mut] using hg
    obtain ⟨here,rfl⟩ := Prod.mk.inj hg
    cases o1 with
    | none => exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by simp)
    | some s =>
      refine Gives.step fun al hal => ?_
      have av : al.val = max alignments.section.val s.align.val := by
        have : core.cmp.impls.OrdU64.max alignments.section s.align = al := by simpa [lift] using hal
        rw [← this]
        simp
      refine Gives.step fun ⟨r1,t⟩ hp => ?_
      onward room2
      have nx := next_ok _ _ _ _ _ hp _ rfl
      refine Gives.ret ⟨same,fun os' c rest => whole os' c ?_⟩
      have lt := (List.getElem?_eq_some_iff.mp at_)
      rw [List.drop_eq_getElem_cons lt.1,lt.2,List.map_cons]
      refine .cons (iv ▸ here) (av ▸ nx) ?_
      rw [← iv,← step]
      have put : (os1.set_opt i (some t)).val = os1.val.set i.val t := by simpa [Slice.set_opt] using set_some os1.val i.val t
      exact put ▸ rest

/-! ## Sections without contents -/

/-- A section without contents and address gets the least multiple of its alignment from `first` on. All others stay. -/
def Filled (first : Nat) (s t : OutSec) : Prop :=
  if s.size.val = 0 ∧ s.rva.val = 0 then t = {s with rva := t.rva} ∧ s.align.val ∣ t.rva.val ∧ first ≤ t.rva.val else t = s

private theorem drop_set {α : Type} (xs : List α) (i : Nat) (x : α) (valid : i < xs.length) : (xs.set i x).drop i = x :: xs.drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using valid)]
  simp [List.drop_set]

/-- The next section to change, and what a change does to the slice. -/
private def put {T : Type} (i : Nat) (it : core.slice.iter.IterMut T) (y : Option T) : core.slice.iter.IterMut T :=
  y.elim it fun y => {it with slice := it.slice.setAtNat i y}

private theorem next_mut {T : Type} (s : Slice T) (i : Nat) : core.slice.iter.IteratorIterMut.next ⟨s,i⟩ =
    match s.val[i]? with
    | some x => ok (some x,⟨s,i+1⟩,put i)
    | none => ok (none,⟨s,i⟩,fun it _ => it) := by
  unfold core.slice.iter.IteratorIterMut.next
  by_cases lt : i < s.val.length
  · rw [List.getElem?_eq_getElem lt]
    rw [dite_eq_left (show i < s.len.val by simpa using lt)]
    refine congrArg ok (Prod.ext rfl (Prod.ext rfl ?_))
    funext it y
    cases y <;> rfl
  · rw [List.getElem?_eq_none (by omega)]
    rw [dite_eq_right (show ¬i < s.len.val by simpa using lt)]

theorem empty_ok (os : Slice OutSec) (first : Std.U64) :
    Gives (addresses.place_empty os first) fun r => ∀ u, r.1 = .Ok u → List.Forall₂ (Filled first.val) os.val r.2.val := by
  unfold addresses.place_empty
  refine Gives.step fun ⟨it,into⟩ hit => ?_
  obtain ⟨rfl,rfl⟩ : it = ⟨os,0⟩ ∧ into = fun x => x.slice := by
    have := hit.symm
    simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,core.slice.Slice.iter_mut] at this
    simpa using this
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret ?_
  revert hr
  unfold addresses.place_empty_loop
  generalize hp : (r,back) = p
  intro hr
  have := Gives.loops (post := fun (p : core.result.Result Unit anyhow.Error × core.slice.iter.IterMut OutSec) => ∀ u, p.1 = .Ok u →
      List.Forall₂ (Filled first.val) os.val p.2.slice.val)
    (fun (x : core.slice.iter.IterMut OutSec × (core.slice.iter.IterMut OutSec → core.slice.iter.IterMut OutSec)) => x.1.slice = os ∧ x.1.i ≤ os.val.length ∧
      ∃ done, List.Forall₂ (Filled first.val) (os.val.take x.1.i) done ∧ ∀ t : core.slice.iter.IterMut OutSec, t.slice.val.length = os.val.length →
        (x.2 t).slice.val = done ++ t.slice.val.drop x.1.i) ?_ ⟨rfl,Nat.zero_le _,[],by simp,by simp⟩ _ hr
  · subst hp; exact this
  rintro ⟨it,back⟩ ⟨rfl,inside,done,made,returns⟩
  unfold addresses.place_empty_loop.body
  dsimp only at inside made returns ⊢
  refine Gives.step fun ⟨o,it1,put⟩ hn => ?_
  obtain ⟨s,i⟩ := it
  rw [next_mut] at hn
  dsimp only at inside made returns
  cases here : s.val[i]? with
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    obtain ⟨lt,at_⟩ := List.getElem?_eq_some_iff.mp here
    -- Whatever is written here, the rest stays open.
    have further : ∀ y, Filled first.val x y → ∃ done', List.Forall₂ (Filled first.val) (s.val.take (i+1)) done' ∧
        ∀ t : core.slice.iter.IterMut OutSec, t.slice.val.length = s.val.length → (back (put i t (some y))).slice.val = done' ++ t.slice.val.drop (i+1) := by
      intro y hy
      refine ⟨done ++ [y],?_,fun t len => ?_⟩
      · rw [List.take_succ_eq_append_getElem lt,at_]
        exact List.rel_append made (.cons hy .nil)
      · rw [returns _ (by simpa [put,Slice.setAtNat] using len)]
        simp [put,Slice.setAtNat,drop_set _ _ _ (len ▸ lt)]
    have stays : ¬(x.size.val = 0 ∧ x.rva.val = 0) → Filled first.val x x := fun h => by
      unfold Filled; rw [ite_eq_right h]
    change Gives (if x.size = 0#u64 then _ else _) _
    split
    · rename_i size
      split
      · rename_i rva
        tried a ha
        obtain ⟨dvd,from_,_⟩ := aligned _ _ _ ha _ rfl
        refine Gives.ret ⟨rfl,lt,further _ ?_⟩
        unfold Filled
        rw [ite_eq_left ⟨by simpa using congrArg UScalar.val size,by simpa using congrArg UScalar.val rva⟩]
        exact ⟨rfl,dvd,from_⟩
      · rename_i rva
        exact Gives.ret ⟨rfl,lt,further _ (stays fun h => rva (UScalar.eq_of_val_eq (h.2.trans rfl)))⟩
    · rename_i size
      exact Gives.ret ⟨rfl,lt,further _ (stays fun h => size (UScalar.eq_of_val_eq (h.1.trans rfl)))⟩
  | none =>
    rw [here] at hn
    cases ok_inj hn
    have all : i = s.val.length := Nat.le_antisymm inside (List.getElem?_eq_none_iff.mp here)
    refine Gives.ret fun _ _ => ?_
    dsimp only
    rw [returns _ rfl,all,List.drop_length,List.append_nil]
    simpa [all] using made

/-! ## In the words of the claim -/

/-- What changes about a section is its address in memory and in the file. -/
def Moved (s t : OutSec) : Prop := t = {s with rva := t.rva, file_off := t.file_off}

theorem Moved.refl (s : OutSec) : Moved s s := rfl
theorem Moved.trans {s t u : OutSec} (h : Moved s t) (h' : Moved t u) : Moved s u := by unfold Moved at *; rw [h',h]

theorem Run.spec {page : Nat} {is : List Nat} {os os' : List OutSec} {a c : Nat} (h : Run page is os a os' c) (once : is.Nodup) :
    os'.length = os.length ∧ (∀ i ∉ is, os'[i]? = os[i]?) ∧
    (∀ i ∈ is, ∃ s t, os[i]? = some s ∧ os'[i]? = some t ∧ Moved s t ∧ max page s.align.val ∣ t.rva.val ∧ a ≤ t.rva.val ∧ t.rva.val+t.size.val ≤ c) ∧
    (is.Pairwise fun i j => ∀ s t, os'[i]? = some s → os'[j]? = some t → s.rva.val+s.size.val ≤ t.rva.val) ∧ a ≤ c := by
  induction h with
  | nil => simp
  | @cons i is os a s t b os' c here next rest ih =>
    obtain ⟨no,once⟩ := List.nodup_cons.mp once
    obtain ⟨len,out,in_,pairs,le⟩ := ih once
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have self : os'[i]? = some t := by rw [out i no]; simp [lt]
    have size : t.size = s.size := by rw [next.same]
    have ab := next.before
    have eb := next.after
    refine ⟨by simpa using len,?_,?_,List.pairwise_cons.mpr ⟨?_,pairs⟩,by omega⟩
    · intro j hj
      rw [List.mem_cons,not_or] at hj
      rw [out j hj.2,List.getElem?_set_ne (Ne.symm hj.1)]
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨s,t,here,self,next.same,next.align,ab,by rw [size]; omega⟩
      · obtain ⟨u,v,hu,hv,m,al,lo,hi⟩ := in_ j hj
        rw [List.getElem?_set_ne (show i ≠ j from fun e => no (e ▸ hj))] at hu
        exact ⟨u,v,hu,hv,m,al,by omega,hi⟩
    · intro j hj u v hu hv
      cases self.symm.trans hu
      obtain ⟨_,w,_,hw,_,_,lo,_⟩ := in_ j hj
      cases hv.symm.trans hw
      rw [size]; omega

/-- Size and alignment of each output section before the layout. `gone` has those that a merge has put into another, which have nothing left. -/
def packed (gone : Nat → Bool) (os : List OutSec) : List (Nat × Nat) := os.mapIdx fun i s => if gone i then (0,1) else (s.size.val,s.align.val)

/-- Address and size of each afterwards. -/
def laid (gone : Nat → Bool) (os : List OutSec) : List (Nat × Nat) := os.mapIdx fun i s => if gone i then (0,0) else (s.rva.val,s.size.val)

/-- What the steps before the layout leave. -/
structure Ready (page : Nat) (gone : Nat → Bool) (os : List OutSec) (order : List Nat) : Prop where
  page : ∃ n, page = 2^n
  aligns : ∀ s ∈ os, ∃ n, s.align.val = 2^n
  /-- No section has an address yet. -/
  fresh : ∀ s ∈ os, s.rva.val = 0
  once : order.Nodup
  /-- Sections with contents are in the image. -/
  all : ∀ i s, os[i]? = some s → s.size.val ≠ 0 → gone i = false → i ∈ order

private theorem power_max {a b m : Nat} (ha : ∃ n, a = 2^n) (hb : ∃ n, b = 2^n) (h : max a b ∣ m) : b ∣ m := by
  obtain ⟨n,rfl⟩ := ha
  obtain ⟨k,rfl⟩ := hb
  refine Nat.dvd_trans ?_ h
  rcases Nat.le_total (2^n) (2^k) with le | le
  · rw [Nat.max_eq_right le]
  · rw [Nat.max_eq_left le]
    exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp le)

/-- **Every section gets a multiple of its alignment, and those with contents are apart.** With `Packed.Sound.laid`, everything in them is. -/
theorem addresses_ok {page first last : Nat} {gone : Nat → Bool} {os os1 os2 : List OutSec} {order : List Nat} (ready : Ready page gone os order)
    (after : 0 < first) (run : Run page order os first os1 last) (filled : List.Forall₂ (Filled first) os1 os2) :
    List.Forall₂ Moved os os2 ∧
    (∀ (i n g : Nat), (packed gone os)[i]? = some (n,g) → ∃ a, (laid gone os2)[i]? = some (a,n) ∧ g ∣ a) ∧
    ((laid gone os2).Pairwise fun s t => s.2 ≠ 0 → t.2 ≠ 0 → s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) ∧
    (∀ i s, os2[i]? = some s → gone i = false → s.size.val ≠ 0 → first ≤ s.rva.val ∧ s.rva.val+s.size.val ≤ last) := by
  obtain ⟨len,out,in_,pairs,_⟩ := run.spec ready.once
  have len2 : os2.length = os.length := filled.length_eq.symm.trans len
  -- Those in the image keep what the first loop gave them.
  have kept : ∀ (i : Nat) (s t : OutSec), i ∈ order → os1[i]? = some s → os2[i]? = some t → t = s := by
    intro i s t mem hs ht
    obtain ⟨_,s',_,hs',_,_,lo,_⟩ := in_ i mem
    cases hs.symm.trans hs'
    obtain ⟨l1,e1⟩ := List.getElem?_eq_some_iff.mp hs
    obtain ⟨l2,e2⟩ := List.getElem?_eq_some_iff.mp ht
    have f := (List.forall₂_iff_get.mp filled).2 i l1 l2
    simp only [List.get_eq_getElem,e1,e2] at f
    unfold Filled at f
    rwa [ite_eq_right (by omega)] at f
  have each : ∀ (i : Nat) (s t : OutSec), os[i]? = some s → os2[i]? = some t → Moved s t ∧ s.align.val ∣ t.rva.val := by
    intro i s t hs ht
    have mem := List.mem_of_getElem? hs
    by_cases here : i ∈ order
    · obtain ⟨s',u,hs',hu,m,al,_⟩ := in_ i here
      cases hs.symm.trans hs'
      cases kept i u t here hu ht
      exact ⟨m,power_max ready.page (ready.aligns _ mem) al⟩
    · have h1 := (out i here).trans hs
      obtain ⟨l1,e1⟩ := List.getElem?_eq_some_iff.mp h1
      obtain ⟨l2,e2⟩ := List.getElem?_eq_some_iff.mp ht
      have f := (List.forall₂_iff_get.mp filled).2 i l1 l2
      simp only [List.get_eq_getElem,e1,e2] at f
      unfold Filled at f
      split at f
      · obtain ⟨m,al,_⟩ := f
        exact ⟨by unfold Moved; rw [m],al⟩
      · rw [f]
        exact ⟨.refl _,by rw [ready.fresh _ mem]; exact Nat.dvd_zero _⟩
  have back : ∀ (i : Nat) (t : OutSec), os2[i]? = some t → ∃ s, os[i]? = some s := fun i t h =>
    ⟨_,List.getElem?_eq_getElem (len2 ▸ (List.getElem?_eq_some_iff.mp h).1)⟩
  have inside : ∀ (i : Nat) (t : OutSec), os2[i]? = some t → gone i = false → t.size.val ≠ 0 → i ∈ order := fun i t h stays full => by
    obtain ⟨s,hs⟩ := back i t h
    have m := (each i s t hs h).1
    exact ready.all i s hs (by rw [m] at full; exact full) stays
  refine ⟨List.forall₂_iff_get.mpr ⟨len2.symm,fun i l l' => (each i _ _ (List.getElem?_eq_getElem l) (List.getElem?_eq_getElem l')).1⟩,?_,?_,?_⟩
  · intro i n g h
    simp only [packed,List.getElem?_mapIdx,Option.map_eq_some_iff] at h
    obtain ⟨s,hs,e⟩ := h
    have lt : i < os2.length := len2 ▸ (List.getElem?_eq_some_iff.mp hs).1
    have ht := List.getElem?_eq_getElem lt
    obtain ⟨m,al⟩ := each i s _ hs ht
    simp only [laid,List.getElem?_mapIdx,ht,Option.map_some]
    split at e <;> rename_i there <;> cases e
    · exact ⟨0,by simp [there],Nat.dvd_zero _⟩
    · refine ⟨_,?_,al⟩
      rw [ite_eq_right there,show os2[i].size = s.size by rw [m]]
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj lt full full'
    simp only [laid,List.length_mapIdx] at hi hj
    simp only [laid,List.getElem_mapIdx] at full full' ⊢
    split at full
    · exact (full rfl).elim
    rename_i si
    split at full'
    · exact (full' rfl).elim
    rename_i sj
    simp only [si,sj,Bool.false_eq_true,ite_false]
    have ii := inside i _ (List.getElem?_eq_getElem hi) (by simpa using si) full
    have jj := inside j _ (List.getElem?_eq_getElem hj) (by simpa using sj) full'
    obtain ⟨_,u,_,hu,_⟩ := in_ i ii
    obtain ⟨_,v,_,hv,_⟩ := in_ j jj
    have eu := kept i u _ ii hu (List.getElem?_eq_getElem hi)
    have ev := kept j v _ jj hv (List.getElem?_eq_getElem hj)
    rw [eu,ev]
    obtain ⟨p,hp,ep⟩ := List.getElem_of_mem ii
    obtain ⟨q,hq,eq⟩ := List.getElem_of_mem jj
    have order_ := List.pairwise_iff_getElem.mp pairs
    rcases Nat.lt_trichotomy p q with h | h | h
    · have := order_ p q hp hq h u v (ep ▸ hu) (eq ▸ hv)
      exact .inl this
    · subst h
      omega
    · have := order_ q p hq hp h v u (eq ▸ hv) (ep ▸ hu)
      exact .inr this
  · intro i t h stays full
    have mem := inside i t h stays full
    obtain ⟨_,u,_,hu,_,_,lo,hi⟩ := in_ i mem
    cases kept i u t mem hu h
    exact ⟨lo,hi⟩

#print axioms in_order
#print axioms empty_ok
#print axioms addresses_ok
end PeAddresses
