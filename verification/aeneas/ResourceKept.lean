import ResourceKeys
import ResourceStrings

/-! The merge keeps the first resource of each key. Another with that key is a repeated default manifest, a block of strings that is joined, or a clash. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs ResourceKeys ResourceStrings
open PeLink.Meaning (Link)
namespace ResourceKept
set_option linter.unusedSimpArgs false

theorem key_at {pieces : List merge.Piece} {i : Std.Usize} {p : merge.Piece} (h : pieces[i.val]? = some p) : keyAt pieces i = key p := by
  simp [keyAt,h]

/-- The manifest that every MinGW program gets. -/
structure Default (p : merge.Piece) : Prop where
  typ : p.typ = .Id 24#u32
  titled : p.name = .Id 1#u32
  language : p.language = 0#u32

theorem is_run (n : names.Name) (v : Std.U32) : ∃ b, merge.is n v = ok b ∧ (b = true ↔ n = .Id v) := by
  unfold merge.is
  cases n with
  | String _ => exact ⟨false,rfl,by simp⟩
  | Id id => exact ⟨_,rfl,by simp⟩

theorem manifest_run (p : merge.Piece) : ∃ b, merge.manifest p = ok b ∧ (b = true ↔ p.typ = .Id 24#u32 ∧ p.name = .Id 1#u32) := by
  unfold merge.manifest
  obtain ⟨b,run,is⟩ := is_run p.typ 24#u32
  simp only [run,bind_ok]
  cases b with
  | false => exact ⟨false,by simp,by simp at is ⊢; exact fun h => absurd h is⟩
  | true =>
    obtain ⟨c,run,is'⟩ := is_run p.name 1#u32
    exact ⟨c,by simpa using run,by rw [is']; simp [is.mp rfl]⟩

/-- `left` is what `k` has so far. -/
def Has (pieces : List merge.Piece) (k : merge.Kept) (left : List Std.U8) : Prop :=
  match k.joined with | some b => left = b.val | none => ∃ p, pieces[k.first.val]? = some p ∧ left = p.data.val

theorem repeat_ok {k k1 : merge.Kept} {pieces : Slice merge.Piece} {rules : merge.Rules} {p : merge.Piece} (h : merge.repeat k pieces rules p = ok (true,k1)) :
    k1.first = k.first ∧ (k1.joined = k.joined ∧ Default p ∨ rules.gnu = true ∧ p.typ = .Id 6#u32 ∧
      ∃ (left : Slice Std.U8) (b : alloc.vec.Vec Std.U8), Has pieces.val k left.val ∧ strings.merge_strings left p.data = ok (some b) ∧ k1.joined = some b) := by
  obtain ⟨m,man,isman⟩ := manifest_run p
  obtain ⟨six,table,istable⟩ := is_run p.typ 6#u32
  have join : (do
      let (o,joined) ← match k.joined with
        | none => do
          let p1 ← Slice.index_usize pieces k.first
          let joined1 ← strings.merge_strings p1.data p.data
          ok (none,joined1)
        | some block => do
          let s := alloc.vec.Vec.deref block
          let joined1 ← strings.merge_strings s p.data
          ok (k.joined,joined1)
      match joined with
      | none => ok (false,{ k with joined := o })
      | some _ => ok (true,{ k with joined })) = ok (true,k1) → rules.gnu = true → six = true → k1.first = k.first ∧ (k1.joined = k.joined ∧ Default p ∨ rules.gnu = true ∧ p.typ = .Id 6#u32 ∧
      ∃ (left : Slice Std.U8) (b : alloc.vec.Vec Std.U8), Has pieces.val k left.val ∧ strings.merge_strings left p.data = ok (some b) ∧ k1.joined = some b) := by
    intro h gnu is6
    obtain ⟨⟨o,joined⟩,run,h⟩ := got h
    cases joined with
    | none => simp at h
    | some b =>
      simp at h
      subst h
      refine ⟨rfl,.inr ⟨gnu,istable.mp is6,?_⟩⟩
      cases kj : k.joined with
      | none =>
        rw [kj] at run
        obtain ⟨p1,at_,run⟩ := got run
        obtain ⟨j,run',run⟩ := got run
        simp at run
        exact ⟨p1.data,b,by unfold Has; rw [kj]; exact ⟨p1,indexed at_,rfl⟩,by rw [run',run.2],rfl⟩
      | some block =>
        rw [kj] at run
        obtain ⟨j,run',run⟩ := got run
        simp at run
        exact ⟨alloc.vec.Vec.deref block,b,by unfold Has; rw [kj]; simp [alloc.vec.Vec.deref],by rw [run',run.2],rfl⟩
  have default : p.language = 0#u32 → m = true → ok (true,k) = ok (true,k1) → k1.first = k.first ∧ (k1.joined = k.joined ∧ Default p ∨ rules.gnu = true ∧ p.typ = .Id 6#u32 ∧
      ∃ (left : Slice Std.U8) (b : alloc.vec.Vec Std.U8), Has pieces.val k left.val ∧ strings.merge_strings left p.data = ok (some b) ∧ k1.joined = some b) := by
    intro zero is h
    simp at h
    subst h
    exact ⟨rfl,.inl ⟨rfl,(isman.mp is).1,(isman.mp is).2,zero⟩⟩
  unfold merge.repeat at h
  simp only [man,table,bind_ok] at h
  split at h
  next gnu =>
    split at h
    next zero =>
      split at h
      next is => exact default zero is h
      next => split at h
              next is => exact join h gnu is
              next => simp at h
    next =>
      split at h
      next is => exact join h gnu is
      next => simp at h
  next gnu =>
    split at h
    next =>
      split at h
      next zero =>
        split at h
        next is => exact default zero is h
        next => simp at h
      next => simp at h
    next => simp at h

/-- The strings of the pieces of `os` with one key are those of `b`. -/
structure Block (pieces : List merge.Piece) (os : List Std.Usize) (k : List (List Nat)) (b : List Std.U8) (ss : List (List UInt8)) : Prop where
  is : Link.strings 16 (bytes b) = some ss
  parts : ∀ o ∈ os, keyAt pieces o = k → ∃ p ps, pieces[o.val]? = some p ∧ Link.strings 16 (bytes p.data.val) = some ps ∧ ∀ i, ps.getD i [] = [] ∨ ps.getD i [] = ss.getD i []
  reached : ∀ i, ss.getD i [] = [] ∨ ∃ o ∈ os, ∃ p ps, keyAt pieces o = k ∧ pieces[o.val]? = some p ∧ Link.strings 16 (bytes p.data.val) = some ps ∧ ps.getD i [] = ss.getD i []

/-- What a key keeps, after the pieces `os`. -/
structure Stands (pieces : List merge.Piece) (rules : merge.Rules) (os : List Std.Usize) (k : merge.Kept) : Prop where
  first : k.first ∈ os
  alone : k.joined = none → ∀ o ∈ os, keyAt pieces o = keyAt pieces k.first → o = k.first ∨ ∃ p, pieces[o.val]? = some p ∧ Default p
  joined : ∀ b, k.joined = some b → rules.gnu = true ∧ (∃ p, pieces[k.first.val]? = some p ∧ p.typ = .Id 6#u32) ∧ ∃ ss, Block pieces os (keyAt pieces k.first) b.val ss

theorem Stands.other {pieces : List merge.Piece} {rules : merge.Rules} {os : List Std.Usize} {k : merge.Kept} (h : Stands pieces rules os k) {o : Std.Usize}
    (ne : keyAt pieces o ≠ keyAt pieces k.first) : Stands pieces rules (os ++ [o]) k where
  first := List.mem_append_left _ h.first
  alone := fun none_ x mem same => by
    rcases List.mem_append.mp mem with mem | mem
    · exact h.alone none_ x mem same
    · rw [List.mem_singleton.mp mem] at same; exact absurd same ne
  joined := fun b some_ => by
    obtain ⟨gnu,typ,ss,is,parts,reached⟩ := h.joined b some_
    refine ⟨gnu,typ,ss,is,fun x mem same => ?_,fun i => (reached i).imp id fun ⟨x,mem,rest⟩ => ⟨x,List.mem_append_left _ mem,rest⟩⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact parts x mem same
    · rw [List.mem_singleton.mp mem] at same; exact absurd same ne

theorem Stands.again {pieces : Slice merge.Piece} {rules : merge.Rules} {os : List Std.Usize} {k k1 : merge.Kept} (h : Stands pieces.val rules os k) {o : Std.Usize}
    {p : merge.Piece} (at_ : pieces.val[o.val]? = some p) (same : keyAt pieces.val o = keyAt pieces.val k.first) (run : merge.repeat k pieces rules p = ok (true,k1)) :
    Stands pieces.val rules (os ++ [o]) k1 := by
  obtain ⟨first,⟨joined,d⟩ | ⟨gnu,typ,left,b,has,join,joined⟩⟩ := repeat_ok run
  · refine ⟨by rw [first]; exact List.mem_append_left _ h.first,fun none_ x mem eq => ?_,fun b some_ => ?_⟩
    · rw [first] at eq ⊢
      rcases List.mem_append.mp mem with mem | mem
      · exact h.alone (by rw [← joined]; exact none_) x mem eq
      · rw [List.mem_singleton.mp mem]; exact .inr ⟨p,at_,d⟩
    · obtain ⟨_,⟨q,hq,tq⟩,_⟩ := h.joined b (by rw [← joined]; exact some_)
      have := (key_inj ((key_at at_).symm.trans (same.trans (key_at hq)))).1
      rw [d.typ,tq] at this
      simp at this
  · obtain ⟨xs,ys,zs,sx,sy,sz,j⟩ := merge_joins join
    refine ⟨by rw [first]; exact List.mem_append_left _ h.first,fun none_ => by rw [joined] at none_; simp at none_,fun b' some_ => ?_⟩
    rw [joined] at some_
    cases some_
    -- Whether it is the first piece or a joined block, what was there has the strings of all pieces before.
    have before : Block pieces.val os (keyAt pieces.val k.first) left.val xs := by
      unfold Has at has
      cases kj : k.joined with
      | some b0 =>
        rw [kj] at has
        obtain ⟨_,_,ss,block⟩ := h.joined b0 kj
        obtain rfl : ss = xs := by have := block.is; rw [← has,sx] at this; exact (Option.some.inj this).symm
        rw [has]; exact block
      | none =>
        rw [kj] at has
        obtain ⟨q,hq,is⟩ := has
        refine ⟨sx,fun x mem eq => ?_,fun i => .inr ⟨k.first,h.first,q,xs,rfl,hq,by rw [← is]; exact sx,rfl⟩⟩
        rcases h.alone kj x mem eq with rfl | ⟨r,hr,d⟩
        · exact ⟨q,xs,hq,by rw [← is]; exact sx,fun i => .inr rfl⟩
        · have := (key_inj ((key_at hr).symm.trans ((eq.trans same.symm).trans (key_at at_)))).1
          rw [d.typ,typ] at this
          simp at this
    rw [first]
    obtain ⟨q,hq,_⟩ : ∃ q, pieces.val[k.first.val]? = some q ∧ True := by
      unfold Has at has
      cases kj : k.joined with
      | some b0 => obtain ⟨_,⟨q,hq,_⟩,_⟩ := h.joined b0 kj; exact ⟨q,hq,trivial⟩
      | none => rw [kj] at has; obtain ⟨q,hq,_⟩ := has; exact ⟨q,hq,trivial⟩
    refine ⟨gnu,⟨q,hq,by rw [← typ]; exact ((key_inj ((key_at at_).symm.trans (same.trans (key_at hq)))).1).symm⟩,zs,sz,fun x mem eq => ?_,fun i => ?_⟩
    · rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨r,ps,hr,sr,of⟩ := before.parts x mem eq
        refine ⟨r,ps,hr,sr,fun i => (of i).elim .inl fun e => ?_⟩
        by_cases hx : xs.getD i [] = []
        · exact .inl (e.trans hx)
        · rw [j.has i,ite_eq_right hx]; exact .inr e
      · rw [List.mem_singleton.mp mem]
        refine ⟨p,ys,at_,sy,fun i => ?_⟩
        rw [j.has i]
        by_cases hy : ys.getD i [] = []
        · exact .inl hy
        · refine .inr ?_
          split
          · rfl
          · next hx => exact (j.same i hx hy).symm
    · rw [j.has i]
      split
      next hx => exact .inr ⟨o,by simp,p,ys,same,at_,sy,rfl⟩
      next hx =>
        rcases before.reached i with e | ⟨x,mem,r,ps,eq,hr,sr,is⟩
        · exact absurd e hx
        · exact .inr ⟨x,List.mem_append_left _ mem,r,ps,eq,hr,sr,is⟩

/-- What the loop has after the pieces `os`, if none clashed. -/
structure State (pieces : List merge.Piece) (rules : merge.Rules) (os : List Std.Usize) (kept : List merge.Kept) : Prop where
  stands : ∀ k ∈ kept, Stands pieces rules os k
  covers : ∀ o ∈ os, ∃ k ∈ kept, keyAt pieces k.first = keyAt pieces o
  order : kept.Pairwise fun k l => keyAt pieces k.first < keyAt pieces l.first

theorem follows_run {kept : Slice merge.Kept} {pieces : Slice merge.Piece} {p : merge.Piece} {b : Bool} (h : merge.follows kept pieces p = ok b) :
    match b with
    | true => ∃ init last, kept.val = init ++ [last] ∧ ∃ q, pieces.val[last.first.val]? = some q ∧ key q = key p
    | false => kept.val = [] ∨ ∃ init last, kept.val = init ++ [last] ∧ ∃ q, pieces.val[last.first.val]? = some q ∧ key q ≠ key p := by
  unfold merge.follows at h
  rcases List.eq_nil_or_concat kept.val with nil | ⟨init,last,is⟩
  · simp [core.slice.Slice.is_empty,Slice.length,nil] at h
    subst h
    exact .inl nil
  · have is : kept.val = init ++ [last] := by simpa using is
    have pos : kept.val.length = init.length+1 := by rw [is]; simp
    simp only [core.slice.Slice.is_empty,Slice.length,pos,bind_ok] at h
    simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,decide_false,Bool.false_eq_true,ite_false] at h
    obtain ⟨i,sub,h⟩ := got h
    obtain ⟨k,at_,h⟩ := got h
    obtain ⟨q,hq,h⟩ := got h
    obtain ⟨o,cmp,h⟩ := got h
    obtain ⟨j,sub',wsub,iv⟩ := Straight.minusSize kept.len 1#usize (by simp [Slice.length,pos])
    simp only [sub',wsub,lift,ok.injEq] at sub
    subst sub
    have iv : j.val = init.length := by simp [Slice.length,pos] at iv; omega
    have kl : k = last := by have := indexed at_; rw [iv,is] at this; simpa using this.symm
    subst kl
    obtain ⟨o',cmp',tells⟩ := by_key_says q p
    rw [cmp'] at cmp
    simp only [ok.injEq] at cmp
    subst cmp
    cases o' with
    | lt => simp at h; subst h; exact .inr ⟨init,k,is,q,indexed hq,ne_of_lt tells⟩
    | eq => simp at h; subst h; exact ⟨init,k,is,q,indexed hq,tells⟩
    | gt => simp at h; subst h; exact .inr ⟨init,k,is,q,indexed hq,(ne_of_lt tells).symm⟩

private theorem last_at {kept : alloc.vec.Vec merge.Kept} {last : Std.Usize} {k : merge.Kept} {back : merge.Kept → alloc.vec.Vec merge.Kept}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice merge.Kept) kept last = ok (k,back)) :
    kept.val[last.val]? = some k ∧ ∀ k1, (back k1).val = kept.val.set last.val k1 := by
  simp only [alloc.vec.Vec.index_mut_slice_index] at h
  have inside : last.val < kept.val.length := by
    have h := h
    unfold alloc.vec.Vec.index_mut_usize at h
    obtain ⟨x,at_,_⟩ := got h
    exact (List.getElem?_eq_some_iff.mp (indexed at_)).1
  obtain ⟨⟨x,f⟩,run,e1,e2⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec kept last inside)
  rw [run] at h
  simp only [ok.injEq,Prod.mk.injEq] at h e1 e2
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨by rw [List.getElem?_eq_getElem inside]; simp [e1],fun k1 => by simp [e2]⟩

set_option maxHeartbeats 1000000 in
private theorem first_loop (pieces : Slice merge.Piece) (rules : merge.Rules) (order : Slice Std.Usize) (sorted : order.val.Pairwise fun i j => keyAt pieces.val i ≤ keyAt pieces.val j)
    (n : Nat) : ∀ (i m : Std.Usize) (clashes clashes' : alloc.vec.Vec (Std.Usize × Std.Usize)) (kept kept' : alloc.vec.Vec merge.Kept), m.val = order.val.length →
      order.val.length-i.val = n → i.val ≤ order.val.length → merge.first_of_each_loop ⟨i,m⟩ pieces rules order clashes kept = ok (kept',clashes') →
      ∃ more, clashes'.val = clashes.val ++ more ∧ (more = [] → State pieces.val rules (order.val.take i.val) kept.val → State pieces.val rules order.val kept'.val) := by
  induction n with
  | zero =>
    intro i m clashes clashes' kept kept' mv left le h
    unfold merge.first_of_each_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [merge.first_of_each_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair] at run
    simp only [ok.injEq] at run
    subst run
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨[],by simp,fun _ s => by rwa [List.take_of_length_le (by omega)] at s⟩
  | succ n ih =>
    intro i m clashes clashes' kept kept' mv left le h
    unfold merge.first_of_each_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i m (by omega)
    simp only [merge.first_of_each_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨o,ho,run⟩ := got run
    obtain ⟨p,hp,run⟩ := got run
    obtain ⟨b,follows,run⟩ := got run
    have ho := indexed ho
    have hp := indexed hp
    have lt : i.val < order.val.length := by omega
    have grown : order.val.take j.val = order.val.take i.val ++ [o] := by
      rw [jv,List.take_add_one,ho]; rfl
    have above : ∀ x ∈ order.val.take i.val, keyAt pieces.val x ≤ keyAt pieces.val o := by
      intro x mem
      have pw := sorted.sublist (List.take_sublist j.val _)
      rw [grown] at pw
      exact (List.pairwise_append.mp pw).2.2 x mem o (by simp)
    have view : (alloc.vec.Vec.deref kept).val = kept.val := by simp [alloc.vec.Vec.deref]
    have told := follows_run follows
    cases b with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at run
      obtain ⟨kept1,push,run⟩ := got run
      simp only [ok.injEq] at run
      subst run
      obtain ⟨more,eq,goes⟩ := ih j m clashes clashes' kept1 kept' mv (by omega) (by omega) h
      refine ⟨more,eq,fun none_ s => goes none_ ?_⟩
      rw [grown,pushed push]
      -- The new key is above all others.
      have new : ∀ k ∈ kept.val, keyAt pieces.val k.first < keyAt pieces.val o := by
        intro k mem
        rw [view] at told
        rcases told with nil | ⟨init,last,is,q,hq,ne⟩
        · rw [nil] at mem; cases mem
        · have top : keyAt pieces.val last.first < keyAt pieces.val o := by
            refine lt_of_le_of_ne (above _ (s.stands last (by rw [is]; simp)).first) ?_
            rw [key_at hq,key_at hp]; exact ne
          rw [is] at mem
          rcases List.mem_append.mp mem with mem | mem
          · have pw := s.order
            rw [is] at pw
            exact lt_trans ((List.pairwise_append.mp pw).2.2 k mem last (by simp)) top
          · rw [List.mem_singleton.mp mem]; exact top
      refine ⟨fun k mem => ?_,fun x mem => ?_,?_⟩
      · rcases List.mem_append.mp mem with mem | mem
        · exact (s.stands k mem).other (ne_of_gt (new k mem))
        · obtain rfl := List.mem_singleton.mp mem
          refine ⟨by simp,fun _ x mem' eq => ?_,fun b some_ => by simp at some_⟩
          rcases List.mem_append.mp mem' with mem' | mem'
          · obtain ⟨k,hk,e⟩ := s.covers x mem'
            exact absurd (e.trans eq) (ne_of_lt (new k hk))
          · exact .inl (List.mem_singleton.mp mem')
      · rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨k,hk,e⟩ := s.covers x mem
          exact ⟨k,List.mem_append_left _ hk,e⟩
        · exact ⟨⟨o,none⟩,by simp,by rw [List.mem_singleton.mp mem]⟩
      · exact List.pairwise_append.mpr ⟨s.order,by simp,fun k hk l hl => by rw [List.mem_singleton.mp hl]; exact new k hk⟩
    | true =>
      simp only [ite_true] at run
      obtain ⟨last,sub,run⟩ := got run
      obtain ⟨⟨k,back⟩,cut,run⟩ := got run
      obtain ⟨⟨b1,k1⟩,rep,run⟩ := got run
      obtain ⟨hk,set⟩ := last_at cut
      cases b1 with
      | false =>
        obtain ⟨k2,_,run⟩ := got run
        obtain ⟨clashes1,push,run⟩ := got run
        simp only [ok.injEq] at run
        subst run
        obtain ⟨more,eq,_⟩ := ih j m clashes1 clashes' _ kept' mv (by omega) (by omega) h
        exact ⟨[(o,k2.first)] ++ more,by rw [eq,pushed push,List.append_assoc],fun none_ => by simp at none_⟩
      | true =>
        simp at run
        subst run
        obtain ⟨more,eq,goes⟩ := ih j m clashes clashes' _ kept' mv (by omega) (by omega) h
        refine ⟨more,eq,fun none_ s => goes none_ ?_⟩
        obtain ⟨init,l,is,q,hq,same⟩ := told
        rw [view] at is
        have at_ : last.val = init.length := by
          obtain ⟨x,sub',wsub,iv⟩ := Straight.minusSize kept.len 1#usize (by simp [is])
          simp only [sub',wsub,lift,ok.injEq] at sub
          subst sub
          simp [is] at iv; omega
        obtain rfl : k = l := by rw [at_,is] at hk; simpa using hk.symm
        have same : keyAt pieces.val o = keyAt pieces.val k.first := by rw [key_at hq,key_at hp]; exact same.symm
        have first := (repeat_ok rep).1
        have now : (back k1).val = init ++ [k1] := by rw [set,at_,is]; simp
        rw [grown,now]
        have pw := s.order
        rw [is] at pw
        have pw := List.pairwise_append.mp pw
        refine ⟨fun x mem => ?_,fun x mem => ?_,?_⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact (s.stands x (by rw [is]; exact List.mem_append_left _ mem)).other (by rw [same]; exact ne_of_gt (pw.2.2 x mem k (by simp)))
          · rw [List.mem_singleton.mp mem]; exact (s.stands k (by rw [is]; simp)).again hp same rep
        · rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨y,hy,e⟩ := s.covers x mem
            rw [is] at hy
            rcases List.mem_append.mp hy with hy | hy
            · exact ⟨y,List.mem_append_left _ hy,e⟩
            · rw [List.mem_singleton.mp hy] at e; exact ⟨k1,by simp,by rw [first]; exact e⟩
          · exact ⟨k1,by simp,by rw [first,List.mem_singleton.mp mem]; exact same.symm⟩
        · refine List.pairwise_append.mpr ⟨pw.1,by simp,fun x hx l hl => ?_⟩
          rw [List.mem_singleton.mp hl,first]; exact pw.2.2 x hx k (by simp)

/-- **The first of each key is kept**, if nothing clashes. -/
theorem first_run {pieces : Slice merge.Piece} {rules : merge.Rules} {order : Slice Std.Usize} {clashes : alloc.vec.Vec (Std.Usize × Std.Usize)} {kept : alloc.vec.Vec merge.Kept}
    (sorted : order.val.Pairwise fun i j => keyAt pieces.val i ≤ keyAt pieces.val j)
    (h : merge.first_of_each pieces rules order (alloc.vec.Vec.new _) = ok (kept,clashes)) (none_ : clashes.val = []) : State pieces.val rules order.val kept.val := by
  unfold merge.first_of_each at h
  obtain ⟨more,eq,goes⟩ := first_loop pieces rules order sorted _ 0#usize order.len _ _ _ _ (by simp) rfl (by simp) h
  refine goes (by rw [none_] at eq; simp at eq; exact eq) ?_
  simp only [show (0#usize : Std.Usize).val = 0 from rfl,List.take_zero]
  exact ⟨by simp,by simp,by simp⟩

#print axioms repeat_ok
#print axioms first_run
end ResourceKept
