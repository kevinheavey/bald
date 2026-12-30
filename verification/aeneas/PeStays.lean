import PePlacements
import PeMoves
import LowestBit
import PartialLoop
import SliceParts

/-! Zero storage moves behind initialized data, but for empty sections that mark the end of a table. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_placements PartialLoop
open bald_pe_write_plan (Placement)
open PeMoves (Kept dropped added gave_up went_on)
open LowestBit (ones ones_none ones_step lowest)
namespace PeStays
-- The two overflow modes take different branches of some proofs.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The sections that have a place, from the block `at_` on: a bit for each. -/
def sections (at_ : Nat) : List (Std.U64 × Std.U32) → List Nat
  | [] => []
  | b :: rest => (ones b.1.val).map (64*at_+·) ++ sections (at_+1) rest

/-- What is in section `out` at `start` or behind goes up by `by_`, unless it stays. -/
def Risen (out : Std.U32) (start by_ : Nat) (stays : Bool) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = out ∧ start ≤ p.off.val ∧ stays = false → q = {p with off := q.off} ∧ q.off.val = p.off.val+by_) ∧ (¬(Kept p ∧ p.out = out ∧ start ≤ p.off.val ∧ stays = false) → q = p)

/-- The first `n` places are done. -/
def Done (out : Std.U32) (start by_ : Nat) (stays : Nat → Bool) (all : List Nat) (old : List Placement) (n : Nat) (new : List Placement) : Prop :=
  new.length = old.length ∧ ∀ j p, old[j]? = some p → ∃ q, new[j]? = some q ∧ Risen out start by_ (if j < n then (all[j]?).elim true stays else true) p q

variable {F : Type} {fn : core.ops.function.Fn F Std.Usize Bool} {f : F} {stays : Nat → Bool}

private theorem still (out : Std.U32) (start by_ : Nat) (p : Placement) : Risen out start by_ true p p := ⟨fun h => by simp at h,fun _ => rfl⟩

/-- One place more. -/
theorem Done.next {out : Std.U32} {start by_ : Nat} {all : List Nat} {old new : List Placement} {n s : Nat} {x y : Placement} (h : Done out start by_ stays all old n new)
    (at_ : all[n]? = some s) (here : new[n]? = some x) (goes : Risen out start by_ (stays s) x y) : Done out start by_ stays all old (n+1) (new.set n y) := by
  refine ⟨by simp [h.1],fun j p hj => ?_⟩
  obtain ⟨q,hq,risen⟩ := h.2 j p hj
  by_cases e : j = n
  · subst e
    rw [ite_eq_right (Nat.lt_irrefl _)] at risen
    obtain rfl : q = p := risen.2 (by simp)
    obtain rfl : q = x := Option.some.inj (hq.symm.trans here)
    exact ⟨y,by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hq).1],by simpa [at_] using goes⟩
  · refine ⟨q,by rw [List.getElem?_set_ne (Ne.symm e)]; exact hq,?_⟩
    by_cases lt : j < n
    · rwa [ite_eq_left lt,← ite_eq_left (show j < n+1 by omega) (t := (all[j]?).elim true stays) (e := true)] at risen
    · rwa [ite_eq_right lt,← ite_eq_right (show ¬j < n+1 by omega) (t := (all[j]?).elim true stays) (e := true)] at risen

/-- The sections of one block. -/
theorem block_ok (call : ∀ i, fn.call f i = ok (stays i.val)) (out : Std.U32) (start by_ : Std.U64) {all rest : List Nat} {old : List Placement} (v : alloc.vec.Vec Placement) (slot block : Std.Usize)
    (own : Std.U64) (room : 64*block.val+64 ≤ Std.Usize.max) (done : Done out start.val by_.val stays all old slot.val v.val) (left : all.drop slot.val = (ones own.val).map (64*block.val+·) ++ rest) :
    Gives (Placements.shift_but_loop0_loop0 fn v out start by_ f slot block own) fun r => match r.2.2 with
      | none => Done out start.val by_.val stays all old r.2.1.val r.1.val ∧ all.drop r.2.1.val = rest
      | some o => o ≠ some () := by
  unfold Placements.shift_but_loop0_loop0
  refine Gives.loops (fun x : alloc.vec.Vec Placement × Std.Usize × Std.U64 =>
    Done out start.val by_.val stays all old x.2.1.val x.1.val ∧ all.drop x.2.1.val = (ones x.2.2.val).map (64*block.val+·) ++ rest) ?_ ⟨done,left⟩
  intro ⟨v,slot,own⟩ ⟨done,left⟩
  unfold Placements.shift_but_loop0_loop0.body
  dsimp only at done left ⊢
  split
  · rename_i some_
    have some_ : own.val ≠ 0 := fun e => by simp [UScalar.eq_of_val_eq (show own.val = (0#u64 : Std.U64).val from e)] at some_
    obtain ⟨z,tz,small,top,low,c,sub,wsub,less⟩ := lowest own some_
    rw [ones_step small top low less,List.map_cons,List.cons_append] at left
    have here : all[slot.val]? = some (64*block.val+z) := by rw [← List.head?_drop,left]; rfl
    have on : all.drop (slot.val+1) = (ones (own &&& c).val).map (64*block.val+·) ++ rest := by rw [← List.tail_drop,left]; rfl
    refine Gives.step fun i h1 => Gives.step fun i1 h2 => Gives.step fun i2 h3 => Gives.step fun sec h4 => Gives.step fun i3 h5 => Gives.step fun own1 h6 => ?_
    obtain ⟨m,run,wrun,mv⟩ := Straight.timesSize block 64#usize (by simp; omega)
    have mv : m.val = 64*block.val := by rw [mv]; simp [Nat.mul_comm]
    first | rw [run] at h1 | rw [wrun] at h1
    obtain rfl := SliceParts.ok_same (show ok m = ok i from h1)
    obtain rfl := SliceParts.ok_same (show ok _ = ok i1 from h2)
    obtain rfl := SliceParts.ok_same (show ok _ = ok i2 from h3)
    obtain ⟨t,run',wrun',tv⟩ := Straight.plusSize m (UScalar.cast .Usize (core.num.U64.trailing_zeros own)) (by rw [mv,tz]; omega)
    have tv : t.val = 64*block.val+z := by rw [tv,mv,tz]
    first | rw [run'] at h4 | rw [wrun'] at h4
    obtain rfl := SliceParts.ok_same (show ok t = ok sec from h4)
    first | rw [sub] at h5 | rw [wsub] at h5
    obtain rfl := SliceParts.ok_same (show ok c = ok i3 from h5)
    obtain rfl := SliceParts.ok_same (show ok _ = ok own1 from h6)
    refine Gives.step fun ⟨x,back⟩ h7 => Gives.step fun slot1 h8 => ?_
    obtain ⟨hx,set_⟩ := got_mut _ h7
    dsimp only at hx set_
    have sv : slot1.val = slot.val+1 := by
      obtain ⟨w,run'',wrun'',wv⟩ := Straight.plusSize slot 1#usize (by
        have := (List.getElem?_eq_some_iff.mp hx).1
        have := v.property
        simp; omega)
      first | rw [run''] at h8 | rw [wrun''] at h8
      obtain rfl := SliceParts.ok_same (show ok w = ok slot1 from h8)
      simpa using wv
    have go : ∀ y, Risen out start.val by_.val (stays t.val) x y → Done out start.val by_.val stays all old slot1.val (back y).val ∧ all.drop slot1.val = (ones (own &&& c).val).map (64*block.val+·) ++ rest := fun y g => by
      rw [sv,set_]
      exact ⟨done.next here hx (tv ▸ g),on⟩
    -- It stays as it is.
    have same : ¬(Kept x ∧ x.out = out ∧ start.val ≤ x.off.val ∧ stays t.val = false) → Done out start.val by_.val stays all old slot1.val (back x).val ∧
        all.drop slot1.val = (ones (own &&& c).val).map (64*block.val+·) ++ rest := fun no => go x ⟨fun yes => (no yes).elim,fun _ => rfl⟩
    obtain ⟨b,run'',kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases SliceParts.ok_same (run''.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret (same fun h => kept_.mp gone h.1)
    · rename_i kept
      have kept : Kept x := Classical.not_not.mp fun h => kept (kept_.mpr h)
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out out) fun s hs => ?_
      have hs : decide (x.out = out) = s := SliceParts.ok_same hs
      split
      · rename_i in_
        have in_ : x.out = out := by simpa [← hs] using in_
        split
        · rename_i behind
          refine Gives.step fun st hst => ?_
          obtain rfl := SliceParts.ok_same ((call t).symm.trans hst)
          split
          · rename_i yes
            exact Gives.ret (same fun h => by rw [yes] at h; simp at h)
          · rename_i no
            refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
            split
            · rename_i a
              cases went_on went
              have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
              exact Gives.ret (go {x with off := a} ⟨fun _ => ⟨rfl,sum⟩,fun not => (not ⟨kept,in_,behind,by simpa using no⟩).elim⟩)
            · exact Gives.step fun _ up => Gives.ret (gave_up up)
        · rename_i before
          exact Gives.ret (same fun h => before h.2.2.1)
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret (same fun h => other h.2.1)
  · rename_i none_
    have none_ : own.val = 0 := by simpa using none_
    rw [none_,ones_none] at left
    exact Gives.ret ⟨done,by simpa using left⟩

private theorem next_ok {α : Type} (s : Slice α) (i : Nat) (n : Std.Usize) (room : s.val.length < Std.Usize.max) (same : n.val = i) :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter α) ⟨⟨s,i⟩,n⟩) fun r =>
      (r.1 = none ∧ s.val.drop i = []) ∨ ∃ (a : α) (m : Std.Usize), r = (some (n,a),⟨⟨s,i+1⟩,m⟩) ∧ m.val = i+1 ∧ s.val[i]? = some a := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next
  refine Gives.step (m := core.slice.iter.IteratorSliceIter.next ⟨s,i⟩) fun ⟨o,it⟩ h => ?_
  unfold core.slice.iter.IteratorSliceIter.next at h
  split at h
  · rename_i lt
    have lt : i < s.val.length := by simpa [Slice.len] using lt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (SliceParts.ok_same h)
    refine Gives.step fun m h2 => Gives.ret (.inr ⟨_,m,rfl,?_,?_⟩)
    · obtain ⟨w,run,wrun,wv⟩ := Straight.plusSize n 1#usize (by simp; omega)
      first | rw [run] at h2 | rw [wrun] at h2
      obtain rfl := SliceParts.ok_same (show ok w = ok m from h2)
      simpa [same] using wv
    · rw [List.getElem?_eq_getElem lt]; exact congrArg some (Slice.getElem_Nat_eq s i (by simpa [Slice.length] using lt)).symm
  · rename_i ge
    have ge : ¬i < s.val.length := by simpa [Slice.len] using ge
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (SliceParts.ok_same h)
    exact Gives.ret (.inl ⟨rfl,List.drop_eq_nil_iff.mpr (by omega)⟩)

private theorem sections_drop (l : List (Std.U64 × Std.U32)) (i : Nat) {b : Std.U64 × Std.U32} (h : l[i]? = some b) :
    sections i (l.drop i) = (ones b.1.val).map (64*i+·) ++ sections (i+1) (l.drop (i+1)) := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp h).1,(List.getElem?_eq_some_iff.mp h).2]
  rfl

/-- **All behind `start` goes up, but for what stays.** `sections` are the numbers of the sections with a place, in the order of the places. The program can't have so many blocks
that a section's number is too large. -/
theorem shift_but_ok (call : ∀ i, fn.call f i = ok (stays i.val)) (p : Placements) (out : Std.U32) (start by_ : Std.U64) (room : 64*p.slots.blocks.val.length+64 ≤ Std.Usize.max) :
    Gives (p.shift_but fn out start by_ f) fun r => r.1 = some () → r.2.slots = p.slots ∧ r.2.collected = p.collected ∧ r.2.stored.val.length = p.stored.val.length ∧
      ∀ (j : Nat) (x : Placement), p.stored.val[j]? = some x → ∃ y, r.2.stored.val[j]? = some y ∧ Risen out start.val by_.val (((sections 0 p.slots.blocks.val)[j]?).elim true stays) x y := by
  let all := sections 0 p.slots.blocks.val
  have loops_ : Gives (Placements.shift_but_loop0 fn ⟨⟨p.slots.blocks.deref,0⟩,0#usize⟩ p.stored out start by_ f 0#usize) fun r => r.1 = some () →
      ∃ n, Done out start.val by_.val stays all p.stored.val n r.2.val ∧ all.length ≤ n := by
    unfold Placements.shift_but_loop0
    refine Gives.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.U64 × Std.U32)) × alloc.vec.Vec Placement × Std.Usize =>
      ∃ i m, x.1 = ⟨⟨p.slots.blocks.deref,i⟩,m⟩ ∧ m.val = i ∧ Done out start.val by_.val stays all p.stored.val x.2.2.val x.2.1.val ∧
        all.drop x.2.2.val = sections i (p.slots.blocks.val.drop i)) ?_ ⟨0,0#usize,rfl,rfl,⟨rfl,fun j x h => ⟨x,h,still ..⟩⟩,rfl⟩
    rintro ⟨it,v,slot⟩ ⟨i,m,rfl,mv,done,left⟩
    unfold Placements.shift_but_loop0.body
    have deref_ : p.slots.blocks.deref.val = p.slots.blocks.val := Slice.from_val _ _
    dsimp only at done left ⊢
    refine Gives.step fun ⟨o,it1⟩ h => ?_
    rcases next_ok _ i m (by rw [deref_]; omega) mv _ h with ⟨e,none_⟩ | ⟨⟨own,before⟩,m1,e,mv1,at_⟩
    · obtain rfl : o = none := e
      rw [deref_] at none_
      rw [none_] at left
      exact Gives.ret fun _ => ⟨slot.val,done,List.drop_eq_nil_iff.mp left⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      rw [deref_] at at_
      rw [sections_drop _ _ at_] at left
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      refine Gives.step fun ⟨v1,slot1,o1⟩ h2 => ?_
      have one := block_ok call out start by_ v slot m own (by omega) done (by rw [mv]; exact left) _ h2
      cases o1 with
      | none => exact Gives.ret ⟨i+1,m1,rfl,mv1,one.1,one.2⟩
      | some o2 => exact Gives.ret fun some_ => (one some_).elim
  unfold Placements.shift_but
  refine Gives.step fun it h1 => Gives.step fun e h2 => ?_
  obtain rfl := SliceParts.ok_same (show ok (⟨p.slots.blocks.deref,0⟩ : core.slice.iter.Iter _) = ok it from h1)
  obtain rfl := SliceParts.ok_same (show ok (⟨⟨p.slots.blocks.deref,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) = ok e from h2)
  refine Gives.step fun ⟨o,v⟩ h3 => Gives.ret fun some_ => ⟨rfl,rfl,?_⟩
  obtain ⟨n,done,whole⟩ := loops_ _ h3 some_
  refine ⟨done.1,fun j x hj => ?_⟩
  obtain ⟨y,hy,risen⟩ := done.2 j x hj
  refine ⟨y,hy,?_⟩
  by_cases lt : j < n
  · rwa [ite_eq_left lt] at risen
  · rw [ite_eq_right lt] at risen
    rw [show (sections 0 p.slots.blocks.val)[j]? = none from List.getElem?_eq_none (by change all.length ≤ j; omega)]
    exact risen

#print axioms block_ok
#print axioms shift_but_ok
end PeStays
