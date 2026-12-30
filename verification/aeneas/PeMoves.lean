import PePlacements
import EachMut
import SliceParts


/-! What moves with an output section: the offsets of all that is in it. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_placements PartialLoop EachMut
open bald_pe_write_plan (Placement)
namespace PeMoves

/-- The image has it. -/
def Kept (p : Placement) : Prop := p.disposition = .Retained

/-- What is in section `out` at `start` or behind goes up by `by_`. -/
def Shifted (out : Std.U32) (start by_ : Nat) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = out ∧ start ≤ p.off.val → q = {p with off := q.off} ∧ q.off.val = p.off.val+by_) ∧ (¬(Kept p ∧ p.out = out ∧ start ≤ p.off.val) → q = p)

/-- What is in section `source` goes to the offset `by_` in `target`. -/
def Joined (source target : Std.U32) (by_ : Nat) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = source → q = {p with out := target, off := q.off} ∧ q.off.val = p.off.val+by_) ∧ (¬(Kept p ∧ p.out = source) → q = p)

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem dropped (p : Placement) : ∃ b, p.dropped = ok b ∧ (b = true ↔ ¬Kept p) := by
  unfold Placement.dropped Kept
  cases h : p.disposition
  · exact ⟨false,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq],by simp⟩
  all_goals exact ⟨true,by simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq]; decide,by simp⟩

theorem added {a b x : Std.U64} (h : Std.U64.checked_add a b = some x) : x.val = a.val+b.val := by
  have s := Std.U64.checked_add_bv_spec a b
  rw [h] at s
  exact s.2.1

theorem gave_up {e : Option Never} {r : Option Unit} (h : core.option.FromResidual.from_residual Unit e = ok r) : r ≠ some () := by
  cases e with
  | some n => cases n
  | none => rintro rfl; simp [core.option.FromResidual.from_residual] at h

theorem went_on {α : Type} {o : Option α} {x : α} (h : core.option.Try.branch o = ok (.Continue x)) : o = some x := by
  cases o <;> simp_all [core.option.Try.branch]

/-- **All behind a place goes up.** -/
theorem shift_ok (p : Placements) (out : Std.U32) (start by_ : Std.U64) :
    Gives (p.shift out start by_) fun r => r.1 = some () → List.Forall₂ (Shifted out start.val by_.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.shift
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Shifted out start.val by_.val) ?_ _ hr some_
  intro i back
  unfold Placements.shift_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h.1).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out out) fun s hs => ?_
      have hs : decide (x.out = out) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = out := by simpa [← hs] using same
        split
        · rename_i behind
          refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
          split
          · rename_i a
            cases went_on went
            have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
            exact Gives.ret ⟨x,{x with off := a},rfl,⟨fun _ => ⟨rfl,sum⟩,fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same,behind⟩).elim⟩,rfl⟩
          · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim
        · rename_i before
          exact Gives.ret ⟨x,x,rfl,⟨fun h => (before h.2.2).elim,fun _ => rfl⟩,rfl⟩
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun h => (other h.2.1).elim,fun _ => rfl⟩,rfl⟩

/-- **All of a section goes to another.** -/
theorem join_ok (p : Placements) (source target : Std.U32) (by_ : Std.U64) :
    Gives (p.join source target by_) fun r => r.1 = some () → List.Forall₂ (Joined source target by_.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.join
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Joined source target by_.val) ?_ _ hr some_
  intro i back
  unfold Placements.join_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h.1).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out source) fun s hs => ?_
      have hs : decide (x.out = source) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = source := by simpa [← hs] using same
        refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
        split
        · rename_i a
          cases went_on went
          have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
          exact Gives.ret ⟨x,{x with out := target, off := a},rfl,⟨fun _ => ⟨rfl,sum⟩,fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same⟩).elim⟩,rfl⟩
        · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun h => (other h.2).elim,fun _ => rfl⟩,rfl⟩

private theorem saturated (x y : Std.U64) : (core.num.U64.saturating_add x y).val = min (x.val+y.val) Std.U64.max := by
  change (BitVec.ofNat _ (min (UScalar.max .U64) (x.val+y.val))).toNat = _
  rw [BitVec.toNat_ofNat]
  have : UScalar.max .U64 = Std.U64.max := by simp [Std.U64.max]
  rw [this,Nat.min_comm]
  refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) ?_)
  simp [Std.U64.max,Std.U64.numBits]

/-- What the image has goes to where `moved` sends its section. -/
def Sent (moved : List (Std.U32 × Std.U64)) (p q : Placement) : Prop :=
  (Kept p → ∃ t, moved[p.out.val]? = some t ∧ q = {p with out := t.1, off := q.off} ∧ q.off.val = p.off.val+t.2.val) ∧ (¬Kept p → q = p)

private theorem number (o : Std.U32) : Gives (bald_pe_write_types.OutputSectionId.index o) fun i => i.val = o.val := by
  intro i h
  unfold bald_pe_write_types.OutputSectionId.index at h
  obtain rfl : UScalar.cast .Usize o = i := by simpa [lift] using h
  simp

/-- **Each section goes to another.** -/
theorem send_ok (p : Placements) (moved : Slice (Std.U32 × Std.U64)) :
    Gives (p.send moved) fun r => r.1 = some () → List.Forall₂ (Sent moved.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.send
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Sent moved.val) ?_ _ hr some_
  intro i back
  unfold Placements.send_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step fun j hj => Gives.step fun ⟨out,by_⟩ ht => ?_
      have ht := SliceParts.got_slice _ ht
      rw [number x.out j hj] at ht
      refine Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
      split
      · rename_i a
        cases went_on went
        have sum := added (show Std.U64.checked_add x.off by_ = some a by simpa [lift] using ho1)
        exact Gives.ret ⟨x,{x with out := out, off := a},rfl,⟨fun _ => ⟨_,ht,rfl,sum⟩,fun no => (no (Classical.not_not.mp fun h => kept (kept_.mpr h))).elim⟩,rfl⟩
      · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim

/-- Where something in a section ends up, and how much further on, if it follows all merges. -/
inductive Trail (moves : List (Option (Std.U32 × Std.U64))) : Std.U32 → Std.U32 → Nat → Prop
  | stays {o} (here : moves[o.val]? = some none) : Trail moves o o 0
  | goes {o t p by_ n} (into : moves[o.val]? = some (some (t,by_))) (on : Trail moves t p n) : Trail moves o p (by_.val+n)

/-- **Where a section went.** Offsets stop at the largest number, which no section has. -/
theorem destination_ok (moves : Slice (Option (Std.U32 × Std.U64))) (o : Std.U32) :
    Gives (destination moves o) fun r => ∃ n, Trail moves.val o r.1 n ∧ r.2.val = min n Std.U64.max := by
  unfold destination destination_loop
  refine Gives.loops (fun x : Std.U32 × Std.U64 => ∃ n, x.2.val = min n Std.U64.max ∧ ∀ p m, Trail moves.val x.1 p m → Trail moves.val o p (n+m)) ?_
    ⟨0,by simp,fun p m h => by rwa [Nat.zero_add]⟩
  intro ⟨at_,off⟩ ⟨n,sum,before⟩
  unfold destination_loop.body
  refine Gives.step fun i hi => Gives.step fun e he => Gives.step fun e' he' => ?_
  have he := SliceParts.got_slice _ he
  rw [number at_ i hi] at he
  obtain rfl : e = e' := by simpa [core.option.Option.as_ref] using he'
  cases e with
  | none => exact Gives.ret ⟨n,before _ 0 (.stays he),sum⟩
  | some t =>
    obtain ⟨t,by_⟩ := t
    refine Gives.step fun off1 h1 => Gives.ret ?_
    have h1 : off1.val = min (off.val+by_.val) Std.U64.max := by
      obtain rfl := ok_inj h1
      exact saturated off by_
    exact ⟨n+by_.val,by dsimp only at sum ⊢; omega,fun p m h => by rw [Nat.add_assoc]; exact before p _ (.goes he h)⟩

/-- **One more merge,** of `s` into `d`, neither of which went anywhere before: all that ended in `s` now ends in `d`, that much further on. This is what `Packed.Step.merge` says
of each place, so following all merges at once is the same as one after another. -/
theorem Trail.merge {moves : List (Option (Std.U32 × Std.U64))} {s d : Std.U32} {by_ : Std.U64} (hs : moves[s.val]? = some none) (hd : moves[d.val]? = some none) (ne : s ≠ d)
    {o p : Std.U32} {n : Nat} (h : Trail moves o p n) :
    if p = s then Trail (moves.set s.val (some (d,by_))) o d (by_.val+n) else Trail (moves.set s.val (some (d,by_))) o p n := by
  have away : ∀ {q : Std.U32}, q ≠ s → (moves.set s.val (some (d,by_)))[q.val]? = moves[q.val]? := fun ne => by
    rw [List.getElem?_set_ne]; exact fun e => ne (UScalar.eq_of_val_eq e.symm)
  induction h with
  | @stays o here =>
    split
    · rename_i e
      subst e
      refine .goes (t := d) ?_ (.stays ((away (Ne.symm ne)).trans hd))
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp here).1]
    · rename_i no
      exact .stays ((away no).trans here)
  | @goes o t p b n into on ih =>
    have into' := (away (q := o) (fun e => by rw [e,hs] at into; cases into)).trans into
    split
    · rename_i e
      rw [ite_eq_left e] at ih
      rw [show by_.val+(b.val+n) = b.val+(by_.val+n) by omega]
      exact .goes into' ih
    · rename_i no
      rw [ite_eq_right no] at ih
      exact .goes into' ih
#print axioms send_ok
#print axioms destination_ok
#print axioms Trail.merge
/-- How far `breaks` move what is at `offset`: as far as the last one that begins there or before says. -/
def far (breaks : List (Std.U64 × Std.U64)) (offset : Nat) : Nat := ((breaks.filter fun b => decide (b.1.val ≤ offset)).getLast?).elim 0 (·.2.val)

/-- **One break more is one more move,** of all that is behind it, by what it goes further than the one before. So breaks are `Packed.Step.shift`, once for each, the last one first. -/
theorem far_last (breaks : List (Std.U64 × Std.U64)) (b : Std.U64 × Std.U64) (offset : Nat) :
    far (breaks++[b]) offset = if b.1.val ≤ offset then b.2.val else far breaks offset := by
  unfold far
  rw [List.filter_append]
  by_cases h : b.1.val ≤ offset <;> simp [h]

private theorem front_filter {α : Type} (P : α → Bool) : ∀ l : List α, l.Pairwise (fun a b => P b = true → P a = true) → l.filter P = l.take (l.countP P)
  | [], _ => by simp
  | a :: l, order => by
    obtain ⟨one,rest⟩ := List.pairwise_cons.mp order
    cases pa : P a with
    | true => rw [List.filter_cons_of_pos pa,List.countP_cons_of_pos pa,List.take_succ_cons,front_filter P l rest]
    | false =>
      have none_ : ∀ b ∈ l, ¬P b = true := fun b m pb => by rw [one b m pb] at pa; cases pa
      rw [List.filter_cons_of_neg (by simp [pa]),List.countP_cons_of_neg (by simp [pa]),List.countP_eq_zero.mpr none_,List.filter_eq_nil_iff.mpr none_]
      rfl

theorem distance_ok (breaks : Slice (Std.U64 × Std.U64)) (offset : Std.U64) (sorted : breaks.val.Pairwise fun a b => a.1.val ≤ b.1.val) :
    Gives (distance breaks offset) fun d => d.val = far breaks.val offset.val := by
  let P : Std.U64 × Std.U64 → Bool := fun b => decide (b.1.val ≤ offset.val)
  have front := SliceParts.first_ones P breaks.val (sorted.imp fun h k => by simp only [P,decide_eq_true_eq] at *; omega)
  have take := front_filter P breaks.val (sorted.imp fun h k => by simp only [P,decide_eq_true_eq] at *; omega)
  unfold distance
  refine Gives.step fun passed h1 => ?_
  have count := SliceParts.part_ok (cut := breaks.val.countP P) List.countP_le_length (fun i h => by
    change ok (decide ((breaks.val[i]).1 ≤ offset),offset) = _
    rw [← front i h]
    rfl) passed h1
  unfold far
  rw [show breaks.val.filter (fun b => decide (b.1.val ≤ offset.val)) = breaks.val.take passed.val from count ▸ take]
  have inside : passed.val ≤ breaks.val.length := count ▸ List.countP_le_length
  refine Gives.step fun o h2 => ?_
  have spec := Std.Usize.checked_sub_bv_spec passed 1#usize
  rw [ok_inj h2] at spec
  cases o with
  | none =>
    have zero : passed.val = 0 := by simpa using spec
    exact Gives.ret (by rw [zero]; rfl)
  | some i =>
    refine Gives.step fun ⟨a,d⟩ h3 => Gives.ret ?_
    have iv : i.val+1 = passed.val := by
      have le : 1 ≤ passed.val := by simpa using spec.1
      have sub : i.val = passed.val-1 := by simpa using spec.2.1
      omega
    have at_ := SliceParts.got_slice _ h3
    rw [List.getLast?_eq_getElem?,List.length_take,Nat.min_eq_left inside,List.getElem?_take_of_lt (by omega),show passed.val-1 = i.val by omega,at_]
    rfl

/-- What is in section `out` goes up by what `breaks` say. -/
def Spread (out : Std.U32) (breaks : List (Std.U64 × Std.U64)) (p q : Placement) : Prop :=
  (Kept p ∧ p.out = out → q = {p with off := q.off} ∧ q.off.val = p.off.val+far breaks p.off.val) ∧ (¬(Kept p ∧ p.out = out) → q = p)

theorem spread_ok (p : Placements) (out : Std.U32) (breaks : Slice (Std.U64 × Std.U64)) (sorted : breaks.val.Pairwise fun a b => a.1.val ≤ b.1.val) :
    Gives (p.spread out breaks) fun r => r.1 = some () → List.Forall₂ (Spread out breaks.val) p.stored.val r.2.stored.val ∧ r.2.slots = p.slots ∧ r.2.collected = p.collected := by
  unfold Placements.spread
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun ⟨r,back⟩ hr => Gives.ret fun some_ => ⟨?_,rfl,rfl⟩
  refine each p.stored.slice (Spread out breaks.val) ?_ _ hr some_
  intro i back
  unfold Placements.spread_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret fun _ => ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun h => (kept_.mp gone h.1).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out out) fun s hs => ?_
      have hs : decide (x.out = out) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = out := by simpa [← hs] using same
        refine Gives.step fun d hd => Gives.step fun o1 ho1 => Gives.step fun cf went => ?_
        have hd := distance_ok breaks x.off sorted d hd
        split
        · rename_i a
          cases went_on went
          have sum := added (show Std.U64.checked_add x.off d = some a by simpa [lift] using ho1)
          exact Gives.ret ⟨x,{x with off := a},rfl,⟨fun _ => ⟨rfl,hd ▸ sum⟩,fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same⟩).elim⟩,rfl⟩
        · exact Gives.step fun _ up => Gives.ret fun h => (gave_up up h).elim
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun h => (other h.2).elim,fun _ => rfl⟩,rfl⟩

#print axioms distance_ok
#print axioms spread_ok
/-- What is in section `source` goes to `target`, where `place` has an offset for its own. -/
def Relocated (source target : Std.U32) (place : Std.U64 → Option Std.U64) (p q : Placement) : Prop :=
  (∀ o, Kept p → p.out = source → place p.off = some o → q = {p with out := target, off := o}) ∧ (¬(Kept p ∧ p.out = source ∧ (place p.off).isSome = true) → q = p)

/-- **Each thing in a section gets a place of its own in another.** This is `Packed.Step.repack`, with what `pack_ok` says of the places. -/
theorem relocate_ok {F : Type} {fn : core.ops.function.Fn F Std.U64 (Option Std.U64)} {f : F} {place : Std.U64 → Option Std.U64} (call : ∀ o, fn.call f o = ok (place o)) (p : Placements)
    (source target : Std.U32) : Gives (p.relocate fn source target f) fun r => List.Forall₂ (Relocated source target place) p.stored.val r.stored.val ∧ r.slots = p.slots ∧ r.collected = p.collected := by
  unfold Placements.relocate
  refine Gives.step (m := alloc.vec.IntoIteratorMutVec.into_iter p.stored) fun ⟨it,into⟩ hit => ?_
  cases ok_inj hit
  refine Gives.step fun back hr => Gives.ret ⟨?_,rfl,rfl⟩
  refine each_all p.stored.slice (Relocated source target place) ?_ _ hr
  intro i back
  unfold Placements.relocate_loop.body
  refine Gives.step fun ⟨o,it1,write⟩ hn => ?_
  rw [next_mut] at hn
  cases here : p.stored.slice.val[i]? with
  | none =>
    rw [here] at hn
    cases ok_inj hn
    exact Gives.ret ⟨List.getElem?_eq_none_iff.mp here,rfl⟩
  | some x =>
    rw [here] at hn
    cases ok_inj hn
    dsimp only
    obtain ⟨b,run,kept_⟩ := dropped x
    refine Gives.step (m := x.dropped) fun b' hb => ?_
    cases ok_inj (run.symm.trans hb)
    split
    · rename_i gone
      exact Gives.ret ⟨x,x,rfl,⟨fun _ k => (kept_.mp gone k).elim,fun _ => rfl⟩,rfl⟩
    · rename_i kept
      refine Gives.step (m := bald_pe_write_types.OutputSectionId.Insts.CoreCmpPartialEqOutputSectionId.eq x.out source) fun s hs => ?_
      have hs : decide (x.out = source) = s := ok_inj hs
      split
      · rename_i same
        have same : x.out = source := by simpa [← hs] using same
        refine Gives.step fun o1 ho1 => ?_
        obtain rfl := ok_inj ((call x.off).symm.trans ho1)
        split
        · rename_i none_
          exact Gives.ret ⟨x,x,rfl,⟨fun _ _ _ e => (by rw [none_] at e; cases e),fun _ => rfl⟩,rfl⟩
        · rename_i off some_
          exact Gives.ret ⟨x,{x with out := target, off := off},rfl,⟨fun _ _ _ e => (by rw [some_] at e; cases e; rfl),
            fun no => (no ⟨Classical.not_not.mp fun h => kept (kept_.mpr h),same,by rw [some_]; rfl⟩).elim⟩,rfl⟩
      · rename_i other
        have other : ¬_ := of_decide_eq_false (hs.trans (by simpa using other))
        exact Gives.ret ⟨x,x,rfl,⟨fun _ _ e => (other e).elim,fun _ => rfl⟩,rfl⟩

#print axioms relocate_ok
/-- Where that leaves a section, as `Packed.Step.shift` has it. -/
theorem Shifted.place {out : Std.U32} {start by_ : Nat} {p q : Placement} (h : Shifted out start by_ p q) (kept : Kept p) :
    Kept q ∧ (q.out,q.off.val) = if p.out = out ∧ start ≤ p.off.val then (p.out,p.off.val+by_) else (p.out,p.off.val) := by
  split
  · rename_i c
    obtain ⟨e,sum⟩ := h.1 ⟨kept,c⟩
    rw [sum]
    rw [e]
    exact ⟨kept,rfl⟩
  · rename_i c
    rw [h.2 fun x => c x.2]
    exact ⟨kept,rfl⟩

/-- As `Packed.Step.merge` has it. -/
theorem Joined.place {source target : Std.U32} {by_ : Nat} {p q : Placement} (h : Joined source target by_ p q) (kept : Kept p) :
    Kept q ∧ (q.out,q.off.val) = if p.out = source then (target,p.off.val+by_) else (p.out,p.off.val) := by
  split
  · rename_i c
    obtain ⟨e,sum⟩ := h.1 ⟨kept,c⟩
    rw [sum]
    rw [e]
    exact ⟨kept,rfl⟩
  · rename_i c
    rw [h.2 fun x => c x.2]
    exact ⟨kept,rfl⟩

#print axioms shift_ok
#print axioms join_ok
end PeMoves
