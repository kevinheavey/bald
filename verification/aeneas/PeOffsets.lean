import PeSectionOffsets
import ParLaws
import AlignUp
import OffsetRuns
import LoopRounds
import Straight

/-! The offsets of input sections in the output sections of a PE file: each gets the first multiple of its alignment behind the one before. On several
threads it is the same. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_offsets bald_par
open bald_pe_write_plan (OutSec)
open OffsetRuns
namespace PeOffsets
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedSimpArgs false

/-- What `needs` ask for. -/
def piece (n : Needs) : Piece := ⟨n.align.val,n.padding.val,n.reserved.val⟩

/-- The numbers that section headers give: an alignment that fits, and no sum past 64 bits. -/
def Fits (e : Nat) (ns : List Needs) : Prop := (∀ n ∈ ns, n.align.val < 64) ∧ e+most (ns.map piece) < 2^64

theorem Fits.head {e : Nat} {n : Needs} {ns : List Needs} (h : Fits e (n::ns)) : n.align.val < 64 ∧ e+(piece n).most < 2^64 ∧ Fits (after e (piece n)) ns := by
  obtain ⟨small,room⟩ := h
  have := after_most (piece n) e
  simp only [List.map_cons,most,List.sum_cons] at room
  refine ⟨small n (by simp),by omega,fun m hm => small m (by simp [hm]),?_⟩
  simp only [most]
  omega

private theorem limit : Std.U64.max = 2^64-1 := by scalar_tac

theorem shifted (a : Std.U8) (h : a.val < 64) : ∃ p : Std.U64, 1#u64 <<< a = ok p ∧ Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 a) = p ∧ p.val = 2^a.val := by
  refine ⟨⟨(1#u64 : Std.U64).bv <<< a.val⟩,?_,?_,?_⟩
  · change UScalar.shiftLeft (1#u64 : Std.U64) a.val = _
    simp only [UScalar.shiftLeft,show a.val < UScalarTy.U64.numBits from h,ite_true]
    rfl
  · refine (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u64 : Std.U64).bv.shiftLeft ?_)
    have : (UScalar.cast .U32 a : Std.U32).val = a.val := by simp
    exact (congrArg (· % 64) this).trans (Nat.mod_eq_of_lt h)
  · have := Nat.pow_lt_pow_right (a := 2) (by omega) h
    change (1#64 <<< a.val).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simpa using this

private theorem up_ok (v a : Std.U64) (k : Nat) (h : k < 64) (is : a.val = 2^k) (room : v.val+2^k ≤ 2^64) :
    ∃ r, bald_arithmetic.align_up_pow2 v a = ok r ∧ r.val = RunPacking.up (2^k) v.val := by
  have power : AlignUp.Power a := ⟨k,h,is⟩
  have pos := power.pos
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 a 1#u64 (by scalar_tac)
  have mv : m.val = a.val-1 := mv
  obtain ⟨s,_,add,sv⟩ := Straight.plus64 v m (by scalar_tac)
  have two : a.val.isPowerOfTwo := ⟨k,is⟩
  refine ⟨s &&& ~~~m,?_,by rw [AlignUp.masked power mv sv,is]⟩
  have add : core.num.U64.wrapping_add v m = s := add
  simp [bald_arithmetic.align_up_pow2,core.num.U64.is_power_of_two,UScalar.is_power_of_two,two,massert,lift,sub,wrap,add]

private theorem room_for {e : Nat} {n : Needs} (h : e+(piece n).most < 2^64) : e+n.padding.val+2^n.align.val+n.reserved.val < 2^64 := by
  simp only [Piece.most,piece] at h; omega

private theorem next_ok (e : Std.U64) (n : Needs) (small : n.align.val < 64) (room : e.val+(piece n).most < 2^64) :
    ∃ r, lay_out.closure.Insts.CoreOpsFunctionFnPairU64Shared3NeedsU64.call () (e,n) = ok r ∧ r.val = (piece n).at_ e.val := by
  have room := room_for room
  have pos := Nat.two_pow_pos n.align.val
  have pv : (core.convert.num.FromU64U32.from n.padding).val = n.padding.val := by simp
  obtain ⟨s,one,two,sv⟩ := Straight.plus64 e (core.convert.num.FromU64U32.from n.padding) (by rw [pv,limit]; omega)
  obtain ⟨p,shl,shl',p2⟩ := shifted n.align small
  obtain ⟨r,run,rv⟩ := up_ok s p n.align.val small p2 (by rw [sv,pv]; omega)
  refine ⟨r,?_,by rw [rv,sv,pv]; rfl⟩
  simp [lay_out.closure.Insts.CoreOpsFunctionFnPairU64Shared3NeedsU64.call,lift,one,two,shl,shl',run]

private theorem after_ok {e r : Std.U64} {n : Needs} (rv : r.val = (piece n).at_ e.val) (room : e.val+(piece n).most < 2^64) :
    ∃ s, r + n.reserved = ok s ∧ Std.U64.wrapping_add r n.reserved = s ∧ s.val = after e.val (piece n) := by
  have := after_most (piece n) e.val
  have sum : after e.val (piece n) = r.val+n.reserved.val := by rw [rv]; rfl
  obtain ⟨s,one,two,sv⟩ := Straight.plus64 r n.reserved (by scalar_tac)
  exact ⟨s,one,two,by rw [sv,sum]⟩

/-- One more contribution in `os`. -/
theorem give_ok (os : OutSec) (start align : Std.U64) (n : Needs) (small : n.align.val < 64) (is : align.val = 2^n.align.val)
    (room : start.val+(piece n).most < 2^64) :
    ∃ off os', give_room os start align n = ok (off,os') ∧ off.val = (piece n).at_ start.val ∧
      os' = {os with align := os'.align, size := os'.size, has_raw := os'.has_raw, initialized_size := os'.initialized_size} ∧ os'.size.val = after start.val (piece n) ∧
      os'.has_raw = (os.has_raw || n.raw) ∧ os'.align.val = max os.align.val align.val ∧ (os.initialized_size = none → os'.initialized_size = none) := by
  have sums := room_for room
  have pos := Nat.two_pow_pos n.align.val
  have pv : (core.convert.num.FromU64U32.from n.padding).val = n.padding.val := by simp
  obtain ⟨s,one,two,sv⟩ := Straight.plus64 start (core.convert.num.FromU64U32.from n.padding) (by rw [pv,limit]; omega)
  obtain ⟨r,run,rv⟩ := up_ok s align n.align.val small is (by rw [sv,pv]; omega)
  have rv : r.val = (piece n).at_ start.val := by rw [rv,sv,pv]; rfl
  obtain ⟨t,add,add',tv⟩ := after_ok rv room
  cases h : os.initialized_size with
  | none =>
    refine ⟨r,{os with align := core.cmp.impls.OrdU64.max os.align align, size := t, has_raw := os.has_raw || n.raw, initialized_size := none},?_,rv,rfl,tv,rfl,by simp,fun _ => rfl⟩
    simp [give_room,lift,one,two,run,h,add,add']
  | some c =>
    cases raw : n.raw with
    | false =>
      refine ⟨r,{os with align := core.cmp.impls.OrdU64.max os.align align, size := t, has_raw := os.has_raw || false, initialized_size := some c},?_,rv,rfl,tv,rfl,by simp,fun e => by simp at e⟩
      simp [give_room,lift,one,two,run,h,add,add',raw]
    | true =>
      refine ⟨r,{os with align := core.cmp.impls.OrdU64.max os.align align, size := t, has_raw := os.has_raw || true, initialized_size := some (core.cmp.impls.OrdU64.max c t)},?_,rv,rfl,tv,rfl,by simp,fun e => by simp at e⟩
      simp [give_room,lift,one,two,run,h,add,add',raw]

/-! ## One after another -/

/-- The next offset to write. -/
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

private theorem next_shared {T : Type} (s : Slice T) (i : Nat) : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ =
    match s.val[i]? with
    | some x => ok (some x,⟨s,i+1⟩)
    | none => ok (none,⟨s,i⟩) := by
  unfold core.slice.iter.IteratorSliceIter.next
  by_cases lt : i < s.val.length
  · rw [List.getElem?_eq_getElem lt]
    simp [lt]
    rfl
  · rw [List.getElem?_eq_none (by omega)]
    simp [Nat.le_of_not_lt lt]

/-- Writes at `i` and after go in front of what `back` returns. -/
private def Ahead (back : core.slice.iter.IterMut Std.U64 → core.slice.iter.IterMut Std.U64) (i len : Nat) (done : List Std.U64) : Prop :=
  ∀ t : core.slice.iter.IterMut Std.U64, t.slice.val.length = len → (back t).slice.val = done ++ t.slice.val.drop i

private theorem Ahead.more {back i len done} (h : Ahead back i len done) (lt : i < len) (y : Std.U64) :
    Ahead (fun t => back (put i t (some y))) (i+1) len (done ++ [y]) := by
  intro t e
  have here : i < t.slice.val.length := e ▸ lt
  change (back {t with slice := t.slice.setAtNat i y}).slice.val = _
  rw [h _ (by simpa [Slice.setAtNat] using e)]
  have : (t.slice.val.set i y).drop i = y :: t.slice.val.drop (i+1) := by
    rw [List.drop_eq_getElem_cons (by simpa using here)]
    simp [List.drop_set]
  simp [Slice.setAtNat,this]

/-- The numbers that a run writes are the offsets. -/
def Wrote (e : Nat) (ns : List Needs) (out : List Std.U64) : Prop := out.map (·.val) = offsets e (ns.map piece)

/-- The alignment of a section that has `a` after the contributions `ns`. -/
def widest (a : Nat) (ns : List Needs) : Nat := ns.foldl (fun a n => max a (2^n.align.val)) a

theorem widest_append (a : Nat) (ns ms : List Needs) : widest a (ns++ms) = widest (widest a ns) ms := List.foldl_append

theorem widest_from (a : Nat) (ns : List Needs) : a ≤ widest a ns := by
  induction ns generalizing a with
  | nil => exact Nat.le_refl _
  | cons n ns ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem widest_has {a : Nat} {ns : List Needs} {n : Needs} (h : n ∈ ns) : 2^n.align.val ≤ widest a ns := by
  induction ns generalizing a with
  | nil => cases h
  | cons m ns ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) (widest_from _ ns)
    · exact ih h

/-- The strictest one decides. -/
theorem widest_is {a k : Nat} {ns : List Needs} (has : ∃ n ∈ ns, n.align.val = k) (best : ∀ n ∈ ns, n.align.val ≤ k) : widest a ns = max a (2^k) := by
  have up : ∀ (ms : List Needs) (b : Nat), (∀ n ∈ ms, n.align.val ≤ k) → widest b ms ≤ max b (2^k) := by
    intro ms
    induction ms with
    | nil => exact fun b _ => Nat.le_max_left _ _
    | cons n ms ih =>
      intro b le
      have one := Nat.pow_le_pow_right (n := 2) (by omega) (le n List.mem_cons_self)
      have := ih (max b (2^n.align.val)) fun m hm => le m (List.mem_cons_of_mem _ hm)
      change widest (max b (2^n.align.val)) ms ≤ _
      omega
  obtain ⟨n,hn,rfl⟩ := has
  have := up ns a best
  have := widest_from a ns
  have := widest_has (a := a) hn
  omega

/-- What was a power of two still is, and each of `ns` divides it. -/
theorem widest_power {a : Nat} (ns : List Needs) (h : ∃ k < 64, a = 2^k) (small : ∀ n ∈ ns, n.align.val < 64) : ∃ k < 64, widest a ns = 2^k := by
  induction ns generalizing a with
  | nil => exact h
  | cons n ns ih =>
    obtain ⟨k,lt,rfl⟩ := h
    refine ih ?_ fun m hm => small m (List.mem_cons_of_mem _ hm)
    rcases Nat.le_total (2^k) (2^n.align.val) with le | le
    · exact ⟨n.align.val,small n List.mem_cons_self,Nat.max_eq_right le⟩
    · exact ⟨k,lt,Nat.max_eq_left le⟩

theorem powers_dvd {j a : Nat} (h : ∃ k < 64, a = 2^k) (le : 2^j ≤ a) : 2^j ∣ a := by
  obtain ⟨k,_,rfl⟩ := h
  exact Nat.pow_dvd_pow 2 ((Nat.pow_le_pow_iff_right (by omega)).mp le)

/-- What a section is after the contributions `ns`. -/
def Grown (os os' : OutSec) (ns : List Needs) : Prop :=
  os' = {os with align := os'.align, size := os'.size, has_raw := os'.has_raw, initialized_size := os'.initialized_size} ∧ os'.size.val = stop os.size.val (ns.map piece) ∧
    os'.has_raw = (os.has_raw || ns.any (·.raw)) ∧ os'.align.val = widest os.align.val ns ∧ (os.initialized_size = none → os'.initialized_size = none)

private theorem one_by_one (needs : Slice Needs) (offs : Slice Std.U64) (len : offs.val.length = needs.val.length) :
    ∀ (ns : List Needs) (i : Nat) (os : OutSec) (back) (done : List Std.U64), needs.val.drop i = ns → Fits os.size.val ns → Ahead back i needs.val.length done →
    ∃ os' it out, fill_loop0 ⟨needs,i⟩ back os ⟨offs,i⟩ = ok (os',it) ∧ it.slice.val = done ++ out ∧ Wrote os.size.val ns out ∧ Grown os os' ns := by
  intro ns
  induction ns with
  | nil =>
    intro i os back done rest _ ahead
    have past : needs.val.length ≤ i := by simpa using rest
    refine ⟨os,back ⟨offs,i⟩,[],?_,?_,rfl,rfl,rfl,by simp,rfl,fun h => h⟩
    · unfold fill_loop0
      rw [loop.eq_def]
      simp [fill_loop0.body,next_shared,List.getElem?_eq_none past]
    · rw [ahead _ len,List.drop_eq_nil_of_le (by rw [len]; exact past)]
  | cons n ns ih =>
    intro i os back done rest fits ahead
    have here : needs.val[i]? = some n := by rw [← List.head?_drop,rest]; rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have tail : needs.val.drop (i+1) = ns := by rw [← List.drop_drop,rest]; rfl
    have slot : offs.val[i]? = some offs.val[i] := List.getElem?_eq_getElem (len ▸ lt)
    obtain ⟨small,room,later⟩ := fits.head
    obtain ⟨p,shl,shl',p2⟩ := shifted n.align small
    obtain ⟨off,os1,give,ov,frame,size,raw,align,none_⟩ := give_ok os os.size p n small p2 room
    obtain ⟨os',it,out,run,its,wrote,grown⟩ := ih (i+1) os1 _ _ tail (size ▸ later) (ahead.more lt off)
    refine ⟨os',it,off::out,?_,by rw [its]; simp,?_,?_⟩
    · have step : fill_loop0.body ⟨needs,i⟩ back os ⟨offs,i⟩ = ok (cont (⟨needs,i+1⟩,fun t => back (put i t (some off)),os1,⟨offs,i+1⟩)) := by
        simp [fill_loop0.body,next_shared,next_mut,here,slot,lift,shl,shl',give]
      unfold fill_loop0 at run ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact run
    · unfold Wrote at wrote ⊢
      simp only [List.map_cons,offsets,wrote,ov,size]
    · obtain ⟨frame',size',raw',align',none'⟩ := grown
      refine ⟨by rw [frame',frame],by rw [size',size]; rfl,by rw [raw',raw]; simp [Bool.or_assoc],by rw [align',align,p2]; rfl,fun h => none' (none_ h)⟩

private theorem taken {T : Type} (s : Slice T) : MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter s = ok (⟨s,0⟩,fun it => it.slice) := rfl
private theorem shared {T : Type} (s : Slice T) : core.slice.Slice.iter s = ok ⟨s,0⟩ := rfl

/-! ## In pieces -/

/-- One worker writes the offsets of its piece. -/
private theorem written (needs : Slice Needs) (offs : Slice Std.U64) (e : Std.U64) (len : offs.val.length = needs.val.length) (fits : Fits e.val needs.val) :
    ∃ out, lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call () ((offs,needs),e) = ok out ∧
      Wrote e.val needs.val out.val := by
  have loops : ∀ (ns : List Needs) (i : Nat) (e : Std.U64) (back) (done : List Std.U64), needs.val.drop i = ns → Fits e.val ns → Ahead back i needs.val.length done →
      ∃ it out, lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop ⟨needs,i⟩ back e ⟨offs,i⟩ = ok it ∧
        it.slice.val = done ++ out ∧ Wrote e.val ns out := by
    intro ns
    induction ns with
    | nil =>
      intro i e back done rest _ ahead
      have past : needs.val.length ≤ i := by simpa using rest
      refine ⟨back ⟨offs,i⟩,[],?_,?_,rfl⟩
      · unfold lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop
        rw [loop.eq_def]
        simp [lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop.body,next_shared,
          List.getElem?_eq_none past]
      · rw [ahead _ len,List.drop_eq_nil_of_le (by rw [len]; exact past)]
    | cons n ns ih =>
      intro i e back done rest fits ahead
      have here : needs.val[i]? = some n := by rw [← List.head?_drop,rest]; rfl
      have lt := (List.getElem?_eq_some_iff.mp here).1
      have tail : needs.val.drop (i+1) = ns := by rw [← List.drop_drop,rest]; rfl
      have slot : offs.val[i]? = some offs.val[i] := List.getElem?_eq_getElem (len ▸ lt)
      obtain ⟨small,room,later⟩ := fits.head
      obtain ⟨off,next,ov⟩ := next_ok e n small room
      obtain ⟨e',add,add',ev⟩ := after_ok ov room
      obtain ⟨it,out,run,its,wrote⟩ := ih (i+1) e' _ _ tail (ev ▸ later) (ahead.more lt off)
      refine ⟨it,off::out,?_,by rw [its]; simp,?_⟩
      · have step : lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop.body ⟨needs,i⟩ back e ⟨offs,i⟩ =
            ok (cont (⟨needs,i+1⟩,fun t => back (put i t (some off)),e',⟨offs,i+1⟩)) := by
          simp [lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop.body,next_shared,next_mut,here,slot,
            lift,next,add,add']
        unfold lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call_loop at run ⊢
        rw [loop.eq_def]
        simp only [step,bind_ok]
        exact run
      · unfold Wrote at wrote ⊢
        simp only [List.map_cons,offsets,wrote,ov,ev]
  obtain ⟨it,out,run,its,wrote⟩ := loops needs.val 0 e (fun t => t) [] (by simp) fits (fun t _ => by simp)
  refine ⟨it.slice,?_,by rw [its]; exact wrote⟩
  simp [lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call,shared,taken,run]

/-- The first with the largest alignment. -/
private theorem strictest_ok (needs : Slice Needs) (some_ : 0 < needs.val.length) :
    ∃ f, strictest needs = ok f ∧ ∃ lt : f.val < needs.val.length, ∀ n ∈ needs.val, n.align.val ≤ needs.val[f.val].align.val := by
  -- First the largest alignment.
  have most_ : ∀ (rest : List Needs) (i : Nat) (m : Std.U8), needs.val.drop i = rest →
      ∃ g, strictest_loop0 ⟨needs,i⟩ m = ok g ∧ m.val ≤ g.val ∧ (∀ n ∈ rest, n.align.val ≤ g.val) ∧ (g = m ∨ ∃ n ∈ rest, n.align = g) := by
    intro rest
    induction rest with
    | nil =>
      intro i m at_
      refine ⟨m,?_,Nat.le_refl _,by simp,.inl rfl⟩
      unfold strictest_loop0
      exact LoopRounds.last (by simp [strictest_loop0.body,LoopRounds.noItem needs i at_])
    | cons x xs ih =>
      intro i m at_
      obtain ⟨step,tail,_⟩ := LoopRounds.item needs i x xs at_
      obtain ⟨g,run,le,all,is⟩ := ih (i+1) (core.cmp.impls.OrdU8.max m x.align) tail
      have big : (core.cmp.impls.OrdU8.max m x.align).val = max m.val x.align.val := by simp
      refine ⟨g,?_,by omega,?_,?_⟩
      · unfold strictest_loop0 at run ⊢
        exact (LoopRounds.more (by simp [strictest_loop0.body,step,lift])).trans run
      · intro n hn
        rcases List.mem_cons.mp hn with rfl | hn
        · omega
        · exact all n hn
      · rcases is with rfl | ⟨n,hn,e⟩
        · rcases Nat.le_total x.align.val m.val with h | h
          · exact .inl (UScalar.eq_of_val_eq (by omega))
          · exact .inr ⟨x,by simp,UScalar.eq_of_val_eq (by omega)⟩
        · exact .inr ⟨n,by simp [hn],e⟩
  -- Then the first that has it.
  have first : ∀ (rest : List Needs) (i : Nat) (count : Std.Usize) (g : Std.U8), needs.val.drop i = rest → count.val = i → (∃ n ∈ rest, n.align = g) →
      ∃ f, strictest_loop1 ⟨⟨needs,i⟩,count⟩ g = ok f ∧ ∃ lt : f.val < needs.val.length, needs.val[f.val].align = g := by
    intro rest
    induction rest with
    | nil => intro i count g _ _ h; obtain ⟨n,hn,_⟩ := h; cases hn
    | cons x xs ih =>
      intro i count g at_ hc h
      obtain ⟨step,tail,_⟩ := LoopRounds.item needs i x xs at_
      have here : needs.val[i]? = some x := by rw [← List.head?_drop,at_]; rfl
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
      have cap : needs.val.length ≤ Std.Usize.max := needs.property
      obtain ⟨next_,plus,_,nv⟩ := Straight.plusSize count 1#usize (show count.val + 1 ≤ _ by omega)
      have pair : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter Needs) ⟨⟨needs,i⟩,count⟩ =
          ok (some (count,x),⟨⟨needs,i+1⟩,next_⟩) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,step,plus]
      by_cases e : x.align = g
      · subst hc
        refine ⟨count,?_,lt,by rw [is]; exact e⟩
        unfold strictest_loop1
        exact LoopRounds.last (by simp [strictest_loop1.body,pair,e])
      · obtain ⟨f,run,good⟩ := ih (i+1) next_ g tail (by simp at nv; omega) (by
          obtain ⟨n,hn,hg⟩ := h
          rcases List.mem_cons.mp hn with rfl | hn
          · exact (e hg).elim
          · exact ⟨n,hn,hg⟩)
        refine ⟨f,?_,good⟩
        unfold strictest_loop1 at run ⊢
        exact (LoopRounds.more (by simp [strictest_loop1.body,pair,e])).trans run
  obtain ⟨g,run,_,all,is⟩ := most_ needs.val 0 0#u8 rfl
  have is : ∃ n ∈ needs.val, n.align = g := by
    rcases is with rfl | h
    · have := all _ (List.getElem_mem some_)
      exact ⟨_,List.getElem_mem some_,UScalar.eq_of_val_eq (by simp at this ⊢; omega)⟩
    · exact h
  obtain ⟨f,find,lt,e⟩ := first needs.val 0 0#usize g rfl rfl is
  refine ⟨f,?_,lt,fun n hn => e ▸ all n hn⟩
  unfold strictest
  refine (Straight.pass (x := (⟨needs,0⟩ : core.slice.iter.Iter Needs)) rfl _).trans ?_
  refine (Straight.pass run _).trans ?_
  refine (Straight.pass (x := (⟨needs,0⟩ : core.slice.iter.Iter Needs)) rfl _).trans ?_
  exact (Straight.pass (x := (⟨⟨needs,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Needs))) rfl _).trans find

/-- A fold over the rest of a piece. -/
private theorem fold_ok {F : Type} (f : core.ops.function.FnMut F (Std.U64 × Needs) Std.U64) (op : F) (call : ∀ (e : Std.U64) (n : Needs),
      n.align.val < 64 → e.val+(piece n).most < 2^64 → ∃ r, f.call_mut op (e,n) = ok (r,op) ∧ r.val = after e.val (piece n)) (s : Slice Needs) :
    ∀ (ns : List Needs) (i : Nat) (e : Std.U64), s.val.drop i = ns → Fits e.val ns →
      ∃ r, core.slice.iter.IteratorSliceIter.fold f ⟨s,i⟩ e op = ok r ∧ r.val = stop e.val (ns.map piece) := by
  intro ns
  induction ns with
  | nil =>
    intro i e rest _
    refine ⟨e,?_,rfl⟩
    unfold core.slice.iter.IteratorSliceIter.fold core.iter.traits.iterator.Iterator.fold.default
    rw [loop.eq_def]
    simp [next_shared,List.getElem?_eq_none (show s.val.length ≤ i by simpa using rest)]
  | cons n ns ih =>
    intro i e rest fits
    have here : s.val[i]? = some n := by rw [← List.head?_drop,rest]; rfl
    have tail : s.val.drop (i+1) = ns := by rw [← List.drop_drop,rest]; rfl
    obtain ⟨small,room,later⟩ := fits.head
    obtain ⟨a,one,av⟩ := call e n small room
    obtain ⟨r,run,rv⟩ := ih (i+1) a tail (av ▸ later)
    refine ⟨r,?_,by rw [rv,av]; rfl⟩
    unfold core.slice.iter.IteratorSliceIter.fold core.iter.traits.iterator.Iterator.fold.default at run ⊢
    exact (LoopRounds.more (by simp [next_shared,here,one])).trans run

/-- How long a piece is from its strictest contribution on, which the workers find before any piece has a place. -/
def Measured (run : List Needs) (m : Std.Usize × Std.U64 × Bool) : Prop :=
  ∃ lt : m.1.val < run.length, (∀ n ∈ run, n.align.val ≤ run[m.1.val].align.val) ∧
    m.2.1.val = stop run[m.1.val].reserved.val ((run.drop (m.1.val+1)).map piece) ∧ m.2.2 = run.any (·.raw)

private theorem Fits.part {e e' : Nat} {ns ms : List Needs} (h : Fits e ns) (sub : ∀ m ∈ ms, m ∈ ns) (le : e'+most (ms.map piece) ≤ e+most (ns.map piece)) :
    Fits e' ms := ⟨fun m hm => h.1 m (sub m hm),Nat.lt_of_le_of_lt le h.2⟩

private theorem measured (run : Slice Needs) (e : Nat) (fits : Fits e run.val) (some_ : 0 < run.val.length) :
    ∃ m, lay_out.closure_1.Insts.CoreOpsFunctionFnTupleShared3SliceNeedsTupleUsizeU64Bool.call () run = ok m ∧ Measured run.val m := by
  obtain ⟨f,found,lt,best⟩ := strictest_ok run some_
  have cap : run.val.length ≤ Std.Usize.max := run.property
  obtain ⟨g,one,two,gv⟩ := Straight.plusSize f 1#usize (by simp; omega)
  have gv : g.val = f.val+1 := gv
  have cut : run.val = run.val.take f.val ++ run.val[f.val] :: run.val.drop (f.val+1) := by rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have total : most (run.val.map piece) = most ((run.val.take f.val).map piece) + ((piece run.val[f.val]).most + most ((run.val.drop (f.val+1)).map piece)) :=
    (congrArg (fun l => most (l.map piece)) cut).trans (by rw [List.map_append,most_append]; rfl)
  have big : (piece run.val[f.val]).size ≤ (piece run.val[f.val]).most := Nat.le_add_left _ _
  have rest : Fits run.val[f.val].reserved.val (run.val.drop (f.val+1)) := fits.part (fun m hm => List.mem_of_mem_drop hm) (by
    change (piece run.val[f.val]).size + _ ≤ _
    omega)
  obtain ⟨len,fold,lv⟩ := fold_ok lay_out.closure_1.closure.Insts.CoreOpsFunctionFnMutPairU64Shared5NeedsU64 () (fun e n small room => by
    obtain ⟨a,next,av⟩ := next_ok e n small room
    obtain ⟨b,add,add',bv⟩ := after_ok av room
    exact ⟨b,by simp [lay_out.closure_1.closure.Insts.CoreOpsFunctionFnMutPairU64Shared5NeedsU64.call_mut,next,add,add',lift],bv⟩)
    (run.drop g) _ 0 run.val[f.val].reserved rfl (by simpa [Slice.drop,gv] using rest)
  refine ⟨(f,len,run.val.any (·.raw)),?_,lt,best,by simpa [Slice.drop,gv] using lv,rfl⟩
  have at_ : Slice.index_usize run f = ok run.val[f.val] := by simp [Slice.index_usize,List.getElem?_eq_getElem lt]
  have any := core.slice.iter.IteratorSliceIter.any_eq lay_out.closure_1.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5NeedsBool ()
    (fun n => n.raw) (fun n => by simp [lay_out.closure_1.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5NeedsBool.call_mut]) run 0
  simp only [lay_out.closure_1.Insts.CoreOpsFunctionFnTupleShared3SliceNeedsTupleUsizeU64Bool.call,found,bind_ok,one,two,lift,at_,shared,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,show g.val ≤ run.length by simp [gv]; omega,ite_true,fold,any,List.drop_zero]
  rfl

private theorem no_pieces {T : Type} (n : Nat) (pos : 0 < n) (s : Slice T) (none_ : s.val = []) : pieces n s = [] := by
  refine List.eq_nil_of_length_eq_zero ?_
  rw [ParLaws.pieces_length,none_]
  exact Nat.div_eq_of_lt (by simp; omega)

private theorem next_piece {T : Type} (n : Nat) (pos : 0 < n) (s : Slice T) (some_ : s.val ≠ []) (hd tl : Slice T) (h : hd.val = s.val.take n)
    (t : tl.val = s.val.drop n) : pieces n s = hd :: pieces n tl := by
  have len : 0 < s.val.length := List.length_pos_of_ne_nil some_
  have count : (pieces n s).length = (pieces n tl).length+1 := by
    simp only [ParLaws.pieces_length,t,List.length_drop]
    by_cases le : s.val.length ≤ n
    · rw [show s.val.length-n+n-1 = n-1 by omega,Nat.div_eq_of_lt (show n-1 < n by omega),show s.val.length+n-1 = s.val.length-1+n by omega,
        Nat.add_div_right _ pos,Nat.div_eq_of_lt (show s.val.length-1 < n by omega)]
    · rw [show s.val.length+n-1 = s.val.length-n+n-1+n by omega,Nat.add_div_right _ pos]
  refine List.ext_getElem (by simpa using count) fun i a b => Slice.ext _ _ ?_
  rw [ParLaws.pieces_get]
  cases i with
  | zero => simp [h]
  | succ i => simp [ParLaws.pieces_get,t,Nat.succ_mul,Nat.add_comm]

/-- Where each piece begins follows from the measurements, one after another. -/
private theorem begins (width : Std.Usize) (pos : 0 < width.val) (runs : Slice (Std.Usize × Std.U64 × Bool)) :
    ∀ (ms : List (Std.Usize × Std.U64 × Bool)) (i : Nat) (rest : core.slice.iter.Chunks Needs) (e g : Std.U64) (starts : alloc.vec.Vec Std.U64),
      rest.width = width → runs.val.drop i = ms → List.Forall₂ (fun (p : Slice Needs) m => Measured p.val m) (pieces width.val rest.rest) ms → Fits e.val rest.rest.val →
      starts.val.length+ms.length ≤ Std.Usize.max →
      ∃ last wide out, lay_out_loop ⟨rest,⟨runs,i⟩⟩ e g starts = ok (last,wide,out) ∧ last.val = stop e.val (rest.rest.val.map piece) ∧ wide.val = widest g.val rest.rest.val ∧
        ∃ new, out.val = starts.val ++ new ∧ new.map (·.val) = OffsetRuns.starts e.val ((pieces width.val rest.rest).map fun p => p.val.map piece) := by
  intro ms
  induction ms with
  | nil =>
    intro i rest e g starts w at_ all _ _
    have none_ : pieces width.val rest.rest = [] := by cases h : pieces width.val rest.rest <;> simp_all
    have empty : rest.rest.val = [] := by
      have := ParLaws.pieces_flatten width.val pos rest.rest
      simpa [none_] using this.symm
    refine ⟨e,g,starts,?_,by simp [empty,stop],by simp [empty,widest],[],by simp,by simp [none_,OffsetRuns.starts]⟩
    unfold lay_out_loop
    exact LoopRounds.last (by simp [lay_out_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      core.slice.iter.IteratorChunks.next,empty])
  | cons m ms ih =>
    intro i rest e g starts w at_ all fits room
    subst w
    have some_ : rest.rest.val ≠ [] := by
      intro empty
      rw [no_pieces _ pos _ empty] at all
      cases all
    obtain ⟨hd,tl,hv,tv,next⟩ : ∃ hd tl : Slice Needs, hd.val = rest.rest.val.take rest.width.val ∧ tl.val = rest.rest.val.drop rest.width.val ∧
        core.slice.iter.IteratorChunks.next rest = ok (some hd,{rest with rest := tl}) := by
      have cap := rest.rest.property
      refine ⟨.from (rest.rest.val.take rest.width.val) (by rw [List.length_take]; omega),.from (rest.rest.val.drop rest.width.val) (by rw [List.length_drop]; omega),
        Slice.from_val _ _,Slice.from_val _ _,?_⟩
      unfold core.slice.iter.IteratorChunks.next
      rw [ite_eq_right (by simpa using some_)]
    have cut := next_piece _ pos _ some_ hd tl hv tv
    rw [cut] at all
    obtain ⟨⟨lt,best,len,_⟩,later⟩ := List.forall₂_cons.mp all
    have here : runs.val[i]? = some m := by rw [← List.head?_drop,at_]; rfl
    have tail : runs.val.drop (i+1) = ms := by rw [← List.drop_drop,at_]; rfl
    have both : rest.rest.val = hd.val ++ tl.val := by rw [hv,tv,List.take_append_drop]
    have sums : most (rest.rest.val.map piece) = most (hd.val.map piece)+most (tl.val.map piece) := by rw [both,List.map_append,most_append]
    have ends := stop_most (hd.val.map piece) e.val
    obtain ⟨f,l,raw⟩ := m
    dsimp only at lt best len
    -- What comes before the strictest one, then that one, then the rest.
    have first : Fits e.val (hd.val.take f.val) := fits.part (fun m hm => by rw [both]; exact List.mem_append_left _ (List.mem_of_mem_take hm)) (by
      have : most (hd.val.map piece) = most ((hd.val.take f.val).map piece)+most ((hd.val.drop f.val).map piece) := by
        rw [← most_append,← List.map_append,List.take_append_drop]
      omega)
    have split := stop_split (ns := hd.val.map piece) (i := f.val) (by simpa using lt)
      (fun p hp => by obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp; simpa [piece] using best n hn) e.val
    simp only [List.getElem_map,← List.map_take,← List.map_drop] at split
    have before := stop_most ((hd.val.take f.val).map piece) e.val
    obtain ⟨a,fold,av⟩ := fold_ok lay_out.closure_2.Insts.CoreOpsFunctionFnMutPairU64Shared3NeedsU64 () (fun e n small room => by
      obtain ⟨a,next,av⟩ := next_ok e n small room
      obtain ⟨b,add,add',bv⟩ := after_ok av room
      exact ⟨b,by simp [lay_out.closure_2.Insts.CoreOpsFunctionFnMutPairU64Shared3NeedsU64.call_mut,next,add,add',lift],bv⟩)
      (.from (hd.val.slice 0 f.val) (by have := hd.property; simp [List.slice])) _ 0 e rfl (by simpa [List.slice] using first)
    have av : a.val = stop e.val ((hd.val.take f.val).map piece) := by simpa [List.slice] using av
    have whole : most (hd.val.map piece) = most ((hd.val.take f.val).map piece)+((piece hd.val[f.val]).most+most ((hd.val.drop (f.val+1)).map piece)) :=
      (congrArg (fun l => most (l.map piece)) (show hd.val = hd.val.take f.val ++ hd.val[f.val] :: hd.val.drop (f.val+1) by
        rw [← List.drop_eq_getElem_cons lt,List.take_append_drop])).trans (by rw [List.map_append,most_append]; rfl)
    obtain ⟨r,next',rv⟩ := next_ok a hd.val[f.val] (fits.1 _ (by rw [both]; exact List.mem_append_left _ (List.getElem_mem lt))) (by have := fits.2; omega)
    have sum : r.val+l.val = stop e.val (hd.val.map piece) := by rw [split,rv,av,len]; rfl
    obtain ⟨e2,add,add',ev⟩ := Straight.plus64 r l (by have := fits.2; rw [limit]; omega)
    have ev : e2.val = stop e.val (hd.val.map piece) := ev.trans sum
    obtain ⟨starts1,push,pv⟩ : ∃ w, alloc.vec.Vec.push starts e = ok w ∧ w.val = starts.val ++ [e] := by
      simp only [List.length_cons] at room
      unfold alloc.vec.Vec.push
      dsimp only
      rw [dite_eq_left (by simp; omega)]
      exact ⟨_,rfl,by simp⟩
    obtain ⟨p,shl,shl',p2⟩ := shifted hd.val[f.val].align (fits.1 _ (by rw [both]; exact List.mem_append_left _ (List.getElem_mem lt)))
    have g2 : (core.cmp.impls.OrdU64.max g p).val = widest g.val hd.val := by
      rw [widest_is ⟨_,List.getElem_mem lt,rfl⟩ best,← p2]; simp
    obtain ⟨last,wide,out,run,lv,wv,new,nv,sv⟩ := ih (i+1) {rest with rest := tl} e2 (core.cmp.impls.OrdU64.max g p) starts1 rfl tail later
      (fits.part (fun m hm => by rw [both]; exact List.mem_append_right _ hm) (by dsimp only; omega)) (by rw [pv]; simp at room ⊢; omega)
    refine ⟨last,wide,out,?_,by rw [lv,ev,both,List.map_append,stop_append],by rw [wv,g2,both,widest_append],e::new,by rw [nv,pv]; simp,?_⟩
    · have at' : Slice.index_usize hd f = ok hd.val[f.val] := by simp [Slice.index_usize,List.getElem?_eq_getElem lt]
      have pair : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next (core.iter.traits.iterator.IteratorChunks Needs)
          (core.iter.traits.iterator.IteratorSliceIter (Std.Usize × Std.U64 × Bool)) ⟨rest,⟨runs,i⟩⟩ =
          ok (some (hd,(f,l,raw)),⟨{rest with rest := tl},⟨runs,i+1⟩⟩) := by
        simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,next,next_shared,here]
      have front : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Needs) hd ⟨f⟩ =
          ok (.from (hd.val.slice 0 f.val) (by have := hd.property; simp [List.slice])) := by
        simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
        rw [ite_eq_left (Nat.le_of_lt lt)]
      unfold lay_out_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      unfold lay_out_loop.body
      dsimp only
      refine (Straight.pass pair _).trans ?_
      refine (Straight.pass push _).trans ?_
      refine (Straight.pass front _).trans ?_
      refine (Straight.pass (shared _) _).trans ?_
      refine (Straight.pass fold _).trans ?_
      refine (Straight.pass at' _).trans ?_
      refine (Straight.pass next' _).trans ?_
      simp only [add,add',shl,shl',lift,bind_ok]
    · rw [cut,List.map_cons,List.map_cons,sv,ev]
      rfl

private theorem run_size : ∃ n : Std.Usize, RUN = ok n ∧ 0 < n.val ∧ 2*n.val ≤ Std.Usize.max := by
  obtain ⟨n,one,is⟩ := Straight.sizeOne 13#i32 (by decide)
  have is : n.val = 8192 := is
  exact ⟨n,by unfold RUN; exact one,by omega,by rw [is]; scalar_tac⟩

private theorem most_flatten : ∀ (l : List (List Piece)) (ns : List Piece), ns ∈ l → most ns ≤ most l.flatten
  | l::ls, ns, h => by
    rw [List.flatten_cons,most_append]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := most_flatten ls ns h; omega

/-- Where a piece begins, and how much is left from there. -/
private theorem begun : ∀ (l : List (List Piece)) (e i : Nat) (h : i < l.length), ∃ b, (OffsetRuns.starts e l)[i]? = some b ∧ b+most l[i] ≤ e+most l.flatten
  | ns::l, e, 0, _ => ⟨e,rfl,by simp only [List.getElem_cons_zero,List.flatten_cons,most_append]; omega⟩
  | ns::l, e, i+1, h => by
    obtain ⟨b,hb,le⟩ := begun l (stop e ns) i (by simpa using h)
    have := stop_most ns e
    refine ⟨b,by simpa [OffsetRuns.starts] using hb,?_⟩
    simp only [List.getElem_cons_succ,List.flatten_cons,most_append]
    omega

private theorem raws : ∀ (l : List (Slice Needs)) (ms : List (Std.Usize × Std.U64 × Bool)), List.Forall₂ (fun p m => Measured p.val m) l ms →
    ms.any (·.2.2) = ((l.map (·.val)).flatten).any (·.raw)
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.any_cons,List.map_cons,List.flatten_cons,List.any_append,raws _ _ t,h.choose_spec.2.2]

/-- **On several threads the offsets are the same.** -/
theorem lay_out_ok (par : Par) (needs : Slice Needs) (offs : Slice Std.U64) (e g : Std.U64) (raw : Bool) (len : offs.val.length = needs.val.length)
    (fits : Fits e.val needs.val) :
    ∃ last wide out, lay_out par needs offs (e,raw,g) = ok ((last,raw || needs.val.any (·.raw),wide),out) ∧ last.val = stop e.val (needs.val.map piece) ∧ wide.val = widest g.val needs.val ∧
      Wrote e.val needs.val out.val := by
  obtain ⟨n,size,pos,_⟩ := run_size
  have flat : ((pieces n.val needs).map (fun p => p.val.map piece)).flatten = needs.val.map piece := by
    have := congrArg (List.map piece) (ParLaws.pieces_flatten n.val pos needs)
    rw [List.map_flatten,List.map_map] at this
    exact this
  have part : ∀ p ∈ pieces n.val needs, (∀ m ∈ p.val, m ∈ needs.val) ∧ 0 < p.val.length := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hp
    refine ⟨fun m hm => ?_,?_⟩
    · rw [← ParLaws.pieces_flatten n.val pos needs]
      exact List.mem_flatten_of_mem (List.mem_map_of_mem hp) hm
    · rw [ParLaws.pieces_get,List.length_take,List.length_drop]
      rw [ParLaws.pieces_length] at hi
      have := (Nat.lt_div_iff_mul_lt pos).mp hi
      omega
  have sub : ∀ p ∈ pieces n.val needs, most (p.val.map piece) ≤ most (needs.val.map piece) := fun p hp => by
    rw [← flat]; exact most_flatten _ _ (List.mem_map_of_mem hp)
  -- The workers measure their pieces.
  obtain ⟨ms,all,good⟩ := ParLaws.each_ok (lay_out.closure_1.Insts.CoreOpsFunctionFnTupleShared3SliceNeedsTupleUsizeU64Bool.call ()) (fun p m => Measured p.val m)
    (pieces n.val needs) fun p hp => measured p e.val (fits.part (part p hp).1 (by have := sub p hp; omega)) (part p hp).2
  have count : ms.length = (pieces n.val needs).length := good.length_eq.symm
  have few : (pieces n.val needs).length ≤ needs.val.length := by
    rw [ParLaws.pieces_length]
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pos).mpr ?_)
    rcases Nat.eq_zero_or_pos needs.val.length with z | z
    · rw [z]; simp; omega
    · have := Nat.mul_le_mul_left needs.val.length pos
      rw [Nat.succ_mul]; omega
  have cap : needs.val.length ≤ Std.Usize.max := needs.property
  have gives := ParLaws.gives_map lay_out.closure_1.Insts.CoreOpsFunctionFnTupleShared3SliceNeedsTupleUsizeU64Bool () (ParLaws.gives_chunks par needs n) all
  obtain ⟨runs,coll,rv⟩ := ParLaws.collect_ok gives (by omega)
  have dv : runs.deref.val = runs.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨last,wide,starts,loop_,lv,wv,new,nv,sv⟩ := begins n pos runs.deref ms 0 ⟨needs,n,pos⟩ e g (alloc.vec.Vec.with_capacity Std.U64 (alloc.vec.Vec.len runs)) rfl
    (by rw [List.drop_zero,dv]; exact rv) good fits (by simp [alloc.vec.Vec.with_capacity]; omega)
  have nv : starts.val = new := by simpa [alloc.vec.Vec.with_capacity] using nv
  subst nv
  have total : starts.val.length = (pieces n.val needs).length := by
    have := congrArg List.length sv
    simpa [OffsetRuns.starts_length] using this
  have same : (pieces n.val offs).length = (pieces n.val needs).length := by simp only [ParLaws.pieces_length,len]
  -- Each of them writes from where its piece begins.
  have write : ∀ x ∈ ((pieces n.val offs).zip (pieces n.val needs)).zip starts.val, ∃ out,
      lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple.call () x = ok out ∧ Wrote x.2.val x.1.2.val out.val := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_zip] at hi
    simp only [List.getElem_zip]
    refine written _ _ _ ?_ ?_
    · rw [ParLaws.pieces_get,ParLaws.pieces_get]
      simp only [List.length_take,List.length_drop,len]
    · have here : i < (pieces n.val needs).length := by omega
      obtain ⟨b,hb,le⟩ := begun ((pieces n.val needs).map fun p => p.val.map piece) e.val i (by simpa using here)
      rw [← sv,List.getElem?_map,List.getElem?_eq_getElem (show i < starts.val.length by omega)] at hb
      have hb : (starts.val[i]'(by omega)).val = b := by simpa using hb
      rw [hb]
      rw [flat] at le
      simp only [List.getElem_map] at le
      exact fits.part (part _ (List.getElem_mem here)).1 le
  obtain ⟨outs,wrote,right⟩ := ParLaws.each_ok _ _ _ write
  have number : outs.length = (pieces n.val needs).length := by
    have := right.length_eq
    simp only [List.length_zip] at this
    omega
  have each_ : ∀ (i : Nat) (h : i < outs.length), Wrote (starts.val[i]'(by omega)).val ((pieces n.val needs)[i]'(by omega)).val outs[i].val := by
    intro i h
    have := (List.forall₂_iff_get.mp right).2 i (by simp only [List.length_zip]; omega) h
    simpa only [List.get_eq_getElem,List.getElem_zip] using this
  obtain ⟨after_,put_,is⟩ := ParLaws.lends_chunks_mut par offs n pos outs (by
    refine List.ext_getElem (by simp only [List.length_map]; omega) fun i a b => ?_
    simp only [List.length_map] at a
    have w := congrArg List.length (each_ i a)
    simp only [List.length_map,offsets_length] at w
    simp only [List.getElem_map,w]
    rw [ParLaws.pieces_get,ParLaws.pieces_get]
    simp only [List.length_take,List.length_drop,len])
  refine ⟨last,wide,after_.slice,?_,lv,wv,?_⟩
  · have zipped := ParLaws.zip_parallel (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64)
      (into := rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Needs)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Needs)
      (out := inferInstance) (⟨par,needs,n⟩ : rayon.slice.chunks.Chunks Needs) (ParLaws.gives_chunks_mut par offs n)
    have both := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64)
      (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Needs) (ParLaws.gives_chunks_mut par offs n) (ParLaws.gives_chunks par needs n)
    obtain ⟨par',zipped'⟩ := ParLaws.zip_ok (left := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
        (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64) (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Needs))
      (into := alloc.vec.Vec.Insts.RayonIterIntoParallelIteratorIntoIterT Std.U64) (right := rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator Std.U64)
      (out := inferInstance) (z := starts) (fun par => (⟨par,starts⟩ : rayon.vec.IntoIter Std.U64)) both fun _ => rfl
    have ran := ParLaws.for_each_ok (lends := inferInstance)
      (fn := lay_out.closure_3.Insts.CoreOpsFunctionFnTuplePairPairMut3SliceU64Shared4SliceNeedsU64Tuple) ()
      (ParLaws.gives_zip (left := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
        (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U64) (rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Needs))
        (right := rayon.vec.IntoIter.Insts.RayonIterIndexedParallelIterator Std.U64) both (ParLaws.gives_vec par' starts))
      wrote (after := ⟨⟨after_,⟨par,needs,n⟩⟩,⟨par',starts⟩⟩) (by
        change Std.bind (Std.bind (Lends.put _ _) _) _ = _
        rw [put_]
        simp)
    have some_raw : runs.val.any (·.2.2) = needs.val.any (·.raw) := by
      rw [rv,← ParLaws.pieces_flatten n.val pos needs]
      exact raws _ _ good
    have any := core.slice.iter.IteratorSliceIter.any_eq lay_out.closure_4.Insts.CoreOpsFunctionFnMutTupleShared3TupleUsizeU64BoolBool ()
      (fun n => n.2.2) (fun _ => rfl) runs.deref 0
    have chunks_ : core.slice.Slice.chunks needs n = ok ⟨needs,n,pos⟩ := by simp [core.slice.Slice.chunks,pos]
    unfold lay_out
    refine (Straight.pass size _).trans ?_
    refine (Straight.pass (ParLaws.chunks_ok par needs pos) _).trans ?_
    refine (Straight.pass (x := (⟨⟨par,needs,n⟩,()⟩ : rayon.iter.map.Map (rayon.slice.chunks.Chunks Needs) lay_out.closure_1)) rfl _).trans ?_
    refine (Straight.pass coll _).trans ?_
    refine (Straight.pass chunks_ _).trans ?_
    refine (Straight.pass (show core.iter.traits.iterator.Iterator.zip.trait_default (core.iter.traits.iterator.IteratorChunks Needs)
      (core.iter.traits.collect.IntoIteratorSharedVec (Std.Usize × Std.U64 × Bool)) ⟨needs,n,pos⟩ runs = ok ⟨⟨needs,n,pos⟩,⟨runs.deref,0⟩⟩ by
        simp [core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
          alloc.vec.IntoIteratorSharedVec.into_iter,shared]) _).trans ?_
    refine (Straight.pass loop_ _).trans ?_
    refine (Straight.pass (ParLaws.chunks_mut_ok par offs pos) _).trans ?_
    refine (Straight.pass (ParLaws.chunks_ok par needs pos) _).trans ?_
    refine (Straight.pass zipped _).trans ?_
    refine (Straight.pass zipped' _).trans ?_
    refine (Straight.pass ran _).trans ?_
    cases raw with
    | true => simp
    | false =>
      refine (Straight.pass (shared _) _).trans ?_
      refine (Straight.pass any _).trans ?_
      simp only [List.drop_zero,dv,some_raw,Bool.false_or]
      rfl
  · unfold Wrote
    rw [is,List.map_flatten,List.map_map,← flat,offsets_flatten,← sv]
    refine congrArg List.flatten (List.ext_getElem (by simp only [List.length_map,List.length_zipWith]; omega) fun i a b => ?_)
    simp only [List.length_map] at a
    simp only [List.getElem_map,List.getElem_zipWith,Function.comp]
    exact each_ i a

/-- **What a section's contributions get.** Rust goes one of three ways, by their number and by what a merge left there. All give the same. -/
theorem fill_ok (par : Par) (os : OutSec) (needs : Slice Needs) (offs : Slice Std.U64) (len : offs.val.length = needs.val.length)
    (fits : Fits os.size.val needs.val) :
    ∃ os' out, fill par os needs offs = ok (os',out) ∧ Wrote os.size.val needs.val out.val ∧ Grown os os' needs.val := by
  obtain ⟨n,size,_,small⟩ := run_size
  obtain ⟨os',it,out,run,its,wrote,grown⟩ := one_by_one needs offs len needs.val 0 os (fun t => t) [] (by simp) fits (fun t _ => by simp)
  have its : it.slice.val = out := by simpa using its
  have run' : fill_loop1 ⟨needs,0⟩ (fun t => t) os ⟨offs,0⟩ = ok (os',it) := run
  obtain ⟨m,mul,mul',_⟩ := Straight.timesSize 2#usize n (by simpa using small)
  unfold fill
  simp only [size,bind_ok,mul,mul',lift,shared,taken]
  split
  · exact ⟨os',it.slice,by simp [run],its ▸ wrote,grown⟩
  · cases capped : os.initialized_size with
    | some c => exact ⟨os',it.slice,by simp [run'],its ▸ wrote,grown⟩
    | none =>
      obtain ⟨last,wide,out,run,lv,wv,wrote⟩ := lay_out_ok par needs offs os.size os.align os.has_raw len fits
      refine ⟨{os with align := wide, size := last, has_raw := os.has_raw || needs.val.any (·.raw)},out,by simp [run,capped],wrote,?_,lv,rfl,wv,fun h => h⟩
      simp

/-! ## All output sections -/

abbrev Row := bald_pe_write_types.InputSectionRef × bald_pe_write_types.OutputSectionId × Std.U64

/-- The number of the output section that a contribution goes to. -/
def out (c : Row) : Nat := (UScalar.cast .Usize c.2.1 : Std.Usize).val

/-- **What `offsets_by_output` returns.** The contributions of each output section, the first of which has number `k`, are together. They get offsets one after
another, and the section grows by them. -/
inductive Laid : Nat → List Row → List Needs → List OutSec → List Std.U64 → List OutSec → Prop
  | nil {k} : Laid k [] [] [] [] []
  | cons {k cs cs' ns ns' os oss offs offs' os' oss'} (own : ∀ c ∈ cs, out c = k) (count : cs.length = ns.length) (wrote : Wrote os.size.val ns offs)
      (grown : Grown os os' ns) (rest : Laid (k+1) cs' ns' oss offs' oss') :
      Laid k (cs++cs') (ns++ns') (os::oss) (offs++offs') (os'::oss')

/-- What the caller has made sure of: one row of needs for each contribution, in the order of the output sections, and no sum past 64 bits. -/
structure Sorted (k : Nat) (cs : List Row) (ns : List Needs) (oss : List OutSec) : Prop where
  count : cs.length = ns.length
  order : cs.Pairwise fun a b => out a ≤ out b
  from_ : ∀ c ∈ cs, k ≤ out c ∧ out c < k+oss.length
  aligns : ∀ n ∈ ns, n.align.val < 64
  room : ∀ os ∈ oss, os.size.val+most (ns.map piece) < 2^64

/-- Those up to number `i` come first. -/
private theorem parted {cs : List Row} (order : cs.Pairwise fun a b => out a ≤ out b) (i : Nat) :
    ∃ cut, cut ≤ cs.length ∧ ∀ j (h : j < cs.length), decide (out cs[j] ≤ i) = decide (j < cut) := by
  induction cs with
  | nil => exact ⟨0,by simp,fun j h => by simp at h⟩
  | cons c cs ih =>
    obtain ⟨first,order⟩ := List.pairwise_cons.mp order
    by_cases low : out c ≤ i
    · obtain ⟨cut,le,all⟩ := ih order
      refine ⟨cut+1,by simpa using le,fun j h => ?_⟩
      cases j with
      | zero => simpa using low
      | succ j => simpa using all j (by simpa using h)
    · refine ⟨0,Nat.zero_le _,fun j h => ?_⟩
      cases j with
      | zero => simpa using low
      | succ j =>
        have h : j < cs.length := by simpa using h
        have := first cs[j] (List.getElem_mem _)
        simp only [List.getElem_cons_succ,Nat.not_lt_zero,decide_false,decide_eq_false_iff_not]
        omega

private abbrev Iter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut OutSec)

private theorem all_sections (par : Par) (outsecs : Slice OutSec) : ∀ (oss : List OutSec) (i : Nat) (count : Std.Usize) (back : Slice Std.U64 → Slice Std.U64) (back1 : Iter → Iter)
    (contributions : Slice Row) (needs : Slice Needs) (rest : Slice Std.U64) (done : List Std.U64) (made : List OutSec), outsecs.val.drop i = oss → count.val = i →
    Sorted i contributions.val needs.val oss → rest.val.length = needs.val.length →
    (∀ s : Slice Std.U64, s.val.length = rest.val.length → (back s).val = done ++ s.val) →
    (∀ t : Iter, t.iter.slice.val.length = outsecs.val.length → (back1 t).iter.slice.val = made ++ t.iter.slice.val.drop i) →
    ∃ s it offs oss', offsets_by_output_loop ⟨⟨outsecs,i⟩,count⟩ back back1 par contributions needs rest = ok (s,it) ∧ s.val = done ++ offs ∧
      it.iter.slice.val = made ++ oss' ∧ Laid i contributions.val needs.val oss offs oss' := by
  intro oss
  induction oss with
  | nil =>
    intro i count back back1 contributions needs rest done made at_ hc sorted len hb hb1
    have past : outsecs.val.length ≤ i := by simpa using at_
    have none_ : contributions.val = [] := by
      cases h : contributions.val with
      | nil => rfl
      | cons c cs => have := sorted.from_ c (by simp [h]); simp at this; omega
    have none' : needs.val = [] := List.eq_nil_of_length_eq_zero (by rw [← sorted.count,none_]; rfl)
    have none'' : rest.val = [] := List.eq_nil_of_length_eq_zero (by rw [len,none']; rfl)
    refine ⟨back rest,back1 ⟨⟨outsecs,i⟩,count⟩,[],[],?_,by rw [hb _ rfl,none''],by rw [hb1 _ rfl,List.drop_eq_nil_of_le past],?_⟩
    · unfold offsets_by_output_loop
      refine LoopRounds.last ?_
      simp [offsets_by_output_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next_mut,next_mut,List.getElem?_eq_none past]
    · rw [none_,none']; exact .nil
  | cons os oss ih =>
    intro i count back back1 contributions needs rest done made at_ hc sorted len hb hb1
    have here : outsecs.val[i]? = some os := by rw [← List.head?_drop,at_]; rfl
    have tail : outsecs.val.drop (i+1) = oss := by rw [← List.drop_drop,at_]; rfl
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have cap : outsecs.val.length ≤ Std.Usize.max := outsecs.property
    -- Its contributions are the first ones.
    obtain ⟨cut,within,parts⟩ := parted sorted.order i
    obtain ⟨n,find,nv⟩ := Straight.result (core.slice.Slice.partition_point.spec
      offsets_by_output.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5TupleInputSectionRefOutputSectionIdU64Bool contributions count cut within (fun j h => by
        have := parts j h
        have le : (UScalar.cast .Usize contributions.val[j].2.1 ≤ count) ↔ out contributions.val[j] ≤ i := by rw [← hc]; rfl
        simp only [offsets_by_output.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5TupleInputSectionRefOutputSectionIdU64Bool,
          offsets_by_output.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5TupleInputSectionRefOutputSectionIdU64Bool.call_mut,
          bald_pe_write_types.OutputSectionId.index,bind_ok]
        exact congrArg (fun b => ok (b,count)) ((decide_eq_decide.mpr le).trans this)))
    have nv : n.val = cut := nv
    have within' : cut ≤ needs.val.length := sorted.count ▸ within
    have own : ∀ c ∈ contributions.val.take cut, out c = i := fun c hc => by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_take] at hj
      have := parts j (by omega)
      simp only [show j < cut by omega,decide_true,decide_eq_true_eq] at this
      have := (sorted.from_ _ (List.mem_of_mem_take hc)).1
      simp only [List.getElem_take] at this ⊢
      omega
    have more : ∀ c ∈ contributions.val.drop cut, i+1 ≤ out c ∧ out c < i+1+oss.length := fun c hc => by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hc
      simp only [List.length_drop] at hj
      have := parts (cut+j) (by omega)
      simp only [show ¬cut+j < cut by omega,decide_false,decide_eq_false_iff_not] at this
      have := (sorted.from_ _ (List.mem_of_mem_drop hc)).2
      simp only [List.getElem_drop,List.length_cons] at this ⊢
      omega
    have halves : needs.val = needs.val.take cut ++ needs.val.drop cut := (List.take_append_drop ..).symm
    have sums : most (needs.val.map piece) = most ((needs.val.take cut).map piece)+most ((needs.val.drop cut).map piece) := by
      rw [← most_append,← List.map_append,List.take_append_drop]
    -- The slices that the loop goes on with.
    obtain ⟨cs',hcs,cv⟩ : ∃ cs' : Slice Row, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Row) contributions ⟨n⟩ = ok cs' ∧
        cs'.val = contributions.val.drop cut := by
      refine ⟨contributions.drop n,?_,by simp [Slice.drop,nv]⟩
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      rw [ite_eq_left (show n.val ≤ contributions.length by rw [nv]; exact within)]
    obtain ⟨mine,others,hns,mv,ov⟩ : ∃ a b, core.slice.Slice.split_at needs n = ok (a,b) ∧ a.val = needs.val.take cut ∧ b.val = needs.val.drop cut := by
      unfold core.slice.Slice.split_at
      rw [dite_eq_left (show n.val ≤ needs.length by rw [nv]; exact within')]
      exact ⟨_,_,rfl,by simp [nv],by simp [nv]⟩
    obtain ⟨room,later,put_back,hsplit,rv,lv,together⟩ : ∃ a b back, core.slice.Slice.split_at_mut rest n = ok ((a,b),back) ∧ a.val = rest.val.take cut ∧
        b.val = rest.val.drop cut ∧ ∀ a' b' : Slice Std.U64, a'.val.length = a.val.length → b'.val.length = b.val.length → (back (a',b')).val = a'.val ++ b'.val := by
      unfold core.slice.Slice.split_at_mut
      rw [dite_eq_left (show n.val ≤ rest.length by rw [nv]; show cut ≤ rest.val.length; omega)]
      refine ⟨_,_,_,rfl,by simp [nv],by simp [nv],fun a' b' ha hb => ?_⟩
      dsimp only at ha hb ⊢
      rw [dite_eq_left ⟨by simpa using ha,by simpa using hb⟩]
      simp
    obtain ⟨os',offs,hfill,wrote,grown⟩ := fill_ok par os mine room (by rw [mv,rv,List.length_take,List.length_take,len])
      ⟨fun m hm => sorted.aligns m (by rw [mv] at hm; exact List.mem_of_mem_take hm),by have := sorted.room os (by simp); rw [mv]; omega⟩
    have ol : offs.val.length = room.val.length := by
      have := congrArg List.length wrote
      simp only [List.length_map,offsets_length] at this
      rw [this,mv,rv,List.length_take,List.length_take,len]
    obtain ⟨next_,plus,_,pv⟩ := Straight.plusSize count 1#usize (by simp; omega)
    have pv : next_.val = i+1 := by rw [← hc]; exact pv
    obtain ⟨s,it,offs',oss',run,sv,iv,laid⟩ := ih (i+1) next_ (fun s => back (put_back (offs,s)))
      (fun e => back1 {e with iter := put i e.iter (some os')}) cs' others later (done++offs.val) (made++[os']) tail pv
      ⟨by rw [cv,ov,List.length_drop,List.length_drop,sorted.count],by rw [cv]; exact sorted.order.sublist (List.drop_sublist _ _),by rw [cv]; exact more,
        fun m hm => sorted.aligns m (by rw [ov] at hm; exact List.mem_of_mem_drop hm),
        fun o ho => by have := sorted.room o (by simp [ho]); rw [ov]; omega⟩
      (by rw [lv,ov,List.length_drop,List.length_drop,len])
      (fun s hs => by
        have both := together offs s ol hs
        have size : (put_back (offs,s)).val.length = rest.val.length := by
          rw [both,List.length_append,ol,hs,rv,lv,List.length_take,List.length_drop]; omega
        rw [hb _ size,both,List.append_assoc])
      (fun t ht => by
        have at' : i < t.iter.slice.val.length := by omega
        rw [hb1 _ (by simpa [put,Slice.setAtNat] using ht)]
        have : (t.iter.slice.val.set i os').drop i = os' :: t.iter.slice.val.drop (i+1) := by
          rw [List.drop_eq_getElem_cons (by simpa using at')]
          simp [List.drop_set]
        simp [put,Slice.setAtNat,this])
    refine ⟨s,it,offs.val++offs',os'::oss',?_,by rw [sv,List.append_assoc],by rw [iv]; simp,?_⟩
    · unfold offsets_by_output_loop at run ⊢
      refine (LoopRounds.more ?_).trans run
      have pair : core.iter.adapters.enumerate.IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut OutSec) ⟨⟨outsecs,i⟩,count⟩ =
          ok (some (count,os),⟨⟨outsecs,i+1⟩,next_⟩,fun later y => {later with iter := put i later.iter (y.map Prod.snd)}) := by
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next_mut,next_mut,here,plus]
      have swapped : core.mem.take_borrowed (MutSlice.Insts.CoreDefaultDefault Std.U64) rest = ok (rest,Slice.from [] (by simp),fun _ taken => taken) := by
        simp [core.mem.take_borrowed,MutSlice.Insts.CoreDefaultDefault,MutSlice.Insts.CoreDefaultDefault.default]
      unfold offsets_by_output_loop.body
      dsimp only
      refine (Straight.pass pair _).trans ?_
      refine (Straight.pass find _).trans ?_
      refine (Straight.pass hcs _).trans ?_
      refine (Straight.pass hns _).trans ?_
      refine (Straight.pass swapped _).trans ?_
      refine (Straight.pass hsplit _).trans ?_
      refine (Straight.pass hfill _).trans ?_
      rfl
    · rw [← List.take_append_drop cut contributions.val,halves,← cv,← ov,← mv]
      exact .cons own (by rw [mv,List.length_take,List.length_take,sorted.count]) wrote grown laid

/-- **The offsets of all contributions,** if they are in the order of the output sections. -/
theorem offsets_ok (par : Par) (contributions : Slice Row) (needs : Slice Needs) (outsecs : Slice OutSec)
    (sorted : Sorted 0 contributions.val needs.val outsecs.val) :
    ∃ offs oss, offsets_by_output par contributions needs outsecs = ok (offs,oss) ∧ Laid 0 contributions.val needs.val outsecs.val offs.val oss.val := by
  have each_ := ParLaws.each_pure (offsets_by_output.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call ()) (fun _ => 0#u64)
    (rayon.range.IterUsize.items ⟨0#usize,Slice.len needs⟩) fun _ _ => rfl
  have numbers : (rayon.range.IterUsize.items ⟨0#usize,Slice.len needs⟩).length = needs.val.length := by
    simp [rayon.range.IterUsize.items]
  obtain ⟨zeros,coll,zv⟩ := ParLaws.collect_ok (ParLaws.gives_map offsets_by_output.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 ()
    (ParLaws.gives_numbers par ⟨0#usize,Slice.len needs⟩) each_) (by rw [List.length_map,numbers]; exact needs.property)
  have zl : zeros.deref.val.length = needs.val.length := by
    have : zeros.deref.val = zeros.val := by simp [alloc.vec.Vec.deref]
    rw [this,zv,List.length_map,numbers]
  obtain ⟨s,it,offs,oss,run,sv,iv,laid⟩ := all_sections par outsecs outsecs.val 0 0#usize (fun s => s) (fun e => e) contributions needs zeros.deref [] []
    (by simp) rfl sorted zl (by simp) (by simp)
  obtain ⟨back,whole,bv⟩ : ∃ back, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFullSlice Std.U64) zeros () = ok (zeros.deref,back) ∧
      ∀ s, (back s).val = s.val := by
    refine ⟨fun s => ⟨s⟩,?_,fun s => rfl⟩
    have same : zeros.deref = zeros.slice := Slice.ext _ _ (by simp only [alloc.vec.Vec.deref,Slice.from_val]; rfl)
    rw [same]
    simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeFullSlice.index_mut,bind_tc_ok]
    rfl
  refine ⟨back s,it.iter.slice,?_,by rw [bv,sv]; simpa [iv] using laid⟩
  unfold offsets_by_output
  refine (Straight.pass (x := (⟨par,⟨0#usize,Slice.len needs⟩⟩ : rayon.range.Iter Std.Usize)) rfl _).trans ?_
  refine (Straight.pass (x := (⟨⟨par,⟨0#usize,Slice.len needs⟩⟩,()⟩ : rayon.iter.map.Map (rayon.range.Iter Std.Usize) offsets_by_output.closure)) rfl _).trans ?_
  refine (Straight.pass coll _).trans ?_
  refine (Straight.pass whole _).trans ?_
  refine (Straight.pass (taken outsecs) _).trans ?_
  refine (Straight.pass (x := ((⟨⟨outsecs,0⟩,0#usize⟩,core.iter.adapters.enumerate.Enumerate.iter) : Iter × (Iter → core.slice.iter.IterMut OutSec))) rfl _).trans ?_
  refine (Straight.pass run _).trans ?_
  rfl

#print axioms fill_ok
#print axioms offsets_ok
end PeOffsets
