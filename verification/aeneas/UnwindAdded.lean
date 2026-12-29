import UnwindEncoding
import UnwindMerging

/-! Functions that have only a record in `__eh_frame` get an entry that leads to it, unless they have one of their own. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary boundary_run key Ordered)
open UnwindFinish (step_eq)
namespace UnwindAdded

set_option linter.unusedSimpArgs false

/-! ## Whether a function has an entry -/

/-- The first entry at an offset starts a function. -/
def covers (es : List Item) (at_ : Nat) : Bool := (es.find? (·.func_off.val = at_)).any (!Boundary ·)

/-- `next` has passed only entries before `at_`. -/
def Passed (es : List Item) (next : Std.Usize) (at_ : Nat) : Prop := ∀ e ∈ es.take next.val, e.func_off.val < at_

theorem has_entry_run (es : Slice Item) (sorted : Ordered es.val) (at_ : Std.U32) : ∀ (n : Nat) (next : Std.Usize), es.val.length-next.val = n →
    next.val ≤ es.val.length → Passed es.val next at_.val →
    ∃ next', has_entry es next at_ = ok (covers es.val at_.val,next') ∧ next'.val ≤ es.val.length ∧ Passed es.val next' at_.val := by
  have top : es.val.length ≤ Std.Usize.max := es.property
  intro n
  induction n with
  | zero =>
    intro next left le passed
    refine ⟨next,LoopRounds.last ?_,le,passed⟩
    have all : covers es.val at_.val = false := by
      rw [Passed,List.take_of_length_le (by omega)] at passed
      unfold covers
      rw [List.find?_eq_none.mpr fun e mem => by have := passed e mem; simp; omega]; rfl
    have : ¬ next < es.len := by change ¬ next.val < es.val.length; omega
    simp only [has_entry_loop.body,this,ite_false,all]
  | succ n ih =>
    intro next left le passed
    have inside : next.val < es.val.length := by omega
    have more : next < es.len := inside
    have index : Slice.index_usize es next = ok es.val[next.val] := by
      simp only [Slice.index_usize,Slice.getElem?_Usize_eq,List.getElem?_eq_getElem inside]; rfl
    by_cases far : es.val[next.val].func_off ≥ at_
    · refine ⟨next,LoopRounds.last ?_,le,passed⟩
      simp only [has_entry_loop.body,more,ite_true,index,step_eq,bind_ok,far]
      have skip : es.val.find? (·.func_off.val = at_.val) = (es.val.drop next.val).find? (·.func_off.val = at_.val) := by
        conv => lhs; rw [← List.take_append_drop next.val es.val]
        rw [List.find?_append,List.find?_eq_none.mpr fun e mem => by have := passed e mem; simp; omega]; rfl
      rw [List.drop_eq_getElem_cons inside] at skip
      by_cases same : es.val[next.val].func_off = at_
      · replace skip := skip.trans (List.find?_cons_of_pos (p := fun x : Item => decide (x.func_off.val = at_.val)) (decide_eq_true (congrArg UScalar.val same)))
        simp only [same,ite_true,boundary_run,step_eq,bind_ok,covers,skip,Option.any_some]
        cases Boundary es.val[next.val] <;> rfl
      · have none : covers es.val at_.val = false := by
          unfold covers
          rw [skip,List.find?_eq_none.mpr]; · rfl
          intro e mem
          have after : es.val[next.val].func_off.val ≤ e.func_off.val := by
            rcases List.mem_cons.mp mem with rfl | mem
            · exact Nat.le_refl _
            · have := sorted
              rw [← List.take_append_drop next.val es.val,List.drop_eq_getElem_cons inside] at this
              have := (List.pairwise_cons.mp (List.pairwise_append.mp this).2.1).1 e mem
              unfold key at this
              have := Bool.toNat_le (Boundary es.val[next.val]); have := Bool.toNat_le (Boundary e); omega
          have : es.val[next.val].func_off.val ≠ at_.val := fun h => same (UScalar.eq_of_val_eq h)
          have : at_.val ≤ es.val[next.val].func_off.val := far
          simp; omega
        simp only [same,ite_false,none]
    · have before : es.val[next.val].func_off.val < at_.val := Nat.lt_of_not_le far
      obtain ⟨next',add,wrap,isn⟩ := Straight.plusSize next 1#usize (by simp; omega)
      have isn : next'.val = next.val+1 := isn
      obtain ⟨last,run,le',passed'⟩ := ih next' (by omega) (by omega) (by
        intro e mem
        rw [isn,List.take_succ_eq_append_getElem inside] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact passed e mem
        · rw [List.mem_singleton.mp mem]; exact before)
      refine ⟨last,(LoopRounds.more ?_).trans run,le',passed'⟩
      simp only [has_entry_loop.body,more,ite_true,index,step_eq,bind_ok,far,ite_false,add,wrap,lift]

/-! ## The entries of records -/

/-- Whether an address is in a section with code. -/
def IsCode (out : List bald_macho_core.OutSec) (a : Nat) : Prop := ∃ s ∈ out,
  s.flags &&& (bald_macho_types.S_ATTR_PURE_INSTRUCTIONS ||| bald_macho_types.S_ATTR_SOME_INSTRUCTIONS) ≠ 0#u32 ∧ s.addr.val ≤ a ∧
    a < s.addr.val+s.extent.size.val

open Classical in
/-- The offset of a record's function, if it has any code in the image. -/
noncomputable def spotOf (inputs : UnwindInfoInputs) (f : bald_macho_unwind.Fde) : Option Nat :=
  if f.length.val ≠ 0 ∧ IsCode inputs.out_secs.val f.address.val ∧ inputs.base.val ≤ f.address.val ∧ f.address.val-inputs.base.val < 2^32
    then some (f.address.val-inputs.base.val) else none

/-- The entry that leads to a record, and one that ends the function. -/
def Leads (inputs : UnwindInfoInputs) (f : bald_macho_unwind.Fde) (at_ : Nat) (es : List Item) : Prop :=
  ∃ e : Item, e.func_off.val = at_ ∧ e.lsda_off = none ∧ (∃ m, dwarf_mode inputs.arch = ok m ∧ deferred m f.offset = ok e.encoding) ∧
    ∃ stop : Item, stop.func_off.val = at_+f.length.val ∧ stop.encoding = 0#u32 ∧ stop.lsda_off = none ∧ es = [e,stop]

/-- What is added for a list of records. -/
inductive Adds (inputs : UnwindInfoInputs) (covered : Nat → Bool) : List bald_macho_unwind.Fde → List Item → Prop
  | nil : Adds inputs covered [] []
  | skip {f fs es} : (∀ a ∈ spotOf inputs f, covered a = true) → Adds inputs covered fs es → Adds inputs covered (f :: fs) es
  | lead {f fs a new es} : spotOf inputs f = some a → covered a = false → Leads inputs f a new → Adds inputs covered fs es →
      Adds inputs covered (f :: fs) (new ++ es)

/-- The functions end below 4 GiB. -/
def Short (inputs : UnwindInfoInputs) (fs : List bald_macho_unwind.Fde) : Prop := ∀ f ∈ fs, ∀ a ∈ spotOf inputs f, a+f.length.val < 2^32

/-- The sections lie below 2^64. -/
def Whole (out : List bald_macho_core.OutSec) : Prop := ∀ s ∈ out, s.addr.val+s.extent.size.val < 2^64

theorem contains_run (a b x : Std.U64) : core.ops.range.Range.contains core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 core.cmp.PartialOrdU64 ⟨a,b⟩ x =
    ok (decide (a.val ≤ x.val) && decide (x.val < b.val)) := by
  unfold core.ops.range.Range.contains
  refine (Straight.pass (x := decide (a.val ≤ x.val)) rfl _).trans ?_
  by_cases low : a.val ≤ x.val
  · simp only [low,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,Bool.true_and]; rfl
  · simp only [low,decide_false,Bool.not_false,ite_true,Bool.false_and]

theorem code_run {T : Type} (cov : core.ops.function.FnMut T Std.U32 Bool) (out : Slice bald_macho_core.OutSec) (whole : Whole out.val) (a : Std.U64) :
    ∃ b, add_dwarf_entries.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call cov out a = ok b ∧ (b = true ↔ IsCode out.val a.val) := by
  classical
  let test : bald_macho_core.OutSec → Bool := fun s => decide (s.flags &&& (bald_macho_types.S_ATTR_PURE_INSTRUCTIONS |||
    bald_macho_types.S_ATTR_SOME_INSTRUCTIONS) ≠ 0#u32 ∧ s.addr.val ≤ a.val ∧ a.val < s.addr.val+s.extent.size.val)
  obtain ⟨i,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice out 0).any
    (add_dwarf_entries.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5OutSecBool cov) a test (by
      intro s mem
      have fits := whole s mem
      obtain ⟨e,add,wrap,ise⟩ := Straight.plus64 s.addr s.extent.size (by scalar_tac)
      change add_dwarf_entries.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5OutSecBool.call_mut cov a s = _
      by_cases flag : s.flags &&& (bald_macho_types.S_ATTR_PURE_INSTRUCTIONS ||| bald_macho_types.S_ATTR_SOME_INSTRUCTIONS) = 0#u32
      · have no : ((0#u32 : Std.U32) != 0#u32) = false := rfl
        simp only [add_dwarf_entries.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5OutSecBool.call_mut,lift,step_eq,bind_ok,flag,no,
          Bool.false_eq_true,ite_false,test,ne_eq,not_true_eq_false,false_and,decide_false]
      · simp only [add_dwarf_entries.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared5OutSecBool.call_mut,lift,step_eq,bind_ok,
          bald_macho_core.SectionExtent.allocated,add,wrap,contains_run]
        have yes : ((s.flags &&& (bald_macho_types.S_ATTR_PURE_INSTRUCTIONS ||| bald_macho_types.S_ATTR_SOME_INSTRUCTIONS)) != 0#u32) = true := by
          simpa using flag
        simp only [yes,ite_true,ise,test,ne_eq,flag,not_false_eq_true,decide_true,Bool.true_and,Bool.decide_and])
  refine ⟨out.val.any test,?_,by simp [IsCode,test]⟩
  unfold add_dwarf_entries.closure.Insts.CoreOpsFunctionFnTupleU64Bool.call
  refine (Straight.pass (x := (⟨out,0⟩ : core.slice.iter.Iter _)) rfl _).trans ?_
  exact Straight.pass run _

/-- A test that knows whether a function is covered, if it is asked in order. -/
structure Tells {T : Type} (cov : core.ops.function.FnMut T Std.U32 Bool) (covered : Nat → Bool) (state : T → Nat → Prop) : Prop where
  asks : ∀ s (k : Nat) (a : Std.U32), state s k → k ≤ a.val → ∃ s', cov.call_mut s a = ok (covered a.val,s') ∧ state s' a.val

/-- The end of the last function. -/
def ends (es : List Item) (limit : Nat) : Nat := es.foldl (fun n e => max n e.func_off.val) limit

theorem ends_append (es fs : List Item) (limit : Nat) : ends (es ++ fs) limit = ends fs (ends es limit) := List.foldl_append ..

theorem adds_run {T : Type} {cov : core.ops.function.FnMut T Std.U32 Bool} {covered : Nat → Bool} {state : T → Nat → Prop} (tells : Tells cov covered state)
    (inputs : UnwindInfoInputs) (whole : Whole inputs.out_secs.val) : ∀ (fs : List bald_macho_unwind.Fde) (iter : core.slice.iter.Iter bald_macho_unwind.Fde)
    (entries : alloc.vec.Vec Item) (limit : Std.U32) (s : T) (k : Nat), iter.slice.val.drop iter.i = fs → state s k →
    fs.Pairwise (fun f g => f.address.val ≤ g.address.val) → (∀ f ∈ fs, inputs.base.val+k ≤ f.address.val ∨ spotOf inputs f = none) → Short inputs fs →
    entries.val.length+2*fs.length ≤ Std.Usize.max →
    ∃ out limit' s' new, add_dwarf_entries_loop cov iter entries limit s inputs.arch inputs.base inputs.out_secs = ok (out,limit',s') ∧
      out.val = entries.val ++ new ∧ Adds inputs covered fs new ∧ limit'.val = ends new limit.val
  | [], iter, entries, limit, s, _, rest, _, _, _, _, _ => by
    refine ⟨entries,limit,s,[],LoopRounds.last ?_,by simp,.nil,rfl⟩
    have := LoopRounds.noItem iter.slice iter.i rest
    simp only [add_dwarf_entries_loop.body,this,step_eq,bind_ok,uncurry]
  | f :: fs, iter, entries, limit, s, k, rest, holds, sorted, low, short, room => by
    obtain ⟨next,rest',_⟩ := LoopRounds.item iter.slice iter.i f fs rest
    have ⟨after,sorted'⟩ := List.pairwise_cons.mp sorted
    simp only [List.length_cons] at room
    have passed : (∀ a ∈ spotOf inputs f, covered a = true) → ∀ s', (∃ k', state s' k' ∧ ∀ g ∈ fs, inputs.base.val+k' ≤ g.address.val ∨ spotOf inputs g = none) →
        add_dwarf_entries_loop.body cov inputs.arch inputs.base inputs.out_secs iter entries limit s = ok (cont (⟨iter.slice,iter.i+1⟩,entries,limit,s')) →
        ∃ out limit' s' new, add_dwarf_entries_loop cov iter entries limit s inputs.arch inputs.base inputs.out_secs = ok (out,limit',s') ∧
          out.val = entries.val ++ new ∧ Adds inputs covered (f :: fs) new ∧ limit'.val = ends new limit.val := by
      rintro why s' ⟨k',holds',low'⟩ step
      obtain ⟨out,limit',s'',new,run,is,adds,most⟩ := adds_run tells inputs whole fs ⟨iter.slice,iter.i+1⟩ entries limit s' k' rest' holds' sorted' low' (fun g m => short g (by simp [m])) (by omega)
      exact ⟨out,limit',s'',new,(LoopRounds.more step).trans run,is,.skip why adds,most⟩
    have same : ∃ k', state s k' ∧ ∀ g ∈ fs, inputs.base.val+k' ≤ g.address.val ∨ spotOf inputs g = none := ⟨k,holds,fun g m => low g (by simp [m])⟩
    by_cases empty : f.length = 0#u64
    · refine passed (fun a ha => ?_) s same ?_
      · simp [spotOf,empty] at ha
      · simp only [add_dwarf_entries_loop.body,next,step_eq,bind_ok,uncurry,empty,ite_true]
    obtain ⟨b,isCode,code⟩ := code_run cov inputs.out_secs whole f.address
    cases b with
    | false =>
      refine passed (fun a ha => ?_) s same ?_
      · have : ¬ IsCode inputs.out_secs.val f.address.val := fun h => by simpa using code.mpr h
        simp [spotOf,this] at ha
      · simp only [add_dwarf_entries_loop.body,next,step_eq,bind_ok,uncurry,empty,ite_false,isCode,Bool.false_eq_true]
    | true =>
    have isCode' := code.mp rfl
    have some_ : f.length.val ≠ 0 := fun h => empty (UScalar.eq_of_val_eq h)
    -- Up to the test for an entry of its own.
    have offset : ∃ o : Option Std.U32, (do
        let o1 ← lift (Std.U64.checked_sub f.address inputs.base)
        core.option.Option.and_then (add_dwarf_entries.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32 cov) o1 ()) = ok o ∧
        o.map (·.val) = spotOf inputs f := by
      have diff := U64.checked_sub_bv_spec f.address inputs.base
      cases sub : Std.U64.checked_sub f.address inputs.base with
      | none =>
        rw [sub] at diff
        have low : ¬ inputs.base.val ≤ f.address.val := by simp only at diff; omega
        exact ⟨none,by simp only [lift,step_eq,bind_ok,core.option.Option.and_then],by simp [spotOf,low]⟩
      | some d =>
        rw [sub] at diff
        have low : inputs.base.val ≤ f.address.val := by simp only at diff; omega
        have isd : d.val = f.address.val-inputs.base.val := by simp only at diff; omega
        obtain ⟨r,try_,ok_,err_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec d)
        by_cases big : Std.U32.max < d.val
        · have is := err_ big
          subst is
          have big : ¬ f.address.val-inputs.base.val < 2^32 := by scalar_tac
          refine ⟨none,?_,(ite_eq_right fun h => big h.2.2.2).symm⟩
          simp only [lift,step_eq,bind_ok,core.option.Option.and_then,add_dwarf_entries.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once,
            try_,core.result.Result.ok]
        · obtain ⟨w,is,isw⟩ := ok_ (by omega)
          subst is
          have small : f.address.val-inputs.base.val < 2^32 := by scalar_tac
          refine ⟨some w,?_,?_⟩
          · simp only [lift,step_eq,bind_ok,core.option.Option.and_then,add_dwarf_entries.closure_1.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once,
              try_,core.result.Result.ok]
          · simp only [Option.map_some,isw,isd,spotOf]
            rw [ite_eq_left ⟨some_,isCode',low,small⟩]
    obtain ⟨o,offs,iso⟩ := offset
    simp only [lift,step_eq,bind_ok] at offs
    cases o with
    | none =>
      refine passed (fun a ha => ?_) s same ?_
      · rw [← iso] at ha; simp at ha
      · simp only [add_dwarf_entries_loop.body,next,step_eq,bind_ok,uncurry,empty,ite_false,isCode,ite_true,lift,offs]
    | some a =>
    have spot : spotOf inputs f = some a.val := iso.symm
    have above : k ≤ a.val := by
      rcases low f (by simp) with low | none
      · simp only [spotOf] at spot
        split at spot
        · simp only [Option.some.injEq] at spot; omega
        · cases spot
      · simp [none] at spot
    obtain ⟨s',asked,holds'⟩ := tells.asks s k a holds above
    have next' : ∀ g ∈ fs, inputs.base.val+a.val ≤ g.address.val ∨ spotOf inputs g = none := fun g mem => .inl (by
      have := after g mem
      simp only [spotOf] at spot
      split at spot
      · simp only [Option.some.injEq] at spot; omega
      · cases spot)
    cases cover : covered a.val with
    | true =>
      refine passed (fun c hc => ?_) s' ⟨a.val,holds',next'⟩ ?_
      · rw [spot] at hc; cases hc; exact cover
      · simp only [add_dwarf_entries_loop.body,next,step_eq,bind_ok,uncurry,empty,ite_false,isCode,ite_true,lift,offs,asked,cover]
    | false =>
    obtain ⟨m,isMode⟩ : ∃ m, dwarf_mode inputs.arch = ok m := by unfold dwarf_mode; split <;> exact ⟨_,rfl⟩
    obtain ⟨c,encoded,_⟩ := UnwindEncoding.deferred_finds m f.offset
    let e : Item := ⟨a,c,none⟩
    obtain ⟨v,push,isv⟩ := Straight.result (alloc.vec.Vec.push_spec entries e (by omega))
    have finished : ∀ (v' : alloc.vec.Vec Item) (limit' : Std.U32) (new : List Item),
        add_dwarf_entries_loop.body cov inputs.arch inputs.base inputs.out_secs iter entries limit s = ok (cont (⟨iter.slice,iter.i+1⟩,v',limit',s')) →
        v'.val = entries.val ++ new → limit'.val = ends new limit.val → Leads inputs f a.val new →
        ∃ out limit' s' new, add_dwarf_entries_loop cov iter entries limit s inputs.arch inputs.base inputs.out_secs = ok (out,limit',s') ∧
          out.val = entries.val ++ new ∧ Adds inputs covered (f :: fs) new ∧ limit'.val = ends new limit.val := by
      intro v' limit' new step isv' isl leads
      have two : new.length ≤ 2 := by
        obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := leads; simp
      obtain ⟨out,limit'',s'',more,run,is,adds,most⟩ := adds_run tells inputs whole fs ⟨iter.slice,iter.i+1⟩ v' limit' s' a.val rest' holds' sorted' next' (fun g m => short g (by simp [m]))
        (by rw [isv',List.length_append]; omega)
      exact ⟨out,limit'',s'',new ++ more,(LoopRounds.more step).trans run,by rw [is,isv',List.append_assoc],.lead spot cover leads adds,
        by rw [most,isl,ends_append]⟩
    obtain ⟨r,try_,ok_,err_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec f.length)
    -- The function's end.
    have fits := short f (by simp) a.val spot
    obtain ⟨w,rfl,isw⟩ := ok_ (by scalar_tac)
    obtain ⟨z,last,isz⟩ : ∃ z, core.option.Option.and_then (add_dwarf_entries.closure_2.Insts.CoreOpsFunctionFnOnceTupleU32OptionU32 cov) (some w) a =
        ok (some z) ∧ z.val = a.val+f.length.val := by
      have sum := U32.checked_add_bv_spec a w
      cases add : Std.U32.checked_add a w with
      | none => rw [add] at sum; simp only at sum; scalar_tac
      | some z =>
        rw [add] at sum
        exact ⟨z,congrArg ok add,by simp only at sum; omega⟩
    obtain ⟨v',push',isv'⟩ := Straight.result (alloc.vec.Vec.push_spec v ⟨z,0#u32,none⟩ (by rw [isv]; simp; omega))
    refine finished v' (core.cmp.impls.OrdU32.max limit z) [e,⟨z,0#u32,none⟩] ?_ (by rw [isv',isv]; simp) ?_
      ⟨e,rfl,rfl,⟨m,isMode,encoded⟩,⟨z,0#u32,none⟩,isz,rfl,rfl,rfl⟩
    · simp only [add_dwarf_entries_loop.body,next,step_eq,bind_ok,uncurry,empty,ite_false,isCode,ite_true,lift,offs,asked,cover,
        Bool.false_eq_true,isMode,encoded]
      refine (Straight.pass push _).trans ?_
      refine (Straight.pass try_ _).trans ((Straight.pass (x := some w) rfl _).trans ((Straight.pass last _).trans ?_))
      exact Straight.pass push' _
    · have : (core.cmp.impls.OrdU32.max limit z).val = max limit.val z.val := by
        simp only [core.cmp.impls.OrdU32.max]; split <;> scalar_tac
      simp only [ends,List.foldl_cons,List.foldl_nil,e,this]
      omega

/-- Every record of a function without an entry gets one. -/
theorem added_run {T : Type} {cov : core.ops.function.FnMut T Std.U32 Bool} {covered : Nat → Bool} {state : T → Nat → Prop} (tells : Tells cov covered state)
    (inputs : UnwindInfoInputs) (whole : Whole inputs.out_secs.val) (sorted : inputs.fde_offsets.val.Pairwise fun f g => f.address.val ≤ g.address.val) (short : Short inputs inputs.fde_offsets.val)
    (entries : alloc.vec.Vec Item) (limit : Std.U32) (s : T) (start : state s 0) (room : entries.val.length+2*inputs.fde_offsets.val.length ≤ Std.Usize.max) :
    ∃ out limit' s' new, add_dwarf_entries cov inputs entries limit s = ok (out,limit',s') ∧
      out.val = entries.val ++ new ∧ Adds inputs covered inputs.fde_offsets.val new ∧ limit'.val = ends new limit.val := by
  obtain ⟨out,limit',s',new,run,is⟩ := adds_run tells inputs whole inputs.fde_offsets.val ⟨inputs.fde_offsets,0⟩ entries limit s 0 rfl start sorted
    (fun f _ => by
      by_cases low : inputs.base.val ≤ f.address.val
      · exact .inl low
      · exact .inr (by simp [spotOf,low])) short room
  exact ⟨out,limit',s',new,(Straight.pass (x := (⟨inputs.fde_offsets,0⟩ : core.slice.iter.Iter _)) rfl _).trans run,is⟩

#print axioms has_entry_run
#print axioms added_run
end UnwindAdded
