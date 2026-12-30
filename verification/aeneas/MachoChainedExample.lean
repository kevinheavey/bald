import MachoChainedWhole
import LoopRounds
import Straight

/-! A small image with chained fixups, for which the assumptions of `MachoChainedWhole.describe_reads` hold. Its segment has a pointer to `a` in the first library, and one to
the image itself. The translated encoder runs on it to the end. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_chained
open bald_macho_chained.bald_macho_chain_encoding.table
open bald_macho_chained.bald_macho_chain_encoding.imports
namespace MachoChainedExample
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## Loops, and bytes that are appended -/

/-- A loop over a slice returns, if each of its rounds does. -/
theorem walk {α S X B : Type} (pack : core.slice.iter.Iter α → S → X) {body : X → Result (ControlFlow X B)} (s : Slice α) (inv : Nat → S → Prop) (post : B → Prop)
    (step : ∀ k x st, s.val[k]? = some x → inv k st → body (pack ⟨s,k⟩ st) ⦃ r => ∃ st', r = .cont (pack ⟨s,k+1⟩ st') ∧ inv (k+1) st' ⦄)
    (stop : ∀ st, inv s.val.length st → body (pack ⟨s,s.val.length⟩ st) ⦃ r => ∃ b, r = .done b ∧ post b ⦄) {st : S} (start : inv 0 st) :
    loop body (pack ⟨s,0⟩ st) ⦃ post ⦄ := by
  suffices ∀ n k st, s.val.length - k = n → k ≤ s.val.length → inv k st → loop body (pack ⟨s,k⟩ st) ⦃ post ⦄ from this _ 0 st rfl (Nat.zero_le _) start
  intro n
  induction n with
  | zero =>
    intro k st e le i
    obtain rfl : k = s.val.length := by omega
    obtain ⟨r,run,b,rfl,p⟩ := Straight.result (stop st i)
    rw [LoopRounds.last run]; simpa using p
  | succ n ih =>
    intro k st e le i
    obtain ⟨r,run,st',rfl,i'⟩ := Straight.result (step k s.val[k] st (List.getElem?_eq_getElem (by omega)) i)
    rw [LoopRounds.more run]
    exact ih _ _ (by omega) (by omega) i'

theorem next_some {α} (s : Slice α) (i : Nat) (x : α) (at_ : s.val[i]? = some x) : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter α) = ok (some x,⟨s,i+1⟩) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
  simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
theorem next_none {α} (s : Slice α) : core.slice.iter.IteratorSliceIter.next (⟨s,s.val.length⟩ : core.slice.iter.Iter α) = ok (none,⟨s,s.val.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next]
theorem into {α} (s : Slice α) : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s,0⟩ := rfl

@[simp, scalar_tac_simps] theorem shown {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
@[simp, scalar_tac_simps] theorem fresh {α} (n : Std.Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := by simp [alloc.vec.Vec.with_capacity]
@[step] theorem extend_step (v : alloc.vec.Vec Std.U8) (x : Slice Std.U8) (h : v.val.length+x.val.length ≤ Std.Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v x ⦃ w => w.val.length = v.val.length+x.val.length ⦄ := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v x (fun _ _ => rfl) (by scalar_tac))
  rw [run]; simp [is]
/-! Without overflow checks these take the place of sums. -/
@[step] theorem sum_step (x y : Std.Usize) (h : x.val+y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_add x y) ⦃ z => z.val = x.val+y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.plusSize x y h
  simp [lift,w,v]
@[step] theorem product_step (x y : Std.Usize) (h : x.val*y.val ≤ Std.Usize.max) : lift (Std.Usize.wrapping_mul x y) ⦃ z => z.val = x.val*y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.timesSize x y h
  simp [lift,w,v]
@[step] theorem minus_step (x y : Std.U64) (h : y.val ≤ x.val) : lift (Std.U64.wrapping_sub x y) ⦃ z => z.val = x.val-y.val ⦄ := by
  obtain ⟨z,_,w,v⟩ := Straight.minus64 x y h
  simp [lift,w,v]
@[step] theorem round_step (n : Std.Usize) (h : n.val ≤ 1000) : core.num.Usize.next_multiple_of n 8#usize ⦃ m => m.val ≤ n.val+8 ∧ n.val ≤ m.val ⦄ := by
  have := UScalar.checked_next_multiple_of_spec n 8#usize
  unfold core.num.Usize.next_multiple_of UScalar.next_multiple_of
  revert this
  cases UScalar.checked_next_multiple_of n 8#usize with
  | none =>
    intro this
    have max : 2^32-1 ≤ UScalar.max .Usize := by rcases System.Platform.numBits_eq with h | h <;> simp [UScalar.max,UScalarTy.numBits,h]
    simp [UScalar.roundUp] at this
    omega
  | some m =>
    intro this
    simp [UScalar.roundUp] at this ⊢
    omega
@[step] theorem size_step (v : alloc.vec.Vec Std.U8) (n : Std.Usize) (x) : alloc.vec.Vec.resize core.clone.CloneU8 v n x ⦃ w => w.val.length = n.val ⦄ := by
  obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n x rfl)
  rw [run]; simp [is]
@[step] theorem fields_step (out : alloc.vec.Vec Std.U8) (s : Slice Std.U32) (h : out.val.length+4*s.val.length ≤ 1000) : put_fields out s ⦃ w => w.val.length = out.val.length+4*s.val.length ⦄ := by
  unfold put_fields put_fields_loop
  rw [into,bind_ok]
  refine walk Prod.mk s (fun k st => st.val.length = out.val.length+4*k) _ (fun k x st at_ i => ?_) (fun st i => ?_) rfl
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    simp only [put_fields_loop.body,next_some s k x at_,bind_ok,uncurry_apply_pair]
    step*
    try simp_all
  · simp only [put_fields_loop.body,next_none,bind_ok,uncurry_apply_pair]
    simpa using i
@[step] theorem starts_step (out : alloc.vec.Vec Std.U8) (s : Slice Std.U16) (h : out.val.length+2*s.val.length ≤ 1000) : put_segment_loop ⟨s,0⟩ out ⦃ w => w.val.length = out.val.length+2*s.val.length ⦄ := by
  unfold put_segment_loop
  refine walk Prod.mk s (fun k st => st.val.length = out.val.length+2*k) _ (fun k x st at_ i => ?_) (fun st i => ?_) rfl
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    simp only [put_segment_loop.body,next_some s k x at_,bind_ok,uncurry_apply_pair]
    step*
    try simp_all
  · simp only [put_segment_loop.body,next_none,bind_ok,uncurry_apply_pair]
    simpa using i
@[step] theorem segment_step (out : alloc.vec.Vec Std.U8) (p f : Std.U16) (o : Std.U64) (s : Slice Std.U16) (h : out.val.length = 0) (h' : s.val.length = 1) :
    put_segment out p f o s ⦃ w => w.val.length ≤ 100 ⦄ := by
  unfold put_segment
  simp only [into,bind_ok]
  step*
  all_goals simp_all
  all_goals omega
@[step] theorem widen_step (s : Slice ImportRow) (h : ∀ r ∈ s.val, r.ordinal = 1#i64 ∧ r.addend = 0#i64 ∧ r.name_offset = 1#u32) :
    ImportFormat.widen .Plain s ⦃ k => k = .Plain ⦄ := by
  unfold ImportFormat.widen ImportFormat.widen_loop
  rw [into,bind_ok]
  refine walk Prod.mk s (fun _ st => st = .Plain) _ (fun k x st at_ i => ?_) (fun st i => ?_) rfl
  · obtain ⟨h1,h2,h3⟩ := h x (List.mem_of_getElem? at_)
    subst i
    simp only [ImportFormat.widen_loop.body,next_some s k x at_,bind_ok,uncurry_apply_pair,h1,h2,h3]
    rw [ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide)]
    obtain ⟨a,run,va⟩ : ∃ a : Std.I64, (1#i64 <<< 31#i32 : Result Std.I64) = ok a ∧ a.val = 2^31 := ⟨_,Straight.sal (1#i64) (31#i32) (by decide),by decide⟩
    obtain ⟨b,run',vb⟩ : ∃ b : Std.I64, (-.a : Result Std.I64) = ok b ∧ b.val = -2^31 := by
      obtain ⟨b,run',vb⟩ := Straight.result (IScalar.neg_step a (by rw [va]; simp [IScalar.min,I64.min,I64.numBits]))
      exact ⟨b,run',by rw [vb,va]⟩
    first
      | (simp only [run,run',bind_ok]
         rw [ite_eq_right (by (show ¬ (0#i64 : Std.I64).val < b.val); rw [vb]; decide),ite_eq_right (by (show ¬ a.val ≤ (0#i64 : Std.I64).val); rw [va]; decide)])
      | (simp only [lift,bind_ok]
         rw [ite_eq_right (by decide),ite_eq_right (by decide)])
    simp
  · simp only [ImportFormat.widen_loop.body,next_none,bind_ok,uncurry_apply_pair]
    simpa using i
@[step] theorem row_step (out : alloc.vec.Vec Std.U8) (r : ImportRow) (h : out.val.length ≤ 1000) : put_import out .Plain r ⦃ w => w.val.length = out.val.length+4 ⦄ := by
  unfold put_import
  simp only [lift,bind_ok,core.num.I64.cast_unsigned]
  try simp only [fun x : Std.U32 => Straight.shl x 8#i32 (by decide),fun x : Std.U32 => Straight.shl x 9#i32 (by decide),bind_ok]
  step*
@[step] theorem rows_step (out : alloc.vec.Vec Std.U8) (s : Slice ImportRow) (h : out.val.length+4*s.val.length ≤ 1000) : put_imports out .Plain s ⦃ w => w.val.length = out.val.length+4*s.val.length ⦄ := by
  unfold put_imports put_imports_loop
  rw [into,bind_ok]
  refine walk Prod.mk s (fun k st => st.val.length = out.val.length+4*k) _ (fun k x st at_ i => ?_) (fun st i => ?_) rfl
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    simp only [put_imports_loop.body,next_some s k x at_,bind_ok,uncurry_apply_pair]
    step*
    try simp_all
  · simp only [put_imports_loop.body,next_none,bind_ok,uncurry_apply_pair]
    simpa using i

theorem table_run {size f : Std.U16} {segs : Slice SharedTypes.bald_macho_chain_encoding.SegmentSpan} {ps : Slice (alloc.vec.Vec Std.U16)} {rows : Slice ImportRow} {names : Slice Std.U8}
    (one : segs.val.length = 1) (one' : ps.val.length = 1) (starts : ∀ p ∈ ps.val, p.val.length = 1) (few : rows.val.length = 1) (good : ∀ r ∈ rows.val, r.ordinal = 1#i64 ∧ r.addend = 0#i64 ∧ r.name_offset = 1#u32)
    (named : names.val.length ≤ 100) : ∃ out, write_table size f segs ps rows names = ok (some out) := by
  obtain ⟨x,segs_⟩ := List.length_eq_one_iff.mp one
  obtain ⟨p,ps_⟩ := List.length_eq_one_iff.mp one'
  have long_ : p.val.length = 1 := starts p (by simp [ps_])
  have segments : segments_table size f segs ps ⦃ w => w.val.length ≤ 200 ⦄ := by
    unfold segments_table
    step*
    have loops : segments_table_loop ⟨⟨segs,0⟩,⟨ps,0⟩⟩ size f out (alloc.vec.Vec.new Std.U8) table ⦃ w => w.1.val.length ≤ 100 ∧ w.2.val.length ≤ 100 ⦄ := by
      have n1 := next_some segs 0 x (by simp [segs_])
      have n2 := next_some ps 0 p (by simp [ps_])
      have n3 := next_none segs
      rw [one] at n3
      have some_ : alloc.vec.Vec.is_empty p = ok false := by simp [alloc.vec.Vec.is_empty,long_]
      obtain ⟨z,new_,none_⟩ : ∃ z, alloc.vec.Vec.new Std.U8 = z ∧ z.val = [] := ⟨_,rfl,by simp⟩
      rw [new_]
      have first : segments_table_loop.body size f table ⟨⟨segs,0⟩,⟨ps,0⟩⟩ out z ⦃ r => ∃ o q, r = .cont (⟨⟨segs,1⟩,⟨ps,1⟩⟩,o,q) ∧ o.val.length ≤ 100 ∧ q.val.length ≤ 100 ⦄ := by
        unfold segments_table_loop.body
        simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,n1,n2,bind_ok,uncurry_apply_pair,some_]
        obtain ⟨i,sum,sum',_⟩ := Straight.plusSize table (alloc.vec.Vec.len z) (by simp [none_]; scalar_tac)
        simp only [sum,sum',lift,bind_ok,Bool.false_eq_true,ite_false]
        step*
        all_goals simp_all
      obtain ⟨_,run,o,q,rfl,l1,l2⟩ := Straight.result first
      unfold segments_table_loop
      rw [LoopRounds.more run,LoopRounds.last (y := (o,q)) (by
        simp only [segments_table_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,n3,bind_ok,uncurry_apply_pair])]
      simp [l1,l2]
    obtain ⟨⟨o,q⟩,run,l1,l2⟩ := Straight.result loops
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,into,bind_ok,run,uncurry_apply_pair]
    step*
  obtain ⟨segments,made,long⟩ := Straight.result segments
  suffices write_table size f segs ps rows names ⦃ r => ∃ out, r = some out ⦄ by
    obtain ⟨r,run,out,rfl⟩ := Straight.result this
    exact ⟨out,run⟩
  obtain ⟨k,widened,rfl⟩ := Straight.result (widen_step rows good)
  have max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [core.num.U32.MAX,U32.rMax,UScalarTy.numBits,h])
  unfold write_table
  simp only [made,bind_ok,widened,ImportFormat.width,ImportFormat.raw,HEADER]
  step*
  all_goals (simp_all)
  all_goals first | omega | skip

/-! ## The image -/

open SharedTypes.bald_macho_chain_encoding (Import Fixup SegmentSpan ImportRecordId)
theorem push_is {α} (v : alloc.vec.Vec α) (x : α) (h : v.val.length ≤ 1000) : ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val++[x] := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
def called : alloc.vec.Vec Std.U8 := .from [97#u8] (by scalar_tac)
def import_ : Import := ⟨called,1#i64,false⟩
def imports : Slice Import := .from [import_] (by scalar_tac)
def slot : Fixup := ⟨0#u64,.Bind 0#u32 0#i64,none⟩
def own : Fixup := ⟨8#u64,.Rebase 4#u64,none⟩
def fixups : Slice Fixup := .from [slot,own] (by scalar_tac)
def span : SegmentSpan := ⟨0#u64,16#u64,0#u64⟩
def spans : Slice SegmentSpan := .from [span] (by scalar_tac)
def blank : Slice Std.U8 := .from (List.replicate 16 0#u8) (by simp; scalar_tac)
theorem called_val : called.val = [97#u8] := by simp [called]
theorem imports_val : imports.val = [import_] := by simp [imports]
theorem fixups_val : fixups.val = [slot,own] := by simp [fixups]
theorem spans_val : spans.val = [span] := by simp [spans]

theorem inline_ : bald_macho_chain_encoding.inline_bind_addend_fits false none 0#i64 = ok true := by
  simp [bald_macho_chain_encoding.inline_bind_addend_fits,core.ops.range.RangeInclusive.new,core.ops.range.RangeInclusive.contains,core.cmp.impls.PartialOrdI64.le]

theorem number_run : ∃ n, plan.number fixups (Slice.len imports) false = ok (.Ok n) ∧ n.rows.val = [(0#u32,0#i64)] ∧ n.records.val = [some 0#u32,none] := by
  have a0 := next_some fixups 0 slot (by simp [fixups_val])
  have a1 := next_some fixups 1 own (by simp [fixups_val])
  have a2 := next_none fixups
  rw [show fixups.val.length = 2 by simp [fixups_val]] at a2
  obtain ⟨e,put,enter,own_,after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ (⟨[]⟩ : MachoChainedPlan.Index) (0#u32,0#i64) (0#u32 : Std.U32) (MachoChainedPlan.compare (0#u32,0#i64))
  obtain ⟨rows,p1,v1⟩ := push_is (alloc.vec.Vec.new (Std.U32 × Std.I64)) (0#u32,0#i64) (by simp)
  obtain ⟨r1,p2,v2⟩ := push_is (alloc.vec.Vec.with_capacity (Option Std.U32) (Slice.len fixups)) (some 0#u32) (by simp)
  obtain ⟨r2,p3,v3⟩ := push_is r1 none (by simp [v2])
  refine ⟨⟨rows,r2⟩,?_,by simp [v1],by simp [v3,v2]⟩
  unfold plan.number plan.number_loop
  have len : (Slice.len imports).val = 1 := by simp [imports_val]
  have len0 : (alloc.vec.Vec.len (alloc.vec.Vec.new (Std.U32 × Std.I64))) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have c1 : (UScalar.cast .U32 (0#usize : Std.Usize) : Std.U32) = 0#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; rfl)
  have c2 : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  obtain ⟨limit,lim,vl⟩ := Straight.sizeOne 24#i32 (by decide)
  have b0 : plan.number_loop.body (Slice.len imports) false ⟨fixups,0⟩ (alloc.vec.Vec.new _) ⟨[]⟩ (alloc.vec.Vec.with_capacity _ (Slice.len fixups)) =
      ok (.cont (⟨fixups,1⟩,rows,⟨(put 0#u32).entries⟩,r1)) := by
    unfold plan.number_loop.body
    simp only [a0,bind_ok,uncurry_apply_pair,show slot.kind = .Bind 0#u32 0#i64 from rfl,bald_macho_chain_encoding.ImportId.index,c2]
    simp only [show ¬ (0#usize : Std.Usize) ≥ Slice.len imports by change ¬ (Slice.len imports).val ≤ 0; omega,ite_false,show bald_macho_chained.bald_macho_chain_encoding.inline_bind_addend_fits false slot.auth 0#i64 = ok true from inline_,bind_ok,ite_true,enter,uncurry_apply_pair,lift,len0,c1,bald_macho_chain_encoding.ImportRecordId.new,own_,List.find?_nil,Option.map_none,Option.getD_none,
      bald_macho_chain_encoding.ImportRecordId.index,c2,bald_macho_chain_encoding.IMPORT_LIMIT]
    try simp only [lim,bind_ok]
    simp only [show ¬ (0#usize : Std.Usize) ≥ limit by change ¬ limit.val ≤ 0; rw [vl]; decide,ite_false,p1,p2,bind_ok]
  have b1 : plan.number_loop.body (Slice.len imports) false ⟨fixups,1⟩ rows ⟨(put 0#u32).entries⟩ r1 = ok (.cont (⟨fixups,2⟩,rows,⟨(put 0#u32).entries⟩,r2)) := by
    unfold plan.number_loop.body
    simp only [a1,bind_ok,uncurry_apply_pair,own,p3]
  have b2 : plan.number_loop.body (Slice.len imports) false ⟨fixups,2⟩ rows ⟨(put 0#u32).entries⟩ r2 = ok (.done (.Ok ⟨rows,r2⟩)) := by
    unfold plan.number_loop.body
    simp only [a2,bind_ok,uncurry_apply_pair]
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,into,bind_ok]
  rw [LoopRounds.more b0,LoopRounds.more b1,LoopRounds.last b2]

theorem rows_run {offsets : Slice Std.U32} {keys : Slice (Std.U32 × Std.I64)} (o : offsets.val = [1#u32]) (k : keys.val = [(0#u32,0#i64)]) :
    ∃ rows, plan.import_rows imports offsets keys = ok (.Ok rows) ∧ rows.val = [⟨1#i64,false,1#u32,0#i64⟩] := by
  have a0 := next_some keys 0 (0#u32,0#i64) (by simp [k])
  have a1 := next_none keys
  rw [show keys.val.length = 1 by simp [k]] at a1
  obtain ⟨rows,p1,v1⟩ := push_is (alloc.vec.Vec.with_capacity ImportRow (Slice.len keys)) ⟨1#i64,false,1#u32,0#i64⟩ (by simp)
  have c2 : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  have i1 : Slice.index_usize imports 0#usize = ok import_ := by simp [Slice.index_usize,imports_val]
  have i2 : Slice.index_usize offsets 0#usize = ok 1#u32 := by simp [Slice.index_usize,o]
  refine ⟨rows,?_,by simp [v1]⟩
  unfold plan.import_rows plan.import_rows_loop
  simp only [into,bind_ok]
  rw [LoopRounds.more (y := (⟨keys,1⟩,rows)) (by
      simp only [plan.import_rows_loop.body,a0,bind_ok,uncurry_apply_pair,bald_macho_chain_encoding.ImportId.index,c2,i1,i2,import_,bald_macho_ids.DylibOrdinal.raw]
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      simp only [p1,bind_ok]),
    LoopRounds.last (y := .Ok rows) (by simp only [plan.import_rows_loop.body,a1,bind_ok,uncurry_apply_pair])]

theorem end_run : plan.fixups_end span fixups 0#usize = ok (.Ok 2#usize) := by
  have i0 : Slice.index_usize fixups 0#usize = ok slot := by simp [Slice.index_usize,fixups_val]
  obtain ⟨limit,s1,s1',v⟩ := Straight.plus64 0#u64 16#u64 (by scalar_tac)
  obtain rfl : limit = 16#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨n,search,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
    plan.fixups_end.closure.Insts.CoreOpsFunctionFnMutTupleShared3FixupBool fixups 16#u64 2 (by simp [fixups_val]) (by
      intro k less
      have less : k < 2 := by simpa [fixups_val] using less
      simp only [plan.fixups_end.closure.Insts.CoreOpsFunctionFnMutTupleShared3FixupBool.call_mut,fixups_val]
      match k, less with
      | 0, _ => rfl
      | 1, _ => rfl))
  obtain rfl : n = 2#usize := UScalar.eq_of_val_eq (by rw [is]; rfl)
  unfold plan.fixups_end
  simp only [span,s1,s1',lift,bind_ok,search]
  simp [core.cmp.impls.OrdUsize.max,i0,slot]

theorem names_run : ∃ b o, plan.names imports = ok (.Ok (b,o)) ∧ b.val.length = 3 ∧ o.val = [1#u32] := by
  obtain ⟨n,checked,wraps,vn⟩ := Straight.plusSize 2#usize 1#usize (by scalar_tac)
  obtain ⟨b0,p0,v0⟩ := push_is (alloc.vec.Vec.with_capacity Std.U8 n) 0#u8 (by simp)
  have one : (UScalar.cast .U32 (alloc.vec.Vec.len b0) : Std.U32) = 1#u32 := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp [v0])
  obtain ⟨o1,p1,v1⟩ := push_is (alloc.vec.Vec.with_capacity Std.U32 (Slice.len imports)) 1#u32 (by simp)
  obtain ⟨b1,p2,v2⟩ := Straight.result (extend_step b0 (alloc.vec.Vec.deref called) (by simp [v0,called_val]; scalar_tac))
  obtain ⟨b2,p3,v3⟩ := push_is b1 0#u8 (by simp [v2,v0,called_val])
  have a1 := next_some imports 0 import_ (by simp [imports_val])
  have a2 := next_none imports
  rw [show imports.val.length = 1 by simp [imports_val]] at a2
  have sum : Usize.checked_add 1#usize (alloc.vec.Vec.len called) = some 2#usize := by
    have := Std.Usize.checked_add_bv_spec 1#usize (alloc.vec.Vec.len called)
    cases h : Usize.checked_add 1#usize (alloc.vec.Vec.len called) <;> rw [h] at this <;> simp [called_val] at this ⊢
    · scalar_tac
    · exact UScalar.eq_of_val_eq (by simp; omega)
  have max : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by rcases System.Platform.numBits_eq with h | h <;> simp [core.num.U32.MAX,U32.rMax,UScalarTy.numBits,h])
  refine ⟨b2,o1,?_,by simp [v3,v2,v0,called_val],by simp [v1]⟩
  have r1 : plan.names_loop0.body imports ⟨imports,0⟩ 1#usize = ok (.cont (⟨imports,1⟩,n)) := by
    unfold plan.names_loop0.body
    simp only [a1,bind_ok,uncurry_apply_pair,lift,show import_.name = called from rfl,sum]
    rw [ite_eq_left (by change (2:Nat) < _; rw [max]; decide)]
    simp only [checked,wraps,bind_ok]
  have i1 : plan.names_loop0_loop0 ⟨imports,0⟩ b0 (alloc.vec.Vec.with_capacity Std.U32 (Slice.len imports)) = ok (b2,o1) := by
    unfold plan.names_loop0_loop0
    refine (LoopRounds.more (y := (⟨imports,1⟩,b2,o1)) ?_).trans (LoopRounds.last ?_)
    · simp only [plan.names_loop0_loop0.body,a1,bind_ok,uncurry_apply_pair,lift,show import_.name = called from rfl,one,p1,p2,p3]
    · simp only [plan.names_loop0_loop0.body,a2,bind_ok,uncurry_apply_pair]
  unfold plan.names plan.names_loop0
  simp only [into,bind_ok]
  refine (LoopRounds.more (y := (⟨imports,1⟩,n)) r1).trans (LoopRounds.last ?_)
  simp only [plan.names_loop0.body,a2,bind_ok,uncurry_apply_pair,p0,into,i1]

theorem order_run : ∃ order, plan.segment_order spans fixups = ok (.Ok order) ∧ order.val = [(0#u64,0#usize)] := by
  have a1 := next_some spans 0 span (by simp [spans_val])
  have a2 := next_none spans
  rw [show spans.val.length = 1 by simp [spans_val]] at a2
  obtain ⟨xs,yields,items,places⟩ := PartialPicks.numbered spans 0#usize _ rfl
  obtain ⟨p,rfl⟩ : ∃ p, xs = [p] := List.length_eq_one_iff.mp (by have := congrArg List.length items; simpa [spans_val] using this)
  obtain ⟨k,x⟩ := p
  obtain rfl : x = span := by simpa [spans_val] using items
  obtain rfl : k = 0#usize := UScalar.eq_of_val_eq (by simpa [spans_val] using places)
  have m := yields.map plan.segment_order.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared2SegmentSpanPairU64Usize () (fun p => (p.2.offset,p.1)) fun p _ => rfl
  obtain ⟨order,run,is⟩ := m.collect (by simp; scalar_tac)
  obtain ⟨out,sorts,perm⟩ := MachoChainedSpread.sorted order.slice
  have is : order.val = [(0#u64,0#usize)] := by simpa [span] using is
  have out_ : out.val = [(0#u64,0#usize)] := by rw [show order.slice.val = _ from is] at perm; exact List.perm_singleton.mp perm
  refine ⟨⟨out⟩,?_,by simp [alloc.vec.Vec.val,out_]⟩
  have l0 : plan.segment_order_loop0 ⟨spans,0⟩ = ok none := by
    unfold plan.segment_order_loop0
    refine (LoopRounds.more (y := ⟨spans,1⟩) ?_).trans (LoopRounds.last ?_)
    · have : ∃ e, U64.checked_add span.offset span.size = some e := by
        have := Std.U64.checked_add_bv_spec span.offset span.size
        cases h : U64.checked_add span.offset span.size <;> rw [h] at this
        · simp [span] at this; scalar_tac
        · exact ⟨_,rfl⟩
      obtain ⟨e,this⟩ := this
      simp [plan.segment_order_loop0.body,a1,lift,this,core.option.Option.is_none]
    · simp [plan.segment_order_loop0.body,a2]
  have o0 : (⟨out⟩ : alloc.vec.Vec (Std.U64 × Std.Usize)).deref = out := Slice.eq_iff _ _ |>.mpr (by simp [alloc.vec.Vec.val])
  have a3 := next_some out 0 (0#u64,0#usize) (by simp [out_])
  have a4 := next_none out
  rw [show out.val.length = 1 by simp [out_]] at a4
  have i0 : Slice.index_usize spans 0#usize = ok span := by simp [Slice.index_usize,spans_val]
  obtain ⟨limit,s1,s1',v⟩ := Straight.plus64 0#u64 16#u64 (by scalar_tac)
  have l1 : plan.segment_order_loop1 ⟨out,0⟩ spans fixups 0#u64 = ok none := by
    unfold plan.segment_order_loop1
    refine (LoopRounds.more (y := (⟨out,1⟩,core.cmp.impls.OrdU64.max 0#u64 limit)) ?_).trans (LoopRounds.last ?_)
    · simp only [plan.segment_order_loop1.body,a3,bind_ok,uncurry_apply_pair,i0,span,s1,s1',lift]
      rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    · simp only [plan.segment_order_loop1.body,a4,bind_ok,uncurry_apply_pair]
  unfold plan.segment_order
  simp only [into,bind_ok,l0,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    core.iter.traits.iterator.Iterator.map.default]
  refine (Straight.pass run _).trans ?_
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,sorts]
  refine (Straight.pass (show alloc.vec.IntoIteratorSharedVec.into_iter (⟨out⟩ : alloc.vec.Vec (Std.U64 × Std.Usize)) = ok ⟨out,0⟩ by change ok (⟨alloc.vec.Vec.deref ⟨out⟩,0⟩ : core.slice.iter.Iter _) = _; rw [o0]) _).trans ?_
  simp only [l1,bind_ok]

/-! The two words of the chain. -/
theorem bind_word (n : Std.U64) (small : n.val ≤ 100) : ∃ w, pages.word false slot (some 0#u32) n false 0#u64 = ok (.Ok w) := by
  have le : n ≤ 4095#u64 := by change n.val ≤ 4095; omega
  have shl (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x <<< k = ok ⟨x.bv <<< k.toNat⟩ := Straight.shl x k h
  simp only [pages.word,show slot.kind = .Bind 0#u32 0#i64 from rfl,show bald_macho_chained.bald_macho_chain_encoding.inline_bind_addend_fits false slot.auth 0#i64 = ok true from inline_,bind_ok,ite_true,pages.packed,Bool.false_eq_true,ite_false,bald_macho_chained.bald_macho_chain_encoding.Stride.checked,bald_macho_chained.bald_macho_chain_encoding.next_max,
    core.bool.Bool.then_some,le,decide_true,bald_macho_chained.bald_macho_chain_encoding.pack,lift,core.num.I64.cast_unsigned,bald_macho_chained.bald_macho_chain_encoding.ImportRecordId.raw,
    shl _ 24#i32 (by decide),shl _ 51#i32 (by decide),shl _ 63#i32 (by decide)]
  exact ⟨_,rfl⟩
theorem slide_word (n : Std.U64) (small : n.val ≤ 100) : ∃ w, pages.word false own none n false 0#u64 = ok (.Ok w) := by
  have le : n ≤ 4095#u64 := by change n.val ≤ 4095; omega
  have shl (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x <<< k = ok ⟨x.bv <<< k.toNat⟩ := Straight.shl x k h
  have shr (x : Std.U64) (k : Std.I32) (h : 0 ≤ k.val ∧ k.toNat < 64) : x >>> k = ok ⟨x.bv >>> k.toNat⟩ := Straight.shr x k h
  have fits : bald_macho_chained.bald_macho_chain_encoding.rebase_target_fits 36#u32 4#u64 = ok (.Ok ()) := by
    unfold bald_macho_chained.bald_macho_chain_encoding.rebase_target_fits
    first
      | (obtain ⟨m,sub,_,vm⟩ := Straight.minus64 ⟨(1#u64).bv <<< (56#i32 : Std.I32).toNat⟩ 1#u64 (by decide)
         simp only [shl _ 56#i32 (by decide),bind_ok,sub,lift]
         have m_ : m = 0xffffffffffffff#u64 := UScalar.eq_of_val_eq (by rw [vm]; decide)
         rw [m_,Straight.shrBy _ _ (by decide),bind_ok,ite_eq_right (by decide)])
      | (simp only [lift,bind_ok]
         rw [ite_eq_right (by decide)])
  simp only [pages.word,own,bind_ok,pages.packed,Bool.false_eq_true,ite_false,bald_macho_chained.bald_macho_chain_encoding.Stride.checked,bald_macho_chained.bald_macho_chain_encoding.next_max,
    core.bool.Bool.then_some,le,decide_true,ite_true,bald_macho_chained.bald_macho_chain_encoding.pack,lift,shr _ 56#i32 (by decide),fits,core.result.Result.Insts.CoreOpsTry.branch,
    shl _ 36#i32 (by decide),shl _ 51#i32 (by decide)]
  exact ⟨_,rfl⟩
theorem store_run (image : Slice Std.U8) (o w : Std.U64) (long : image.val.length = 16) (h : o.val ≤ 8) : ∃ image', pages.store image span o w = ok (.Ok (),image') ∧ image'.val.length = 16 := by
  suffices pages.store image span o w ⦃ r => r.1 = .Ok () ∧ r.2.val.length = 16 ⦄ by
    obtain ⟨⟨r,i⟩,run,e,l⟩ := Straight.result this
    cases e; exact ⟨i,run,l⟩
  unfold pages.store
  simp only [span]
  step*
  · have : at1.val ≤ «at».val := by rw [at1_post,UScalar.cast_val_eq]; exact Nat.mod_le _ _
    scalar_tac
  · have : at1.val ≤ «at».val := by rw [at1_post,UScalar.cast_val_eq]; exact Nat.mod_le _ _
    scalar_tac

theorem page_run (image : Slice Std.U8) (long : image.val.length = 16) (records : Slice (Option Std.U32)) (r : records.val = [some 0#u32,none]) :
    ∃ image', pages.chain_page false image span fixups records 0#usize 16384#u64 false 0#u64 = ok (.Ok 2#usize,image') ∧ image'.val.length = 16 := by
  have i0 : Slice.index_usize fixups 0#usize = ok slot := by simp [Slice.index_usize,fixups_val]
  have i1 : Slice.index_usize fixups 1#usize = ok own := by simp [Slice.index_usize,fixups_val]
  have g1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) fixups 1#usize = ok (some own) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,fixups_val]
  have g2 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Fixup) fixups 2#usize = ok none := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,fixups_val]
  have r0 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Std.U32)) records 0#usize = ok (some (some 0#u32)) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,r]
  have r1 : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Std.U32)) records 1#usize = ok (some none) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,r]
  obtain ⟨x,s2,s2',v⟩ := Straight.plusSize 0#usize 1#usize (by scalar_tac)
  obtain rfl : x = 1#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
  obtain ⟨x,s3,s3',v⟩ := Straight.plusSize 1#usize 1#usize (by scalar_tac)
  obtain rfl : x = 2#usize := UScalar.eq_of_val_eq (by rw [v]; simp)
  obtain ⟨x,d0,d0',v⟩ := Straight.minus64 0#u64 0#u64 (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,d1,d1',v⟩ := Straight.minus64 8#u64 0#u64 (by decide)
  obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,a0,a0',v⟩ := Straight.plus64 0#u64 8#u64 (by scalar_tac)
  obtain rfl : x = 8#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,a1,a1',v⟩ := Straight.plus64 8#u64 8#u64 (by scalar_tac)
  obtain rfl : x = 16#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q,v⟩ := UScalar.div_spec 8#u64 (y := 4#u64) (by decide)
  obtain rfl : x = 2#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  have m : core.num.U64.is_multiple_of 8#u64 4#u64 = ok true := by simp [core.num.U64.is_multiple_of,UScalar.is_multiple_of]
  have t0 : pages.strides 0#u64 (some own) 0#u64 16384#u64 false = ok (.Ok 2#u64) := by
    unfold pages.strides
    simp only [show own.offset = 8#u64 from rfl,d0,d0',d1,d1',a0,a0',lift,bind_ok]
    rw [ite_eq_right (by decide),ite_eq_right (by decide)]
    simp only [Bool.false_eq_true,ite_false,bind_ok]
    rw [ite_eq_right (by decide)]
    simp only [m,bind_ok,ite_true,q]
  have t1 : pages.strides 8#u64 none 0#u64 16384#u64 false = ok (.Ok 0#u64) := by
    unfold pages.strides
    simp only [d1,d1',a1,a1',lift,bind_ok]
    rw [ite_eq_right (by decide)]
  obtain ⟨w0,h0⟩ := bind_word 2#u64 (by decide)
  obtain ⟨w1,h1⟩ := slide_word 0#u64 (by decide)
  obtain ⟨m1,k0,l0⟩ := store_run image 0#u64 w0 long (by decide)
  obtain ⟨m2,k1,l1⟩ := store_run m1 8#u64 w1 l0 (by decide)
  refine ⟨m2,?_,l1⟩
  unfold pages.chain_page pages.chain_page_loop
  simp only [i0,bind_ok]
  rw [LoopRounds.more (y := (m1,1#usize)) (by
      simp only [pages.chain_page_loop.body,i0,bind_ok,s2,s2',lift,g1,show slot.offset = 0#u64 from rfl,t0,core.result.Result.Insts.CoreOpsTry.branch,r0,h0,k0,uncurry_apply_pair]
      simp),
    LoopRounds.last (y := (.Ok 2#usize,m2)) (by
      simp only [pages.chain_page_loop.body,i1,bind_ok,s3,s3',lift,g2,show own.offset = 8#u64 from rfl,show slot.offset = 0#u64 from rfl,t1,core.result.Result.Insts.CoreOpsTry.branch,r1,h1,k1,uncurry_apply_pair]
      simp)]

theorem chain_run (image : Slice Std.U8) (long : image.val.length = 16) (records : Slice (Option Std.U32)) (r : records.val = [some 0#u32,none]) :
    ∃ starts image', pages.chain_segment false image span fixups records 16384#u64 false 0#u64 = ok (.Ok starts,image') ∧ starts.val.length = 1 ∧ image'.val.length = 16 := by
  obtain ⟨m,run,lm⟩ := page_run image long records r
  have i0 : Slice.index_usize fixups 0#usize = ok slot := by simp [Slice.index_usize,fixups_val]
  have len : Slice.len fixups = 2#usize := UScalar.eq_of_val_eq (by simp [fixups_val])
  obtain ⟨x,d0,d0',v⟩ := Straight.minus64 0#u64 0#u64 (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,d1,d1',v⟩ := Straight.minus64 16384#u64 0#u64 (by decide)
  obtain rfl : x = 16384#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q,v⟩ := UScalar.div_spec 0#u64 (y := 16384#u64) (by decide)
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  obtain ⟨x,q',v⟩ := Straight.result (UScalar.rem_spec 0#u64 (y := 16384#u64) (by decide))
  obtain rfl : x = 0#u64 := UScalar.eq_of_val_eq (by rw [v]; rfl)
  have c : (UScalar.cast .Usize (0#u64 : Std.U64) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)
  obtain ⟨s1,z,vz⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU16 (alloc.vec.Vec.new Std.U16) 0#usize bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_NONE rfl)
  have vz : s1.val = [] := List.eq_nil_of_length_eq_zero (by rw [vz]; simp)
  obtain ⟨s2,p,vp⟩ := push_is s1 (UScalar.cast .U16 (0#u64 : Std.U64)) (by simp [vz])
  refine ⟨s2,m,?_,by simp [vp,vz],lm⟩
  unfold pages.chain_segment pages.chain_segment_loop
  rw [LoopRounds.more (y := (m,s2,2#usize)) (by
      simp only [pages.chain_segment_loop.body,len,i0,show slot.offset = 0#u64 from rfl,show span.offset = 0#u64 from rfl,d0,d0',lift,bind_ok,q,q',c,z,p,d1,d1',run,uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch]
      rw [ite_eq_left (by change (0#usize : Std.Usize).val < (2#usize : Std.Usize).val; simp),ite_eq_right (by decide),ite_eq_right (by (show ¬ (UScalar.cast .U64 _ : Std.U64).val ≤ 0); rw [UScalar.cast_val_eq]; simp [bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_START_MULTI])]),
    LoopRounds.last (y := (.Ok s2,m)) (by simp [pages.chain_segment_loop.body,len])]

theorem run (image : Slice Std.U8) (long : image.val.length = 16) : ∃ out image', describe image spans fixups imports 16384#u16 false false 0#u64 = ok (.Ok (some out),image') ∧ image'.val.length = 16 := by
  obtain ⟨order,h1,o⟩ := order_run
  obtain ⟨n,h2,rows,records⟩ := number_run
  obtain ⟨names,offsets,h3,l1,l2⟩ := names_run
  obtain ⟨table,h4,l3⟩ := rows_run (offsets := offsets.deref) (keys := n.rows.deref) (by simp [l2]) (by simp [rows])
  obtain ⟨starts,image',h5,l4,l5⟩ := chain_run image long n.records.deref (by simp [records])
  have a1 := next_some order.deref 0 (0#u64,0#usize) (by simp [o])
  have a2 := next_none order.deref
  rw [show order.deref.val.length = 1 by simp [o]] at a2
  have i0 : Slice.index_usize spans 0#usize = ok span := by simp [Slice.index_usize,spans_val]
  have len : Slice.len fixups = 2#usize := UScalar.eq_of_val_eq (by simp [fixups_val])
  have len1 : (Slice.len spans).val = 1 := by simp [spans_val]
  have whole {α : Type} (s : Slice α) (e : s.val.length = 2) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s ⟨0#usize,2#usize⟩ = ok s := by
    have h1 : (0#usize : Std.Usize) ≤ 2#usize := by change (0#usize : Std.Usize).val ≤ (2#usize : Std.Usize).val; simp
    have h2 : (2#usize : Std.Usize).val ≤ s.length := by change (2#usize : Std.Usize).val ≤ s.val.length; rw [e]; simp
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index,h1,h2,and_self,ite_true]
    refine congrArg ok (Slice.ext _ _ ?_)
    simp [List.slice]
    omega
  have wide : (core.convert.num.FromU64U16.from 16384#u16) = 16384#u64 := UScalar.eq_of_val_eq (by simp)
  obtain ⟨ps,p1,v1,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneallocvecVec core.clone.CloneU16) (alloc.vec.Vec.new Std.U16) (Slice.len spans) (MachoChainedSpread.fresh_copy _))
  have chained : ∃ pages1, plan.chain_segments image spans order.deref fixups n.records.deref ⟨false,16384#u64,false,0#u64⟩ = ok (.Ok pages1,image') ∧ pages1.val = [starts] := by
    obtain ⟨⟨old,back⟩,m1,m2⟩ : ∃ x, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec Std.U16)) ps 0#usize = ok x ∧ ∀ y, (x.2 y).val = [y] := by
      rw [alloc.vec.Vec.index_mut_slice_index]
      unfold alloc.vec.Vec.index_mut_usize
      have one : ps.val = [alloc.vec.Vec.new Std.U16] := by rw [v1,len1]; rfl
      obtain ⟨x,got,_,later⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec ps 0#usize (by rw [alloc.vec.Vec.length,one]; simp))
      exact ⟨x,got,fun y => by simp [later,one]⟩
    refine ⟨back starts,?_,m2 _⟩
    unfold plan.chain_segments plan.chain_segments_loop
    simp only [p1,into,bind_ok]
    rw [LoopRounds.more (y := (⟨order.deref,1⟩,image',back starts,2#usize)) (by
        simp only [plan.chain_segments_loop.body,a1,bind_ok,uncurry_apply_pair,i0,show span.size = 16#u64 from rfl]
        rw [ite_eq_right (by decide)]
        simp only [end_run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,whole fixups (by simp [fixups_val]),whole n.records.deref (by simp [records]),plan.chain,Bool.false_eq_true,ite_false,h5,
          uncurry_apply_pair,m1]),
      LoopRounds.last (y := (.Ok (back starts),image')) (by simp [plan.chain_segments_loop.body,a2,len])]
  obtain ⟨pages1,h6,p6⟩ := chained
  obtain ⟨out,h7⟩ := table_run (size := 16384#u16) (f := 6#u16) (segs := spans) (ps := pages1.deref) (rows := table.deref) (names := names.deref) (by simp [spans_val]) (by simp [p6])
    (by simp [p6,l4]) (by simp [l3]) (by simp [l3]) (by simp [l1])
  refine ⟨out,image',?_,l5⟩
  unfold describe
  simp only [h1,h2,h3,h4,h6,wide,lift,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,uncurry_apply_pair,Bool.false_eq_true,ite_false,bald_macho_chained.bald_macho_chain_encoding.Encoding.pointer_format,
    bald_macho_chained.bald_macho_chain_encoding.DYLD_CHAINED_PTR_64_OFFSET,h7]

open MachoLink (View)
open MachoLink.Tables (Holds file holds_file holds_append)
open MachoOctets (octets)

/-- What a file holds stays when something follows. -/
theorem longer {a b : List UInt8} : ∀ {l : List UInt8} {p : Nat}, Holds (file a) p l → Holds (file (a++b)) p l
  | [], p, h => by
    have : p ≤ (file a).size := h
    change p ≤ (file (a++b)).size
    simp at this ⊢; omega
  | c :: l, p, ⟨h1,h2,h3⟩ => by
    have less : p < a.length := by simpa using h1
    refine ⟨by simp; omega,?_,longer h3⟩
    rw [MachoLink.Tables.file_byte (by simp; omega),List.getElem_append_left less,← h2,MachoLink.Tables.file_byte less]

/-- The segment as the header describes it, in an image at 0x100000000. -/
def segment : MachoLink.Segment := ⟨⟨"__DATA",0x100000000,0x4000,0,16,true,true,false⟩,3,0⟩
def view : View := { (default : View) with arch := .arm64, segments := #[segment] }

/-- **dyld finds both pointers of a small image**: one to `a` of the first library, and one to the image itself. -/
theorem found : ∃ b t ps, MachoLink.Image.chains b view t = .ok ps ∧
    ps.toList.Perm (fixups.val.map (MachoChainedWhole.aimed view.base imports.val)) := by
  obtain ⟨out,image',go,size⟩ := run blank (by simp [blank])
  have here : ∀ (i : Nat) x, spans.val[i]? = some x → i = 0 ∧ x = span := by
    intro i x h
    rw [spans_val] at h
    match i, h with
    | 0, h => exact ⟨rfl,(Option.some.inj h).symm⟩
  obtain ⟨ps,read,perm⟩ := MachoChainedWhole.describe_reads go (v := view) (b := file (octets image'.val++octets out.val)) (t := ⟨"chained fixups",16,out.val.length⟩) (start := 0) {
      sorted_ := by rw [fixups_val]; decide
      alone := fun _ f m => by rw [fixups_val] at m; simp at m; rcases m with rfl | rfl <;> rfl
      apart_ := fun i j _ _ _ _ hi hj ne => absurd ((here _ _ hi).1.trans (here _ _ hj).1.symm) ne
      good := fun x m => by
        rw [imports_val] at m
        obtain rfl := List.mem_singleton.mp m
        exact ⟨by simp [import_,called_val],_,rfl⟩
      few := by rw [spans_val]; decide }
    (by decide) (by decide) (by decide) nofun
    (by have := (holds_append.mp (holds_file (octets image'.val++octets out.val))).2; rwa [show 0+(octets image'.val).length = 16 by simp [size]] at this) (Nat.le_refl _) (by simp [size]) {
      count := by rw [spans_val]; rfl
      each := fun i x g hx hg f mf _ => by
        obtain ⟨rfl,rfl⟩ := here i x hx
        obtain rfl : segment = g := by simpa [view] using hg
        rw [fixups_val] at mf
        simp at mf
        rcases mf with rfl | rfl <;> decide
      kept := fun x _ f _ _ l _ holds => by rw [Nat.zero_add]; exact longer holds }
  exact ⟨_,_,ps,read,perm⟩
#print axioms found

end MachoChainedExample
