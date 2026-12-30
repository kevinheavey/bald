import MachoChainWhole
import RunSteps

/-! The table of a small image with chained fixups is written to the end. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_chain_encoding.table bald_macho_chain_encoding.imports
open RunSteps
namespace MachoChainRuns
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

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

theorem table_run {size f : Std.U16} {segs : Slice bald_macho_chain_encoding.SegmentSpan} {ps : Slice (alloc.vec.Vec Std.U16)} {rows : Slice ImportRow} {names : Slice Std.U8}
    (one : segs.val.length = 1) (one' : ps.val.length = 1) (starts : ∀ p ∈ ps.val, p.val.length = 1) (few : rows.val.length = 1) (good : ∀ r ∈ rows.val, r.ordinal = 1#i64 ∧ r.addend = 0#i64 ∧ r.name_offset = 1#u32)
    (named : names.val.length ≤ 100) : ∃ out, write_table size f segs ps rows names = ok (some out) := by
  obtain ⟨x,segs_⟩ := List.length_eq_one_iff.mp one
  obtain ⟨p,ps_⟩ := List.length_eq_one_iff.mp one'
  have long_ : p.val.length = 1 := starts p (by simp [ps_])
  have segments : segments_table size f segs ps ⦃ w => w.val.length ≤ 200 ⦄ := by
    unfold segments_table
    step*
    have loops : segments_table_loop ⟨⟨segs,0⟩,⟨ps,0⟩⟩ size f out (alloc.vec.Vec.new Std.U8) table1 ⦃ w => w.1.val.length ≤ 100 ∧ w.2.val.length ≤ 100 ⦄ := by
      have n1 := next_some segs 0 x (by simp [segs_])
      have n2 := next_some ps 0 p (by simp [ps_])
      have n3 := next_none segs
      rw [one] at n3
      have some_ : alloc.vec.Vec.is_empty p = ok false := by simp [alloc.vec.Vec.is_empty,long_]
      obtain ⟨z,new_,none_⟩ : ∃ z, alloc.vec.Vec.new Std.U8 = z ∧ z.val = [] := ⟨_,rfl,by simp⟩
      rw [new_]
      have first : segments_table_loop.body size f table1 ⟨⟨segs,0⟩,⟨ps,0⟩⟩ out z ⦃ r => ∃ o q, r = .cont (⟨⟨segs,1⟩,⟨ps,1⟩⟩,o,q) ∧ o.val.length ≤ 100 ∧ q.val.length ≤ 100 ⦄ := by
        unfold segments_table_loop.body
        simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,n1,n2,bind_ok,uncurry_apply_pair,some_]
        obtain ⟨i,sum,sum',_⟩ := Straight.plusSize table1 (alloc.vec.Vec.len z) (by simp [none_]; scalar_tac)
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

end MachoChainRuns
