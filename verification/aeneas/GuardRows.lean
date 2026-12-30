import PeGuardRows
import ParLaws
import LeFields
import PeStore

/-! The tables of the load configuration, such as the exception handlers of i386: each address that was found is there once, in order, and the file has them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_guard_rows
namespace GuardRows
set_option linter.unusedSimpArgs false

private theorem got {α β} {r : Result α} {f : α → Result β} {y : β} (h : (do let x ← r; f x) = ok y) : ∃ x, r = ok x ∧ f x = ok y := by
  change Aeneas.Std.bind r f = ok y at h
  cases r with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

private theorem step {α β} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | cont x' => loop body x' = ok y | done z => z = y := by
  rw [loop.eq_def] at h
  obtain ⟨c,run,h⟩ := got h
  refine ⟨c,run,?_⟩
  cases c with
  | cont x' => exact h
  | done z => simpa using h

private theorem next_none (lo hi : Std.Usize) (h : ¬lo.val < hi.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (none,⟨lo,hi⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,h]

private theorem next_some (lo hi : Std.Usize) (h : lo.val < hi.val) : ∃ j : Std.Usize, j.val = lo.val+1 ∧
    core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo,hi⟩ = ok (some lo,⟨j,hi⟩) := by
  obtain ⟨⟨a,b⟩,run,rfl,v,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo,hi⟩ h)
  exact ⟨b.start,v,run⟩

private theorem pushed {α} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · simp at h; rw [← h]; simp
  · simp at h

private theorem indexed {α} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    simp at h
    subst h
    simpa using e

private theorem array32 (v : Std.U32) : (Slice.from (core.num.U32.to_le_bytes v).val (by scalar_tac)) = Array.to_slice (core.num.U32.to_le_bytes v) := by
  apply Slice.ext; simp [Array.to_slice]

private theorem add_loop_ok (found : Slice (Option Std.U64)) (n : Nat) : ∀ (i m : Std.Usize) (rows out : alloc.vec.Vec Std.U32), m.val = found.val.length → m.val-i.val = n →
    add_loop ⟨i,m⟩ rows found = ok (.Ok (),out) → ∃ more, out.val = rows.val ++ more ∧ ∀ v, (∃ r ∈ more, r.val = v) ↔ ∃ j r, i.val ≤ j ∧ found.val[j]? = some (some r) ∧ r.val = v := by
  induction n with
  | zero =>
    intro i m rows out mv left h
    unfold add_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [add_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only [Prod.mk.injEq,true_and] at h
    subst h
    refine ⟨[],by simp,fun v => ⟨by simp,fun ⟨j,r,ge,hj,_⟩ => ?_⟩⟩
    have := (List.getElem?_eq_some_iff.mp hj).1
    omega
  | succ n ih =>
    intro i m rows out mv left h
    unfold add_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i m (by omega)
    simp only [add_loop.body,next,bind_ok,uncurry_apply_pair] at run
    obtain ⟨o,ho,run⟩ := got run
    have ho := indexed ho
    cases o with
    | none =>
      simp at run
      subst run
      obtain ⟨more,is,all⟩ := ih j m rows out mv (by omega) h
      refine ⟨more,is,fun v => (all v).trans ⟨fun ⟨k,r,ge,hk,e⟩ => ⟨k,r,by omega,hk,e⟩,fun ⟨k,r,ge,hk,e⟩ => ⟨k,r,?_,hk,e⟩⟩⟩
      by_contra lt
      obtain rfl : k = i.val := by omega
      rw [ho] at hk; cases hk
    | some rva =>
      obtain ⟨t,ht,run⟩ := got run
      cases t with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
        subst run
        simp at h
      | Ok w =>
        have value : w.val = rva.val := by
          obtain ⟨t,run,fits,big⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec rva)
          rw [ht] at run
          simp only [ok.injEq] at run
          subst run
          by_cases le : rva.val ≤ Std.U32.max
          · obtain ⟨x,e,is⟩ := fits le
            cases e; exact is
          · exact absurd (big (by omega)) (by simp)
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
        obtain ⟨rows1,push,run⟩ := got run
        simp only [ok.injEq] at run
        subst run
        obtain ⟨more,is,all⟩ := ih j m rows1 out mv (by omega) h
        refine ⟨w :: more,by rw [is,pushed push]; simp,fun v => ?_⟩
        rw [List.exists_mem_cons_iff,all]
        constructor
        · rintro (e | ⟨k,r,ge,hk,e⟩)
          · exact ⟨i.val,rva,Nat.le_refl _,ho,by rw [← value]; exact e⟩
          · exact ⟨k,r,by omega,hk,e⟩
        · rintro ⟨k,r,ge,hk,e⟩
          by_cases same : k = i.val
          · subst same
            rw [ho] at hk; cases hk
            exact .inl (value.trans e)
          · exact .inr ⟨k,r,by omega,hk,e⟩

/-- **Every address that was found is added**, and nothing else. -/
theorem add_all {rows out : alloc.vec.Vec Std.U32} {found : Slice (Option Std.U64)} (h : add rows found = ok (.Ok (),out)) :
    ∃ more, out.val = rows.val ++ more ∧ ∀ v, (∃ r ∈ more, r.val = v) ↔ ∃ r, some r ∈ found.val ∧ r.val = v := by
  unfold add at h
  obtain ⟨r1,same,h⟩ := got h
  simp only [alloc.vec.Vec.reserve,ok.injEq] at same
  subst same
  obtain ⟨more,is,all⟩ := add_loop_ok found _ 0#usize found.len _ out (by simp) rfl h
  refine ⟨more,is,fun v => (all v).trans ⟨fun ⟨j,r,_,hj,e⟩ => ⟨r,List.mem_of_getElem? hj,e⟩,fun ⟨r,mem,e⟩ => ?_⟩⟩
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨j,r,Nat.zero_le _,hj,e⟩

/-- **The finished table is in order, has the same addresses, and none twice.** -/
theorem finish_sorts {par : bald_par.Par} {rows out : alloc.vec.Vec Std.U32} {count : Bool} {counts : alloc.vec.Vec (Std.U32 × Std.U32)} (h : finish par rows count = ok (counts,out)) :
    (out.val.Pairwise fun a b => a.val < b.val) ∧ ∀ r, r ∈ out.val ↔ r ∈ rows.val := by
  unfold finish at h
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair] at h
  obtain ⟨s,sort,h⟩ := got h
  obtain ⟨s',run,perm,sorted⟩ := ParLaws.unstable_ok (s := rows.slice) (ParLaws.order_nat (fun a : Std.U32 => a.val) (cmp := core.cmp.OrdU32.cmp) fun a _ b _ => rfl)
  obtain rfl : s' = s := by
    have : bald_par.Par.sort_unstable core.cmp.OrdU32 par rows.slice = ok s' := run
    rw [sort] at this; exact (by simpa using this.symm)
  obtain ⟨⟨rows1,counts1⟩,h1,h⟩ := got h
  simp only [uncurry_apply_pair] at h
  have rows1v : rows1.val = s'.val := by
    split at h1
    · obtain ⟨_,_,h1⟩ := got h1; simp only [ok.injEq,Prod.mk.injEq] at h1; rw [← h1.1]; rfl
    · simp only [ok.injEq,Prod.mk.injEq] at h1; rw [← h1.1]; rfl
  obtain ⟨rows2,dedup,h⟩ := got h
  simp only [ok.injEq,Prod.mk.injEq] at h
  obtain ⟨_,rfl⟩ := h
  have le : s'.val.Pairwise fun a b => a.val ≤ b.val := sorted.imp fun h => by simpa using h
  have : Std.Antisymm (fun a b : Std.U32 => a.val ≤ b.val) := ⟨fun a b h h' => by scalar_tac⟩
  obtain ⟨d,run,is⟩ := Straight.result (alloc.vec.Vec.dedup_sorted core.cmp.PartialEqU32 (fun a b => by simp [core.cmp.PartialEqU32]) (fun a b : Std.U32 => a.val ≤ b.val) rows1 (by rw [rows1v]; exact le))
  rw [run] at dedup
  simp only [ok.injEq] at dedup
  subst dedup
  rw [is,rows1v]
  refine ⟨?_,fun r => List.mem_dedup.trans (perm.mem_iff.trans Iff.rfl)⟩
  have low := le.sublist (List.dedup_sublist s'.val)
  exact (low.and (List.nodup_dedup s'.val)).imp fun ⟨a,b⟩ => by
    have : _ ≠ _ := fun e => b (UScalar.eq_of_val_eq e)
    omega

/-- The little-endian bytes of the rows. -/
def stored (rows : List Std.U32) : List Std.U8 := rows.flatMap fun r => (core.num.U32.to_le_bytes r).val

private theorem stored_length (rows : List Std.U32) : (stored rows).length = 4*rows.length := by
  induction rows with
  | nil => rfl
  | cons r rows ih => simp only [stored,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢; rw [ih]; simp; omega

private theorem store_loop_ok (rows : Slice Std.U32) (bytes : Slice Std.U8) (room : 4*rows.val.length ≤ bytes.val.length) (n : Nat) : ∀ (i m : Std.Usize) (b out : Slice Std.U8),
    m.val = rows.val.length → m.val-i.val = n → i.val ≤ m.val → b.val = stored (rows.val.take i.val) ++ bytes.val.drop (4*i.val) →
    store_loop ⟨i,m⟩ b rows = ok out → out.val = stored rows.val ++ bytes.val.drop (4*rows.val.length) := by
  induction n with
  | zero =>
    intro i m b out mv left upto is h
    unfold store_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [store_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only at h
    subst h
    rw [is,List.take_of_length_le (by omega),show i.val = rows.val.length by omega]
  | succ n ih =>
    intro i m b out mv left upto is h
    unfold store_loop at h
    obtain ⟨c,run,h⟩ := step h
    obtain ⟨j,jv,next⟩ := next_some i m (by omega)
    simp only [store_loop.body,next,bind_ok,uncurry_apply_pair] at run
    have top := bytes.property
    obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize i 4#usize (by scalar_tac)
    simp only [mul,wmul,lift,bind_ok] at run
    obtain ⟨r,hr,run⟩ := got run
    have hr := indexed hr
    have lb : b.val.length = bytes.val.length := by
      rw [is,List.length_append,stored_length,List.length_take,List.length_drop]; omega
    have kv : k.val = 4*i.val := by rw [kv]; simp; omega
    obtain ⟨e,a,back,w,add,wadd,cut,copy,put,are⟩ := LeFields.store b (Array.to_slice (core.num.U32.to_le_bytes r)) k 4#usize (by simp [Array.to_slice]) (by rw [lb,kv]; simp; omega)
    simp only [bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
      U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
      Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,add,wadd,lift,bind_ok,bind_tc_ok,core.ops.index.IndexMutSlice,uncurry,cut] at run
    rw [array32,copy] at run
    simp only [bind_ok,bind_tc_ok,put,ok.injEq] at run
    subst run
    refine ih j m w out mv (by omega) (by omega) ?_ h
    have long : (Array.to_slice (core.num.U32.to_le_bytes r)).val.length = 4 := by simp [Array.to_slice]
    have front : (stored (rows.val.take i.val)).length = 4*i.val := by rw [stored_length,List.length_take]; omega
    have fits : min 4 (b.val.length-4*i.val) = 4 := by omega
    have more : rows.val.take j.val = rows.val.take i.val ++ [r] := by rw [jv,List.take_add_one,hr]; rfl
    rw [are,kv,more]
    simp only [List.setSlice!,long,fits,List.take_of_length_le (Nat.le_of_eq long)]
    rw [is,List.take_left' front,List.drop_append,front,List.drop_of_length_le (by omega),List.drop_drop]
    simp only [stored,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.nil_append,List.append_assoc]
    rw [show 4*i.val+(4*i.val+4-4*i.val) = 4*j.val by omega]
    simp [Array.to_slice]

/-- **The file has the rows**, one after another, and the other bytes stay. -/
theorem store_rows {bytes out : Slice Std.U8} {rows : Slice Std.U32} (room : 4*rows.val.length ≤ bytes.val.length) (h : store bytes rows = ok out) :
    out.val = stored rows.val ++ bytes.val.drop (4*rows.val.length) := by
  unfold store at h
  exact store_loop_ok rows bytes room _ 0#usize rows.len bytes out (by simp) rfl (by simp) (by simp [stored]) h

#print axioms add_all
#print axioms finish_sorts
#print axioms store_rows
end GuardRows
