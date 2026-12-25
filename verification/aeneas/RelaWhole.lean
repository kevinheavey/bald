import ElfReplaceRela
import ParseRun
import PartialLoop

/-! `.rela.dyn` when a patch writes all of the table again. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_rela
open PartialLoop (Gives)
namespace RelaWhole
set_option linter.unusedSimpArgs false


abbrev Row := bald_elf_replace_elf.Rela

/-- `s` is the row `r` with the number that its symbol has now. -/
def Renames (index : Slice Std.U32) (r s : Row) : Prop :=
  ∃ n, index.val[r.sym.val]? = some n ∧ n ≠ bald_elf_replace_unbind.GONE ∧ s = { r with sym := n }

/-- The symbol of the row is an export that the patch removes. -/
def removed (index : Slice Std.U32) (r : Row) : Bool := index.val[r.sym.val]? == some bald_elf_replace_unbind.GONE

theorem widened (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem not_gone (o : Option Std.U32) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU32)) o
      (some bald_elf_replace_unbind.GONE) = ok (!(o == some bald_elf_replace_unbind.GONE)) := by
  cases o with
  | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq]
  | some k =>
    by_cases h : k = bald_elf_replace_unbind.GONE <;>
      simp [h,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq,
        core.cmp.PartialEqU32,core.cmp.impls.PartialEqU32.eq,liftFun2]

theorem renumbered (index : Slice Std.U32) (n : Std.U32) : Gives (bald_elf_replace_unbind.renumbered index n) fun o => ∀ k, o = .Ok k →
    index.val[n.val]? = some k ∧ k ≠ bald_elf_replace_unbind.GONE := by
  unfold bald_elf_replace_unbind.renumbered
  refine Gives.step fun i wide => Gives.step fun o got => Gives.step fun o1 copied => ?_
  obtain rfl := ParseRun.same wide
  obtain rfl := ParseRun.same copied
  have got : index.val[n.val]? = o := by rw [← widened]; simpa [core.slice.Slice.get] using got
  cases o with
  | none => exact Gives.step fun _ _ => Gives.ret (by rintro k ⟨⟩)
  | some k =>
    dsimp only
    split
    · exact Gives.step fun _ _ => Gives.ret (by rintro k ⟨⟩)
    · rename_i no
      refine Gives.ret ?_
      rintro k ⟨rfl⟩
      exact ⟨got,fun h => no (by rw [h]; unfold bald_elf_replace_unbind.GONE; rfl)⟩

private theorem each (v : alloc.vec.Vec Row) (index : Slice Std.U32) : Gives (do
      let (iter, into_iter_back) ← alloc.vec.IntoIteratorMutVec.into_iter v
      renumber_loop into_iter_back iter (fun im => im) index) fun o => ∀ out, o = .Ok out → List.Forall₂ (Renames index) v.slice.val out.val := by
  refine Gives.step fun ⟨it,into⟩ start => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same start)
  unfold renumber_loop
  -- The rows up to `i` are done. `back` puts them before those that follow.
  refine Gives.loops (fun x : core.slice.iter.IterMut Row × (core.slice.iter.IterMut Row → core.slice.iter.IterMut Row) =>
    x.1.slice = v.slice ∧ x.1.i ≤ v.slice.val.length ∧ ∃ ys, List.Forall₂ (Renames index) (v.slice.val.take x.1.i) ys ∧
      ∀ im : core.slice.iter.IterMut Row, im.slice.val.length = v.slice.val.length → (x.2 im).slice.val = ys ++ im.slice.val.drop x.1.i) ?_ ⟨rfl,by simp,[],by simp,by simp⟩
  rintro ⟨⟨sl,i⟩,back⟩ ⟨same,le,ys,rows,put⟩
  dsimp only at same le rows put ⊢
  subst same
  have len : ys.length = i := by have := rows.length_eq; rw [List.length_take] at this; omega
  unfold renumber_loop.body core.slice.iter.IteratorIterMut.next
  by_cases lt : i < v.slice.val.length
  · have lt' : i < (Slice.len v.slice).val := by simpa using lt
    rw [dite_eq_left lt']
    refine Gives.step fun ⟨o,it',next⟩ got => ?_
    obtain ⟨rfl,h⟩ := Prod.mk.inj (ParseRun.same got)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    refine Gives.step fun r now => Gives.step fun cf b => ?_
    have now := renumbered index _ r now
    cases r with
    | Err e => obtain rfl := ParseRun.same b; exact Gives.step fun r1 h => Gives.ret (by
        obtain ⟨_,_,h⟩ := PartialLoop.bound h
        rw [← ParseRun.same h]; rintro out ⟨⟩)
    | Ok n =>
      obtain rfl := ParseRun.same b
      obtain ⟨at_,ne⟩ := now n rfl
      refine Gives.ret ⟨rfl,lt,ys ++ [{ v.slice[i]'lt with sym := n }],?_,fun im long => ?_⟩
      · have : v.slice.val.take (i+1) = v.slice.val.take i ++ [v.slice[i]'lt] := List.take_succ_eq_append_getElem lt
        rw [this]
        exact List.rel_append rows (.cons ⟨n,at_,ne,rfl⟩ .nil)
      · have write (y : Row) : (back { im with slice := im.slice.setAtNat i y }).slice.val = ys ++ y :: im.slice.val.drop (i+1) := by
          have set : (im.slice.setAtNat i y).val = im.slice.val.set i y := by simp [Slice.setAtNat]
          rw [put _ (by simp only [set,List.length_set]; exact long)]
          simp only [set]
          rw [List.drop_eq_getElem_cons (by simpa [long] using lt),List.getElem_set_self,List.drop_set_of_lt (Nat.lt_succ_self i)]
        exact (write _).trans (by simp only [List.append_assoc,List.singleton_append]; rfl)
  · have lt' : ¬ i < (Slice.len v.slice).val := by simpa using lt
    rw [dite_eq_right lt']
    refine Gives.step fun ⟨o,it',next⟩ got => ?_
    obtain ⟨rfl,h⟩ := Prod.mk.inj (ParseRun.same got)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    refine Gives.ret ?_
    rintro out ⟨rfl⟩
    show List.Forall₂ _ _ (back ⟨v.slice,i⟩).slice.val
    rw [put _ rfl]
    simp only [List.drop_of_length_le (Nat.le_of_not_lt lt),List.append_nil]
    rw [List.take_of_length_le (Nat.le_of_not_lt lt)] at rows
    exact rows

theorem renumber_exact (rows : alloc.vec.Vec Row) (index : Slice Std.U32) : Gives (renumber rows index) fun o => ∀ out, o = .Ok out →
    List.Forall₂ (Renames index) (rows.val.filter fun r => !removed index r) out.val := by
  unfold renumber
  have keep := alloc.vec.Vec.retain_filter renumber.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool rows index
    (fun r => !removed index r) (fun r => by
      show (do let i ← lift (UScalar.cast .Usize r.sym); let o ← ok index.val[i.val]?
               let b ← core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU32)) o
                 (some bald_elf_replace_unbind.GONE); ok (b,index)) = _
      simp only [lift,bind_tc_ok,widened,removed]
      rw [not_gone]; simp only [bind_tc_ok])
  refine Gives.step fun left ran => ?_
  obtain rfl := ParseRun.same (keep.symm.trans ran)
  refine (each _ index).imp fun o h out is => ?_
  have h : List.Forall₂ (Renames index) (alloc.vec.Vec.from (rows.val.filter fun r => !removed index r) _).val out.val := h out is
  simpa using h

/-- **The rows of the table.** They are the image's without those that are `gone`, as `retell` changed them for thread-local slots, and
the patch's own, in the order that `last` puts them in. If the symbols have new numbers, each row has the one of its symbol, and
the rows of the exports that the patch removes are left out. -/
theorem whole_exact {A B C : Type} (goes : core.ops.function.Fn A Row Bool)
    (tells : core.ops.function.FnOnce B (alloc.vec.Vec Row) (core.result.Result (alloc.vec.Vec Row) String))
    (orders : core.ops.function.FnOnce C (alloc.vec.Vec Row) (alloc.vec.Vec Row)) (rows : alloc.vec.Vec Row) (gone : A) (retell : B)
    (new : Slice Row) (last : C) (index : Option (Slice Std.U32)) (key : Row → Bool) (pure_ : ∀ r, goes.call gone r = ok (key r)) :
    Gives (whole goes tells orders rows gone retell new last index) fun o => ∀ out, o = .Ok out →
      ∃ kept told joined all : alloc.vec.Vec Row, kept.val = rows.val.filter (fun r => !key r) ∧ tells.call_once retell kept = ok (.Ok told) ∧
        joined.val = told.val ++ new.val ∧ orders.call_once last joined = ok all ∧
        match index with
        | none => out = all
        | some index => List.Forall₂ (Renames index) (all.val.filter fun r => !removed index r) out.val := by
  unfold whole
  have keep := alloc.vec.Vec.retain_filter (whole.closure.Insts.CoreOpsFunctionFnMutTupleShared3RelaBool goes tells orders) rows gone
    (fun r => !key r) (fun r => by
      show (goes.call gone r >>= fun b => ok (decide ¬(b = true),gone)) = _
      rw [pure_]; cases key r <;> simp)
  refine Gives.step fun kept ran => ?_
  obtain rfl := ParseRun.same (keep.symm.trans ran)
  refine Gives.step fun r tell => Gives.step fun cf b => ?_
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    intro o h out is
    obtain ⟨_,_,h⟩ := PartialLoop.bound h
    rw [is] at h; cases ParseRun.same h
  | Ok told =>
  obtain rfl := ParseRun.same b
  refine Gives.step fun joined add => Gives.step fun all order => ?_
  have add : joined.val = told.val ++ new.val := by
    by_cases room : told.val.length + new.val.length ≤ Usize.max
    · obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec bald_elf_replace_elf.Rela.Insts.CoreCloneClone told new
        (fun _ _ => rfl) room)
      rw [run] at add; exact ParseRun.same add ▸ is
    · unfold alloc.vec.Vec.extend_from_slice at add
      rw [dite_eq_right room] at add; simp at add
  cases index with
  | none =>
    refine Gives.ret ?_
    rintro out ⟨rfl⟩
    exact ⟨_,told,joined,all,by simp,tell,add,order,rfl⟩
  | some index => exact (renumber_exact all index).imp fun o h out is => ⟨_,told,joined,all,by simp,tell,add,order,h out is⟩

#print axioms renumber_exact
#print axioms whole_exact
end RelaWhole
