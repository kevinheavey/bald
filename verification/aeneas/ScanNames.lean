import ResolveExtractPipeline
import Straight
import PartialLoop
import LoopRounds

/-! The names that the members of one visit define: a hash set, or a bit for each name with a list of the words in use. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline bald_resolve_lazy_buffers.seen
open PartialLoop
set_option linter.unusedSimpArgs false
namespace ScanNames

def Bit (words : List Std.U64) (n : Nat) : Prop := ∃ w, words[n / 64]? = some w ∧ w.val.testBit (n % 64) = true

/-- The set has the name with this key. -/
def Has : DefinitionSet → Nat → Prop
  | .Sparse s, n => ∃ x ∈ s.keys, x.val = n
  | .Dense words _, n => Bit words.val n

/-- The list has every word that is not zero. -/
def Fine : DefinitionSet → Prop
  | .Sparse _ => True
  | .Dense words touched => ∀ n w, words.val[n]? = some w → w.val ≠ 0 → ∃ i ∈ touched.val, i.val = n

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem same (q x : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq q x = ok (decide (q = x)) := rfl

private theorem bit_of (n k : Nat) : (n &&& 2^k ≠ 0) ↔ n.testBit k = true := by
  simp only [Ne,Nat.eq_iff_testBit_eq (n := n &&& 2^k) (m := 0),Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
  constructor
  · intro h
    by_contra t
    apply h
    intro i
    by_cases e : k = i
    · subst i; simpa using t
    · simp [e]
  · intro t h
    have := h k
    simp [t] at this

/-- The place of a name in the words, as the Rust computes it. -/
theorem place_exact (k : Std.Usize) : ∃ (q r : Std.Usize) (b : Std.U64), k / 64#usize = ok q ∧ k % 64#usize = ok r ∧ 1#u64 <<< r = ok b ∧
    Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 r) = b ∧ q.val = k.val / 64 ∧ b.val = 2^(k.val % 64) := by
  obtain ⟨q,div,eq⟩ := UScalar.div_spec k (y := 64#usize) (by decide)
  obtain ⟨r,rem,er⟩ := Straight.result (UScalar.rem_spec k (y := 64#usize) (by decide))
  change q.val = k.val / 64 at eq
  change r.val = k.val % 64 at er
  have lt : r.val < 64 := by rw [er]; exact Nat.mod_lt _ (by decide)
  obtain ⟨b,shift,mask,eb⟩ := Straight.result (Std.U64.ShiftLeft_spec 1#u64 r lt)
  have bits : b.val = 2^r.val := by
    rw [U64.size,U64.numBits] at mask
    change b.val = (1 <<< r.val : Nat) % 2^64 at mask
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) lt)] at mask
    exact mask
  refine ⟨q,r,b,div,rem,shift,?_,eq,er ▸ bits⟩
  apply UScalar.eq_of_val_eq
  have low : (UScalar.cast .U32 r).val % 64 = r.val := by
    rw [UScalar.cast_val_eq]
    change r.val % 2^32 % 64 = r.val
    omega
  change ((1#u64 : Std.U64).bv.shiftLeft ((UScalar.cast .U32 r).val % 64)).toNat = b.val
  rw [low,bits]
  change ((1#64 : BitVec 64) <<< r.val).toNat = _
  rw [BitVec.toNat_shiftLeft]
  change (1 <<< r.val) % 2^64 = _
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (a := 2) (by decide) lt)]

theorem bit_exact {b : Std.U64} {n : Nat} (hb : b.val = 2^n) (w : Std.U64) : (w &&& b) ≠ 0#u64 ↔ w.val.testBit n = true := by
  rw [← bit_of,← hb,Ne,UScalar.eq_equiv]
  change ¬(w &&& b).val = 0 ↔ _
  rw [UScalar.val_and]

theorem contains_exact {d : DefinitionSet} {k : Std.Usize} {b : Bool} (run : d.contains k = ok b) : b = true ↔ Has d k.val := by
  cases d with
  | Sparse s =>
    change std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s k = ok b at run
    rw [std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s k id (fun _ _ => rfl) (fun x => same x k)] at run
    cases ok_inj run
    simp only [Has,decide_eq_true_eq,List.map_id]
    exact ⟨fun h => ⟨k,h,rfl⟩,fun ⟨x,h,e⟩ => UScalar.eq_of_val_eq e ▸ h⟩
  | Dense words touched =>
    obtain ⟨q,r,m,div,rem,shift,shift',eq,em⟩ := place_exact k
    unfold DefinitionSet.contains at run
    simp only [div,bind_ok] at run
    obtain ⟨o,found,run⟩ := bound run
    have found : words.val[k.val / 64]? = o := by
      rw [← eq]
      simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using ok_inj found
    change b = true ↔ ∃ w, words.val[k.val / 64]? = some w ∧ w.val.testBit (k.val % 64) = true
    rw [found]
    cases o with
    | none => cases ok_inj run; simp
    | some w =>
      have : ok (decide ((w &&& m) ≠ 0#u64)) = ok b := by
        rw [← run]
        unfold core.option.Option.is_some_and
        simp only [DefinitionSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool,
          DefinitionSet.contains.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once,rem,shift,shift',lift,bind_ok]
        have : Shared0U64.Insts.CoreOpsBitBitAndU64U64.bitand w m = ok (w &&& m) := rfl
        rw [this,bind_ok]
        congr 1
        by_cases e : (w &&& m) = 0#u64
        · rw [e]; rfl
        · rw [bne_iff_ne.mpr e]; exact decide_eq_true e
      cases ok_inj this
      rw [decide_eq_true_eq,bit_exact em]
      simp

private theorem vec_push {α : Type} {v u : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok u) : u.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

private theorem bit_set {words : List Std.U64} {q : Nat} (h : q < words.length) (x : Std.U64) (n : Nat) :
    Bit (words.set q x) n ↔ if n / 64 = q then x.val.testBit (n % 64) = true else Bit words n := by
  unfold Bit
  by_cases e : n / 64 = q
  · rw [ite_eq_left e,e,List.getElem?_set_self h]; simp
  · rw [ite_eq_right e,List.getElem?_set_ne (Ne.symm e)]

theorem insert_exact {d d' : DefinitionSet} {k : Std.Usize} {b : Bool} (fine : Fine d) (run : d.insert k = ok (b,d')) :
    Fine d' ∧ ∀ n, Has d' n ↔ n = k.val ∨ Has d n := by
  cases d with
  | Sparse s =>
    unfold DefinitionSet.insert at run
    dsimp only at run
    rw [std.collections.hash.set.HashSet.insert.spec core.cmp.EqUsize s k (fun x => same x k),bind_ok] at run
    obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj run)
    refine ⟨trivial,fun n => ?_⟩
    unfold Has
    dsimp only
    by_cases h : k ∈ s.keys
    · rw [ite_eq_left h]
      exact ⟨.inr,fun h' => h'.elim (fun e => ⟨k,h,e.symm⟩) id⟩
    · rw [ite_eq_right h]
      simp only [List.mem_cons,exists_eq_or_imp]
      exact or_congr_left ⟨Eq.symm,Eq.symm⟩
  | Dense words touched =>
    obtain ⟨q,r,m,div,rem,shift,shift',eq,em⟩ := place_exact k
    unfold DefinitionSet.insert at run
    simp only [div,bind_ok] at run
    obtain ⟨⟨w,back⟩,at_,run⟩ := bound run
    rw [alloc.vec.Vec.index_mut_slice_index] at at_
    have inside : q.val < words.val.length := by
      unfold alloc.vec.Vec.index_mut_usize at at_
      obtain ⟨x,hx,_⟩ := bound at_
      unfold alloc.vec.Vec.index_usize at hx
      split at hx
      · simp at hx
      · rename_i y found
        have found : words.val[q.val]? = some y := by simpa using found
        exact (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨⟨w',back'⟩,at',ew,eb⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec words q inside)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj (at'.symm.trans at_))
    subst eb
    have found : words.val[q.val]? = some w' := by rw [List.getElem?_eq_getElem inside,ew]
    simp only [uncurry,rem,shift,shift',lift,bind_ok] at run
    have test := bit_exact em w'
    have here : Bit words.val k.val ↔ w'.val.testBit (k.val % 64) = true := by unfold Bit; rw [← eq,found]; simp
    have split_ (n : Nat) (e : n / 64 = q.val) : n = k.val ↔ n % 64 = k.val % 64 := by omega
    by_cases there : (w' &&& m) ≠ 0#u64
    · have yes : ((w' &&& m) != 0#u64) = true := bne_iff_ne.mpr there
      simp only [yes,ite_true] at run
      obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj run)
      have back_ : (words.set q w').val = words.val := by
        rw [alloc.vec.Vec.set_val_eq,ew]; exact List.set_getElem_self inside
      refine ⟨fun n x => by rw [back_]; exact fine n x,fun n => ?_⟩
      change Bit (words.set q w').val n ↔ n = k.val ∨ Bit words.val n
      rw [back_]
      exact ⟨.inr,fun h => h.elim (fun e => e ▸ here.mpr (test.mp there)) id⟩
    · have no : ((w' &&& m) != 0#u64) = false := bne_eq_false_iff_eq.mpr (Classical.not_not.mp there)
      simp only [no,Bool.false_eq_true,ite_false] at run
      obtain ⟨t1,more,run⟩ := bound run
      obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj run)
      have kept : ∀ i ∈ touched.val, i ∈ t1.val := by
        intro i mi
        split at more
        · rw [vec_push more]; simp [mi]
        · cases ok_inj more; exact mi
      have listed : ∃ i ∈ t1.val, i.val = q.val := by
        split at more
        · rw [vec_push more]; exact ⟨q,by simp,rfl⟩
        · rename_i nz
          cases ok_inj more
          exact fine q.val w' found fun e => nz (UScalar.eq_of_val_eq e)
      have wrote : (words.set q (w' ||| m)).val = words.val.set q.val (w' ||| m) := alloc.vec.Vec.set_val_eq ..
      constructor
      · intro n x hx nz
        rw [wrote] at hx
        by_cases e : n = q.val
        · obtain ⟨i,mi,ei⟩ := listed; exact ⟨i,mi,ei.trans e.symm⟩
        · rw [List.getElem?_set_ne (Ne.symm e)] at hx
          obtain ⟨i,mi,ei⟩ := fine n x hx nz
          exact ⟨i,kept i mi,ei⟩
      · intro n
        change Bit (words.set q (w' ||| m)).val n ↔ n = k.val ∨ Bit words.val n
        rw [wrote,bit_set inside]
        by_cases e : n / 64 = q.val
        · have both : Bit words.val n ↔ w'.val.testBit (n % 64) = true := by unfold Bit; rw [e,found]; simp
          rw [ite_eq_left e,both,split_ n e,UScalar.val_or,Nat.testBit_or,em,Nat.testBit_two_pow]
          simp only [Bool.or_eq_true,decide_eq_true_eq]
          rw [or_comm]
          exact or_congr_left ⟨Eq.symm,Eq.symm⟩
        · rw [ite_eq_right e]
          exact ⟨.inr,fun h => h.elim (fun x => absurd (x ▸ eq.symm) e) id⟩

/-- Afterwards the set is empty. -/
theorem clear_exact {d d' : DefinitionSet} (fine : Fine d) (run : d.clear = ok d') : Fine d' ∧ ∀ n, ¬Has d' n := by
  cases d with
  | Sparse s =>
    unfold DefinitionSet.clear at run
    obtain ⟨e,h,run⟩ := bound run
    cases ok_inj h
    cases ok_inj run
    exact ⟨trivial,fun n h => by obtain ⟨x,m,_⟩ := h; simp at m⟩
  | Dense words touched =>
    unfold DefinitionSet.clear at run
    obtain ⟨it,h1,run⟩ := bound run
    cases ok_inj (show ok (⟨touched.deref,0⟩ : core.slice.iter.Iter Std.Usize) = ok it from h1)
    obtain ⟨ws,h2,run⟩ := bound run
    obtain ⟨t1,_,run⟩ := bound run
    cases ok_inj run
    have empty : ∀ (n : Nat) (w : Std.U64), ws.val[n]? = some w → w.val = 0 := by
      unfold DefinitionSet.clear_loop at h2
      refine Gives.loops (fun x => x.1.slice = touched.deref ∧ ∀ (n : Nat) (w : Std.U64), x.2.val[n]? = some w → w.val ≠ 0 →
          ∃ j i, x.1.i ≤ j ∧ touched.val[j]? = some i ∧ i.val = n)
        (post := fun ws : alloc.vec.Vec Std.U64 => ∀ (n : Nat) (w : Std.U64), ws.val[n]? = some w → w.val = 0) ?_ ⟨rfl,fun n w hw nz => ?_⟩ ws h2
      · rintro ⟨⟨list,at0⟩,ws⟩ ⟨is,left_⟩ r step
        dsimp only at is left_ step
        subst is
        unfold DefinitionSet.clear_loop.body at step
        have list_ : touched.deref.val = touched.val := by simp [alloc.vec.Vec.deref]
        cases rest : touched.val.drop at0 with
        | cons x xs =>
          have here : touched.val[at0]? = some x := by rw [← List.head?_drop,rest]; rfl
          rw [(LoopRounds.item _ _ x xs (list_ ▸ rest)).1,bind_ok] at step
          simp only [uncurry] at step
          obtain ⟨⟨_,back⟩,at_,step⟩ := bound step
          cases ok_inj step
          rw [alloc.vec.Vec.index_mut_slice_index] at at_
          unfold alloc.vec.Vec.index_mut_usize at at_
          obtain ⟨_,_,at_⟩ := bound at_
          obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj at_)
          refine ⟨rfl,fun n w hw nz => ?_⟩
          dsimp only at hw ⊢
          rw [alloc.vec.Vec.set_val_eq] at hw
          by_cases e : n = x.val
          · subst e
            rw [List.getElem?_set] at hw
            simp only [ite_true] at hw
            split at hw
            · cases Option.some.inj hw; exact absurd rfl nz
            · cases hw
          · rw [List.getElem?_set_ne (Ne.symm e)] at hw
            obtain ⟨j,i,le,hj,ei⟩ := left_ n w hw nz
            refine ⟨j,i,?_,hj,ei⟩
            rcases Nat.lt_or_eq_of_le le with lt | eq
            · exact lt
            · subst eq; cases Option.some.inj (hj.symm.trans here); exact absurd ei.symm e
        | nil =>
          rw [LoopRounds.noItem _ _ (list_ ▸ rest),bind_ok] at step
          cases ok_inj step
          intro n w hw
          by_contra nz
          obtain ⟨j,i,le,hj,_⟩ := left_ n w hw nz
          have := (List.getElem?_eq_some_iff.mp hj).1
          have := List.drop_eq_nil_iff.mp rest
          omega
      · obtain ⟨i,mi,ei⟩ := fine n w hw nz
        obtain ⟨j,hj⟩ := List.getElem?_of_mem mi
        exact ⟨j,i,Nat.zero_le _,hj,ei⟩
    refine ⟨fun n w hw nz => absurd (empty n w hw) nz,fun n h => ?_⟩
    obtain ⟨w,hw,bit⟩ := h
    rw [empty _ w hw] at bit
    simp at bit
set_option linter.unusedTactic false in
/-- A new set has no names. -/
theorem new_exact {b : Std.Usize} {p : Bool} {d : DefinitionSet} (run : DefinitionSet.new b p = ok d) : Fine d ∧ ∀ n, ¬Has d n := by
  have sparse : Fine (.Sparse ⟨[]⟩) ∧ ∀ n, ¬Has (.Sparse ⟨[]⟩) n := ⟨trivial,fun n ⟨_,h,_⟩ => by cases h⟩
  unfold DefinitionSet.new at run
  -- The assertion is only there with overflow checks.
  try obtain ⟨_,_,run⟩ := bound run
  try obtain ⟨_,_,run⟩ := bound run
  cases p with
  | false =>
    obtain ⟨hs,h,run⟩ := bound run
    cases ok_inj h
    cases ok_inj run
    exact sparse
  | true =>
    simp only [ite_true] at run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨_,_,run⟩ := bound run
    obtain ⟨inside,_,run⟩ := bound run
    cases inside with
    | false =>
      obtain ⟨hs,h,run⟩ := bound run
      cases ok_inj h
      cases ok_inj run
      exact sparse
    | true =>
      simp only [ite_true] at run
      obtain ⟨size,_,run⟩ := bound run
      obtain ⟨v,h,run⟩ := bound run
      cases ok_inj run
      obtain ⟨v',h',val,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 size rfl)
      cases ok_inj (h'.symm.trans h)
      have zero : ∀ (n : Nat) (w : Std.U64), v.val[n]? = some w → w.val = 0 := fun n w at_ => by
        rw [val] at at_
        rw [(List.mem_replicate.mp (List.mem_of_getElem? at_)).2]; rfl
      refine ⟨fun n w at_ ne => (ne (zero n w at_)).elim,fun n ⟨w,at_,bit⟩ => ?_⟩
      rw [zero _ w at_] at bit
      simp at bit

#print axioms contains_exact
#print axioms insert_exact
#print axioms clear_exact
#print axioms new_exact
end ScanNames
