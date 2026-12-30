import MachoDylibUses

/-! Which libraries a link leaves out, and what stays of the list. -/
open Aeneas Aeneas.Std Result
open MachoLink.Libraries (Row goes)
open bald_macho_dylib_plan
open MachoDylibCombine (step got rounds indexed at_ at_mut pushed useOf rowOf rows plain get_is)
open MachoDylibKeep (survivors)
namespace MachoDylibLeave
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem system_is (s : String) {b} (run : alloc.string.String.Insts.CoreCmpPartialEqShared0Str.eq s (toStr "/usr/lib/libSystem.B.dylib") = ok b) :
    b = (s == "/usr/lib/libSystem.B.dylib") := by
  obtain ⟨x,x_,run⟩ := step run
  have x_ := alloc.string.String.bytes_of_borrow x_
  obtain rfl := got run
  rw [← x_]
  have other : (toStr "/usr/lib/libSystem.B.dylib").val = alloc.string.String.bytes "/usr/lib/libSystem.B.dylib" := by
    simp only [toStr,Slice.from_val,alloc.string.String.bytes,ByteArray.toList_eq_data]; rfl
  rw [other,Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  unfold alloc.string.String.bytes at h
  have h := List.map_injective_iff.mpr (fun a b e => by
    have := congrArg UScalar.bv e
    exact UInt8.toBitVec_inj.mp this) h
  have : s.toByteArray = "/usr/lib/libSystem.B.dylib".toByteArray := by
    apply ByteArray.ext
    exact Array.toList_inj.mp h
  exact String.toByteArray_inj.mp this

theorem contains_is {l : Slice Std.Usize} {x : Std.Usize} {b} (run : core.slice.Slice.contains core.cmp.PartialEqUsize l x = ok b) :
    b = decide (x.val ∈ l.val.map (·.val)) := by
  unfold core.slice.Slice.contains at run
  revert run
  generalize l.val = l
  induction l with
  | nil => intro run; have : ok false = ok b := run; simp [← got this]
  | cons y l ih =>
    intro run
    rw [List.anyM_cons] at run
    obtain ⟨c,c_,run⟩ := step run
    have c_ : c = decide (x = y) := by simpa [core.cmp.PartialEqUsize] using c_.symm
    subst c_
    by_cases e : x = y
    · subst e
      have run : (pure true : Result Bool) = ok b := by simpa using run
      have := got (show ok true = ok b from run)
      simp [← this]
    · rw [ih (by simpa [e] using run)]
      have : ¬ x.val = y.val := fun h => e (UScalar.eq_of_val_eq h)
      simp [this]

theorem leaving_is {unused_ : Slice Std.Usize} {all : Bool} {d : Slice bald_macho_dylib.MachoDylib} {u : Slice bald_macho_core.DylibUse} {r}
    (run : leaving unused_ all d u = ok r) : r.val.length = d.val.length ∧ ∀ (k : Nat) x, d.val[k]? = some x →
      r.val[k]? = some (decide (k ∈ unused_.val.map (·.val)) && goes all (rowOf x ((u.val[k]?).getD plain))) := by
  unfold leaving leaving_loop at run
  dsimp only at run
  refine rounds (left := fun x => d.val.length-x.val.length)
    (keeps := fun c => c.val.length ≤ d.val.length ∧ ∀ (k : Nat) x, k < c.val.length → d.val[k]? = some x →
      c.val[k]? = some (decide (k ∈ unused_.val.map (·.val)) && goes all (rowOf x ((u.val[k]?).getD plain))))
    (post := fun r => r.val.length = d.val.length ∧ ∀ (k : Nat) x, d.val[k]? = some x →
      r.val[k]? = some (decide (k ∈ unused_.val.map (·.val)) && goes all (rowOf x ((u.val[k]?).getD plain)))) ?_ ?_ _ r
    ⟨by simp [alloc.vec.Vec.with_capacity],fun k x h => by simp [alloc.vec.Vec.with_capacity] at h⟩ run
  · intro c y ⟨le_,past⟩ body
    unfold leaving_loop.body at body
    dsimp only at body
    split at body
    rotate_left
    · simp at body
    rename_i less
    have less : c.val.length < d.val.length := by simpa using less
    have here : (alloc.vec.Vec.len c).val = c.val.length := by simp
    obtain ⟨x,x_,body⟩ := step body
    have x_ := indexed x_
    rw [here] at x_
    obtain ⟨sys,sys_,body⟩ := step body
    have sys_ := system_is _ sys_
    obtain ⟨opt,opt_,body⟩ := step body
    have opt_ : opt = (all || x.dead_strippable) := by revert opt_; cases all <;> intro h <;> simpa using (got h).symm
    obtain ⟨o,o_,body⟩ := step body
    obtain ⟨o1,o1_,body⟩ := step body
    obtain ⟨v,v_,body⟩ := step body
    have v_ := get_is o_ o1_ v_
    rw [here] at v_
    obtain ⟨b,b_,body⟩ := step body
    have b_ := contains_is b_
    rw [here] at b_
    obtain ⟨b1,b1_,body⟩ := step body
    obtain ⟨c2,c2_,body⟩ := step body
    have c2_ := pushed c2_
    obtain rfl : c2 = y := by simpa using body
    have b1_ : b1 = (decide (c.val.length ∈ unused_.val.map (·.val)) && goes all (rowOf x ((u.val[c.val.length]?).getD plain))) := by
      rw [← b_,← v_]
      revert b1_
      cases b with
      | false => intro h; simpa using (got h).symm
      | true =>
        rw [ite_eq_left rfl]
        cases sys with
        | true => intro h; rw [← got h]; simp [goes,rowOf,bne,← sys_]
        | false =>
          intro h
          have h : drops opt v = ok b1 := by simpa using h
          rw [Bool.true_and,goes]
          have : ((rowOf x v).name != "/usr/lib/libSystem.B.dylib") = true := by simp only [rowOf,bne,← sys_]; rfl
          rw [this,Bool.true_and,opt_] at *
          unfold drops at h
          revert h
          simp only [rowOf,useOf]
          cases all <;> cases x.dead_strippable <;> cases v.autolinked <;> cases v.needed <;> cases v.reexport <;> intro h <;> simpa using (got h).symm
    refine ⟨⟨by rw [c2_]; simp; omega,fun k z hk hz => ?_⟩,by rw [c2_]; simp; omega⟩
    rw [c2_] at hk ⊢
    by_cases e : k = c.val.length
    · subst e
      rw [hz] at x_
      obtain rfl := Option.some.inj x_
      simp [b1_]
    · rw [List.getElem?_append_left (by simp at hk; omega)]
      exact past k z (by simp at hk; omega) hz
  · intro c r ⟨le_,past⟩ body
    unfold leaving_loop.body at body
    dsimp only at body
    split at body
    · obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      obtain ⟨_,_,body⟩ := step body
      simp at body
    · rename_i more
      have more : ¬ c.val.length < d.val.length := by simpa using more
      obtain rfl : c = r := by simpa using body
      exact ⟨by omega,fun k x h => past k x (by have := (List.getElem?_eq_some_iff.mp h).1; omega) h⟩

theorem survivors_rows : ∀ (d : List bald_macho_dylib.MachoDylib) (u : List bald_macho_core.DylibUse) (g : List Bool), d.length = u.length →
    rows (survivors d g) (survivors u g) = survivors (rows d u) g
  | [], [], g, _ => by cases g <;> rfl
  | x :: d, y :: u, [], _ => by simp [MachoDylibKeep.survivors_nil,rows]
  | x :: d, y :: u, b :: g, h => by
    have := survivors_rows d u g (by simpa using h)
    cases b <;> simp_all [survivors,rows]

/-- What a row says of a library. -/
def known (d : bald_macho_dylib.MachoDylib) : String × Std.U32 × Std.U32 × Bool := (d.install_name,d.current_version,d.compatibility_version,d.dead_strippable)

theorem rows_known : ∀ {d e : List bald_macho_dylib.MachoDylib} {u : List bald_macho_core.DylibUse}, d.map known = e.map known → rows d u = rows e u
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: _, _ :: _, [], _ => rfl
  | x :: d, y :: e, v :: u, h => by
    simp only [List.map_cons,List.cons.injEq] at h
    have := rows_known (u := u) h.2
    have k := h.1
    simp only [known,Prod.mk.injEq] at k
    simp only [rows,List.zipWith_cons_cons] at this ⊢
    rw [this]
    simp [rowOf,k]

theorem survivors_length {α β} : ∀ (d : List α) (u : List β) (g : List Bool), d.length = u.length → (survivors d g).length = (survivors u g).length
  | [], [], g, _ => by cases g <;> rfl
  | x :: d, y :: u, [], _ => rfl
  | x :: d, y :: u, b :: g, h => by
    have := survivors_length d u g (by simpa using h)
    cases b <;> simp_all [survivors]

/-- What stays of the list. Weak exports that go are given back, which is for the names that the image exports. -/
theorem remove_is {d : alloc.vec.Vec bald_macho_dylib.MachoDylib} {u : alloc.vec.Vec bald_macho_core.DylibUse} {g : Slice Bool} (same : d.val.length = u.val.length) {w d' u'}
    (run : remove d u g = ok (w,d',u')) : rows d'.val u'.val = survivors (rows d.val u.val) g.val ∧ d'.val.length = u'.val.length := by
  unfold remove at run
  obtain ⟨⟨d1,w1⟩,looped,run⟩ := step run
  obtain ⟨d2,keep1,run⟩ := step run
  obtain ⟨u2,keep2,run⟩ := step run
  obtain ⟨rfl,rfl,rfl⟩ : w1 = w ∧ d2 = d' ∧ u2 = u' := by simpa using run
  have alike : d1.val.map known = d.val.map known := by
    unfold remove_loop at looped
    refine rounds (left := fun x => d.val.length-x.2.2.val) (keeps := fun x => x.1.val.map known = d.val.map known)
      (post := fun r => r.1.val.map known = d.val.map known) ?_ ?_ _ (d1,w1) rfl looped
    · rintro ⟨x,w,index⟩ y k body
      dsimp only at k body
      have size : x.val.length = d.val.length := by simpa using congrArg List.length k
      unfold remove_loop.body at body
      dsimp only at body
      split at body
      rotate_left
      · simp at body
      rename_i less
      have less : index.val < x.val.length := by simpa using less
      have top : x.val.length ≤ Std.Usize.max := x.property
      obtain ⟨b,_,body⟩ := step body
      obtain ⟨⟨x1,w2⟩,put,body⟩ := step body
      obtain ⟨next,add,body⟩ := step body
      obtain ⟨j,add',wadd,j_⟩ := Straight.plusSize index 1#usize (by change index.val+1 ≤ _; omega)
      have j_ : j.val = index.val+1 := j_
      obtain rfl : j = next := by
        simp only [add',wadd,lift] at add
        exact got add
      obtain rfl : (x1,w2,j) = y := by simpa using body
      refine ⟨?_,by dsimp only; omega⟩
      dsimp only
      cases b with
      | false => have : x = x1 := congrArg Prod.fst (got put); rw [← this]; exact k
      | true =>
        obtain ⟨⟨m,back⟩,m_,put⟩ := step put
        obtain ⟨⟨w3,v⟩,_,put⟩ := step put
        obtain ⟨m1,m2⟩ := at_mut m_
        have : back { m with weak_exports := v } = x1 := congrArg Prod.fst (got put)
        rw [← this,← k]
        rw [m2,List.map_set]
        apply List.ext_getElem?
        intro q
        rw [List.getElem?_set]
        split
        · rename_i e
          subst e
          rw [List.length_map,ite_eq_left less,List.getElem?_map,m1]; rfl
        · rfl
    · rintro ⟨x,w,index⟩ r k body
      dsimp only at k body
      unfold remove_loop.body at body
      dsimp only at body
      split at body
      · obtain ⟨_,_,body⟩ := step body
        obtain ⟨⟨_,_⟩,_,body⟩ := step body
        obtain ⟨_,_,body⟩ := step body
        simp at body
      · obtain rfl : (x,w) = r := by simpa using body
        exact k
  obtain ⟨r1,k1,is1⟩ := MachoDylibKeep.keep_exact d1 g
  obtain ⟨r2,k2,is2⟩ := MachoDylibKeep.keep_exact u g
  rw [k1] at keep1
  rw [k2] at keep2
  obtain rfl := got keep1
  obtain rfl := got keep2
  have size : d1.val.length = d.val.length := by simpa using congrArg List.length alike
  rw [is1,is2,survivors_rows _ _ _ (size.trans same),rows_known alike]
  exact ⟨rfl,survivors_length _ _ _ (size.trans same)⟩

#print axioms leaving_is
#print axioms remove_is
end MachoDylibLeave
