import MachoInputFound

/-! The sections of pointers of a whole object. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input LinkBytes ParseRun ControlFlow
open bald_macho_types (RelocationInfo)
open bald_macho_indirect_slots (Object)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- S_NON_LAZY_SYMBOL_POINTERS, S_LAZY_SYMBOL_POINTERS and S_THREAD_LOCAL_VARIABLE_POINTERS. -/
def pointers (flags : Nat) : Bool := [6,7,0x14].contains (flags % 256)

theorem has_slots {flags : Std.U32} {b} (h : bald_macho_indirect_slots.has_indirect_slots flags = ok b) : b = pointers flags.val := by
  unfold bald_macho_indirect_slots.has_indirect_slots at h
  peel h with i is
  obtain rfl := same is
  unfold pointers
  rw [← type_same flags]
  split at h <;> cases same h
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; rfl
  · rename_i e; rw [e]; rfl
  · rename_i a b c
    have a : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 6 := fun e => a (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have b : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 7 := fun e => b (UScalar.eq_of_val_eq (by rw [e]; rfl))
    have c : ¬ (flags &&& bald_macho_types.SECTION_TYPE).val = 0x14 := fun e => c (UScalar.eq_of_val_eq (by rw [e]; rfl))
    generalize (flags &&& bald_macho_types.SECTION_TYPE).val = v at a b c
    simp [a,b,c]

/-- The section `s'` that a section `s` becomes, with the entry of the indirect symbol table for its first slot. -/
def Slotted (σ : Type) [Foreign σ] [Calls σ] (o : Object) (reserved1 : Std.U32) (s s' : MachoSection) : Prop :=
  (s' = s ∧ (s.size.val = 0 ∨ pointers s.flags.val = false)) ∨
  s.size.val ≠ 0 ∧ pointers s.flags.val = true ∧ ∃ sc r relocs back, sc.flags = s.flags ∧ sc.size = s.size ∧ sc.offset = s.offset ∧ sc.reserved1 = reserved1 ∧
    bald_macho_indirect_slots.synthesize (σ := σ) o sc s.relocs none = ok (.Ok r,relocs,back) ∧
    ∃ extras, s' = { s with relocs, extras } ∧ (r = none → extras = none) ∧ (∀ w, r = some w → ∃ x, extras = some x ∧ x.rewritten = some w ∧ x.reloc_values.val = [])

abbrev Both := core.iter.adapters.zip.Zip (core.slice.iter.IterMut MachoSection) (core.slice.iter.Iter Std.U32)

/-- Positions from `i` on are done. -/
structure Rest (σ : Type) [Foreign σ] [Calls σ] (o : Object) (slots : List Std.U32) (s s' : List MachoSection) (i : Nat) : Prop where
  long : s'.length = s.length
  before : ∀ k, k < i → s'[k]? = s[k]?
  after : ∀ k x y z, i ≤ k → s[k]? = some x → s'[k]? = some y → slots[k]? = some z → Slotted σ o z x y

theorem next_pair {s : Slice MachoSection} {slots : Slice Std.U32} {i : Nat} {x it back}
    (h : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut (core.iter.traits.iterator.IteratorSliceIterMut MachoSection)
      (core.iter.traits.iterator.IteratorSliceIter Std.U32) ⟨⟨s,i⟩,⟨slots,i⟩⟩ = ok (x,it,back)) :
    (x = none ∧ it.fst.slice = s ∧ (s.val.length ≤ i ∨ slots.val.length ≤ i) ∧ (∀ z : Both, (back z none).fst.slice = z.fst.slice ∨ ∃ a, s.val[i]? = some a ∧ (back z none).fst.slice = z.fst.slice.setAtNat i a)) ∨
    ∃ a b, x = some (a,b) ∧ s.val[i]? = some a ∧ slots.val[i]? = some b ∧ it = ⟨⟨s,i+1⟩,⟨slots,i+1⟩⟩ ∧ ∀ (z : Both) c d, (back z (some (c,d))).fst.slice = z.fst.slice.setAtNat i c := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut at h
  peel h with y first
  obtain ⟨oa,it1,back1⟩ := y
  simp only [core.iter.traits.iterator.IteratorSliceIterMut] at first
  unfold core.slice.iter.IteratorIterMut.next at first
  by_cases lt : i < s.val.length
  · simp only [show i < s.len.val from lt,_root_.dite_true] at first
    cases same first
    peel h with y second
    obtain ⟨ob,it2⟩ := y
    rcases take_ok second with ⟨rfl,done⟩ | ⟨b,rfl,at_,rfl⟩
    · cases same h
      exact .inl ⟨rfl,rfl,.inr done,fun z => .inr ⟨_,List.getElem?_eq_getElem lt,rfl⟩⟩
    · cases same h
      exact .inr ⟨_,b,rfl,List.getElem?_eq_getElem lt,at_,rfl,fun z c d => rfl⟩
  · simp only [show ¬i < s.len.val from lt,_root_.dite_false] at first
    cases same first
    cases same h
    exact .inl ⟨rfl,rfl,.inl (Nat.le_of_not_lt lt),fun z => .inl rfl⟩

private theorem put_at {α : Type} (s : Slice α) (i k : Nat) (x : α) (h : i < s.val.length) : (s.setAtNat i x).val[k]? = if i = k then some x else s.val[k]? := by
  have : (s.setAtNat i x).val = s.val.set i x := by simp [Slice.setAtNat]
  rw [this,put h]

/-- After one more step. -/
theorem Rest.step {o : Object} {slots : List Std.U32} {s : List MachoSection} {t : Slice MachoSection} {i : Nat} (all : Rest σ o slots s t.val (i+1)) {x y z}
    (hx : s[i]? = some x) (hz : slots[i]? = some z) (one : Slotted σ o z x y) : Rest σ o slots s (t.setAtNat i y).val i := by
  have inside : i < t.val.length := by rw [all.long]; exact (List.getElem?_eq_some_iff.mp hx).1
  refine ⟨by rw [← all.long]; exact Slice.setAtNat_length t i y,fun k lt => ?_,fun k a b c le ha hb hc => ?_⟩
  · rw [put_at _ _ _ _ inside,ite_eq_right (by omega)]; exact all.before k (by omega)
  · rw [put_at _ _ _ _ inside] at hb
    split at hb
    · rename_i e; subst e
      cases hb; rw [hx] at ha; cases ha; rw [hz] at hc; cases hc; exact one
    · exact all.after k a b c (by omega) ha hb hc

private theorem ended {o : Object} {slots : Slice Std.U32} {s t u : Slice MachoSection} {i : Nat} (whole : t = s) (last : s.val.length ≤ i ∨ slots.val.length ≤ i)
    (keeps : u = t ∨ ∃ a, s.val[i]? = some a ∧ u = t.setAtNat i a) : Rest σ o slots.val s.val u.val i := by
  subst whole
  have same_ : u.val = t.val := by
    rcases keeps with rfl | ⟨a,at_,rfl⟩
    · rfl
    · apply List.ext_getElem?
      intro k
      rw [put_at _ _ _ _ (List.getElem?_eq_some_iff.mp at_).1]
      split
      · rename_i e; rw [← e,at_]
      · rfl
  rw [same_]
  refine ⟨rfl,fun _ _ => rfl,fun k x y z le hx _ hz => ?_⟩
  have := (List.getElem?_eq_some_iff.mp hx).1
  have := (List.getElem?_eq_some_iff.mp hz).1
  omega

theorem pointers_loop {nm : Str} {d : Slice Std.U8} {a n : Std.U32} {count : Std.Usize} {ranges : Slice (Std.U64 × Std.U64)} {s : Slice MachoSection} {slots : Slice Std.U32}
    (fresh : ∀ x ∈ s.val, x.extras = none) : ∀ (m i : Nat) {back : Both → Both} {y : Both} {r}, s.val.length - i = m →
    add_slots_loop (σ := σ) ⟨⟨s,i⟩,⟨slots,i⟩⟩ back nm d false a n count ranges = ok (r,y) →
    (∃ e, r = some (.Err e)) ∨ r = none ∧ ∃ y', y = back y' ∧ Rest σ ⟨nm,d,false,(a,n),count,ranges⟩ slots.val s.val y'.fst.slice.val i := by
  intro m
  induction m with
  | zero =>
    intro i back y r left h
    unfold add_slots_loop at h
    rw [loop] at h
    peel h with c step
    unfold add_slots_loop.body at step
    peel step with x next
    obtain ⟨x,it1,nb⟩ := x
    rcases next_pair next with ⟨rfl,whole,last,keeps⟩ | ⟨p,q,_,hp,_⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,_,rfl,ended whole last (keeps it1)⟩
    · have := (List.getElem?_eq_some_iff.mp hp).1; omega
  | succ m ih =>
    intro i back y r left h
    unfold add_slots_loop at h
    rw [loop] at h
    peel h with c step
    unfold add_slots_loop.body at step
    peel step with x next
    obtain ⟨x,it1,nb⟩ := x
    rcases next_pair next with ⟨rfl,whole,last,keeps⟩ | ⟨p,q,rfl,hp,hq,rfl,puts⟩
    · cases same step
      cases same h
      exact .inr ⟨rfl,_,rfl,ended whole last (keeps it1)⟩
    · -- What the rest of the loop does, for a section that ends as `p'`.
      have goes {p'} (one : Slotted σ ⟨nm,d,false,(a,n),count,ranges⟩ q p p') {z' : Both} (all : Rest σ ⟨nm,d,false,(a,n),count,ranges⟩ slots.val s.val z'.fst.slice.val (i+1)) :
          Rest σ ⟨nm,d,false,(a,n),count,ranges⟩ slots.val s.val (nb z' (some (p',q))).fst.slice.val i := by
        rw [puts]; exact all.step hp hq one
      replace step : (if p.size = 0#u64 then _ else _) = ok c := step
      split at step
      · rename_i zero
        cases same step
        refine (ih (i+1) (by omega) h).imp_right fun ⟨e,y',e',all⟩ => ?_
        subst e'
        exact ⟨e,_,rfl,goes (.inl ⟨rfl,.inl (by rw [zero]; rfl)⟩) all⟩
      rename_i some_
      peel step with b kind
      have kind := has_slots kind
      split at step
      · rename_i yes
        have bare : p.extras = none := fresh p (List.mem_of_getElem? hp)
        peel step with nm1 is1
        peel step with w seen_
        obtain ⟨o1,back1⟩ := w
        rw [bare] at seen_
        cases same seen_
        peel step with w picked
        cases same picked
        peel step with w run
        obtain ⟨r2,v,values⟩ := w
        have some_ : p.size.val ≠ 0 := fun e => some_ (UScalar.eq_of_val_eq e)
        peel step with cf tried
        rcases branched.mp tried with ⟨val,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
        · cases val with
          | none =>
            cases same step
            refine (ih (i+1) (by omega) h).imp_right fun ⟨e,y',e',all⟩ => ?_
            subst e'
            exact ⟨e,_,rfl,goes (.inr ⟨some_,by rw [← kind,yes],_,none,v,_,rfl,rfl,rfl,rfl,run,_,rfl,fun _ => rfl,fun _ e => by cases e⟩) all⟩
          | some bytes_ =>
            try dsimp only at step
            peel step with w extra
            obtain ⟨se,eb⟩ := w
            cases same step
            refine (ih (i+1) (by omega) h).imp_right fun ⟨e,y',e',all⟩ => ?_
            subst e'
            unfold MachoSection.extras_mut at extra
            peel extra with w made
            obtain ⟨se1,eb1⟩ := w
            cases same extra
            peel made with x0 made1
            cases same made
            have none_ : se.reloc_values.val = [] := by
              have made1 : SectionExtras.Insts.CoreDefaultDefault.default = ok se := made1
              unfold SectionExtras.Insts.CoreDefaultDefault.default at made1
              peel made1 with v0 e0
              peel made1 with o0 e1
              cases same made1
              cases same e0
              simp [alloc.vec.Vec.new]
            exact ⟨e,_,rfl,goes (.inr ⟨some_,by rw [← kind,yes],_,some bytes_,v,_,rfl,rfl,rfl,rfl,run,some { se with rewritten := some bytes_ },rfl,(fun e => by cases e),(fun w e => ⟨_,rfl,by cases e; rfl,none_⟩)⟩) all⟩
        · peel step with r1 back_
          cases same step
          cases same h
          obtain ⟨e,rfl⟩ := residual_is back_
          exact .inl ⟨e,rfl⟩
      · rename_i no
        cases same step
        refine (ih (i+1) (by omega) h).imp_right fun ⟨e,y',e',all⟩ => ?_
        subst e'
        exact ⟨e,_,rfl,goes (.inl ⟨rfl,.inr (by rw [← kind]; simpa using no)⟩) all⟩

/-- **What `add_slots` does with the sections of an object.** -/
theorem add_slots_ok {nm : Str} {d : Slice Std.U8} {indirect : Option (Std.U32 × Std.U32)} {count : Std.Usize} {s s' : Slice MachoSection} {slots : Slice Std.U32}
    (fresh : ∀ x ∈ s.val, x.extras = none) (h : add_slots (σ := σ) nm d false indirect count s slots = ok (.Ok (),s')) :
    (s' = s ∧ ∀ x ∈ s.val, x.size.val = 0 ∨ pointers x.flags.val = false) ∨
    ∃ (a n : Std.U32) (ranges : Slice (Std.U64 × Std.U64)), indirect = some (a,n) ∧ a.val + 4*n.val ≤ d.val.length ∧ ranges.val = s.val.map (fun x => (x.addr,x.size)) ∧
      s'.val.length = s.val.length ∧ ∀ (k : Nat) x y z, s.val[k]? = some x → s'.val[k]? = some y → slots.val[k]? = some z → Slotted σ ⟨nm,d,false,(a,n),count,ranges⟩ z x y := by
  unfold add_slots at h
  peel h with i is
  cases same is
  peel h with y any_
  obtain ⟨b,it⟩ := y
  rw [core.slice.iter.IteratorSliceIter.any_eq _ () (fun x => x.size != 0#u64 && pointers x.flags.val) (fun x => by
    dsimp only [add_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionBool,add_slots.closure.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionBool.call_mut]
    by_cases z : x.size = 0#u64
    · simp [z]
    · have : ∃ b, bald_macho_indirect_slots.has_indirect_slots x.flags = ok b := by
        unfold bald_macho_indirect_slots.has_indirect_slots
        simp only [lift,Std.bind_ok]
        split <;> exact ⟨_,rfl⟩
      obtain ⟨b,e⟩ := this
      simp [z,e,has_slots e])] at any_
  have found := (congrArg Prod.fst (same any_)).symm
  clear any_
  dsimp only [List.drop_zero] at found
  replace h : (if b = true then _ else _) = ok _ := h
  split at h
  · peel h with r look
    paired h with val e
    subst e
    have look : indirect = some val := by
      cases indirect with
      | none => simp [core.option.Option.Insts.AnyhowContextTNever.with_context] at look
      | some y => simpa [core.option.Option.Insts.AnyhowContextTNever.with_context] using look
    obtain ⟨a,n⟩ := val
    peel h with a1 is
    obtain rfl := same is
    peel h with n1 is
    obtain rfl := same is
    peel h with r1 bound
    paired h with stop e
    subst e
    obtain ⟨sum,le⟩ := array_ok bound
    rw [widened,widened] at sum
    peel h with m is
    cases same is
    peel h with v all
    have yields := (core.iter.traits.iterator.Iterator.Yields.ofSlice s 0).map
      (fn := add_slots.closure_2.Insts.CoreOpsFunctionFnMutTupleShared4MachoSectionPairU64U64) (f := ()) (g := fun x => (x.addr,x.size)) (fun _ _ => rfl)
    obtain ⟨w,made,vals⟩ := yields.collect (by simp)
    obtain rfl := same (made.symm.trans all)
    peel h with y is
    cases same is
    peel h with y is
    unfold core.iter.traits.iterator.Iterator.zip.trait_default_mut at is
    peel is with b2 start
    cases same start
    cases same is
    peel h with y run
    obtain ⟨o,back⟩ := y
    refine .inr ⟨a,n,w.deref,look,by simp at sum; omega,by rw [seen,vals]; simp,?_⟩
    rcases pointers_loop fresh _ 0 rfl run with ⟨e,rfl⟩ | ⟨rfl,y',rfl,all⟩
    · cases same h
    · cases same h
      exact ⟨all.long,fun k x y z => all.after k x y z (Nat.zero_le _)⟩
  · rename_i no
    cases same h
    refine .inl ⟨rfl,fun x m => ?_⟩
    have := List.any_eq_false.mp (found.symm.trans (by simpa using no)) x m
    by_cases z : x.size.val = 0
    · exact .inl z
    · refine .inr ?_
      have : x.size ≠ 0#u64 := fun e => z (by rw [e]; rfl)
      simp_all

#print axioms add_slots_ok

end MachoInput
