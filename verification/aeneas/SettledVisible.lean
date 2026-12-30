import OrderedNames

/-! The steps after the object walk keep the visibility of each name that has a definition. Only the step for undefined names can change it, and only for those. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_assign
open bald_resolve_types (Global Definition)
open bald_resolve_names (NameIndex)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem parts {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem same_ {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- Each global keeps its visibility, and a definition if it has one. There can be more globals. -/
def Steadies (gs gs' : List (Global (σ := σ))) : Prop :=
  ∀ (i : Nat) g, gs[i]? = some g → ∃ g', gs'[i]? = some g' ∧ g'.visibility = g.visibility ∧ (g.rank ≠ 0#u8 → g'.rank ≠ 0#u8)

omit [Calls σ] in
theorem Steadies.refl (gs : List (Global (σ := σ))) : Steadies gs gs := fun _ g h => ⟨g,h,rfl,id⟩
omit [Calls σ] in
theorem Steadies.trans {a b c : List (Global (σ := σ))} (h : Steadies a b) (k : Steadies b c) : Steadies a c := fun i g at_ => by
  obtain ⟨g1,at1,v1,r1⟩ := h i g at_
  obtain ⟨g2,at2,v2,r2⟩ := k i g1 at1
  exact ⟨g2,at2,v2.trans v1,r2 ∘ r1⟩
omit [Calls σ] in
private theorem Steadies.set {gs : List (Global (σ := σ))} {i : Nat} {g g' : Global (σ := σ)} (at_ : gs[i]? = some g) (v : g'.visibility = g.visibility)
    (r : g.rank ≠ 0#u8 → g'.rank ≠ 0#u8) : Steadies gs (gs.set i g') := by
  intro j x here
  by_cases e : i = j
  · subst e
    rw [at_] at here; cases here
    exact ⟨g',List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1,v,r⟩
  · exact ⟨x,by rw [List.getElem?_set_ne e]; exact here,rfl,id⟩

private theorem interns {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))} {keys n id}
    (ran : bald_resolve_types.intern_extra shards gs keys n = ok (id,gs',shards')) : Steadies gs.val gs'.val := by
  obtain ⟨h,_,ran⟩ := parts ran
  obtain ⟨c,_,ran⟩ := parts ran
  obtain ⟨i,_,ran⟩ := parts ran
  obtain ⟨o,_,ran⟩ := parts ran
  cases o with
  | some g =>
    obtain ⟨_,_,ran⟩ := parts ran
    cases same_ ran; exact .refl _
  | none =>
    obtain ⟨_,_,ran⟩ := parts ran
    obtain ⟨g1,_,ran⟩ := parts ran
    obtain ⟨gs1,push,ran⟩ := parts ran
    obtain ⟨_,_,ran⟩ := parts ran
    obtain ⟨_,_,ran⟩ := parts ran
    cases same_ ran
    intro j x at_
    refine ⟨x,?_,rfl,fun h => h⟩
    have pushed : gs'.val = gs.val ++ [g1] := by
      unfold alloc.vec.Vec.push at push
      dsimp only at push
      by_cases room : (decide (gs.val.length + 1 ≤ U32.max) || decide (gs.val.length + 1 ≤ Usize.max)) = true
      · rw [dite_eq_left room] at push
        rw [← same_ push]; simp
      · rw [dite_eq_right room] at push
        simp at push
    rw [pushed,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_

omit [Calls σ] in
/-- One place of the list gets a new value. -/
private theorem written_ {gs : alloc.vec.Vec (Global (σ := σ))} {i : Std.Usize} {g back}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Global (σ := σ))) gs i = ok (g,back)) {g' : Global (σ := σ)}
    (v : g'.visibility = g.visibility) (r : g.rank ≠ 0#u8 → g'.rank ≠ 0#u8) : Steadies gs.val (back g').val := by
  by_cases inside : i.val < gs.val.length
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec gs i inside)
    cases same_ (read.symm.trans run)
    simpa using Steadies.set (List.getElem?_eq_getElem inside) v r
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,inside] at read

omit [Foreign σ] [Calls σ] in
private theorem pushed_ {α : Type} {v w : alloc.vec.Vec α} {x : α} (push : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at push
  dsimp only at push
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at push
    rw [← same_ push]; simp
  · rw [dite_eq_right room] at push
    simp at push

private theorem bounds_ {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))} {keys n id}
    (ran : assign_bound shards gs keys n = ok (id,gs',shards')) : Steadies gs.val gs'.val := by
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨i,_,ran⟩ := parts ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,ran⟩ := parts ran
  cases same_ ran
  simp only [define_by_linker,bald_resolve_types.RANK_STRONG] at made
  have made := (same_ made).symm
  exact (interns step).trans (written_ read (by rw [made]) fun _ => by rw [made]; simp)

/-- The number of a global. -/
private def number_ (id : bald_input_types.GlobalId) : Nat := (show Std.U32 from id).val

private theorem bound_strong {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))} {keys n id}
    (ran : assign_bound shards gs keys n = ok (id,gs',shards')) : ∃ g, gs'.val[number_ id]? = some g ∧ g.rank ≠ 0#u8 := by
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨i,num,ran⟩ := parts ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,ran⟩ := parts ran
  cases same_ ran
  have eq : i.val = number_ id := by
    simp only [bald_input_types.GlobalId.index] at num
    rw [← same_ num]; simp [number_]
  simp only [define_by_linker,bald_resolve_types.RANK_STRONG] at made
  have made := (same_ made).symm
  by_cases inside : i.val < gs1.val.length
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec gs1 i inside)
    cases same_ (read.symm.trans run)
    exact ⟨g1,by rw [← eq]; simp [inside],by rw [made]; simp⟩
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,inside] at read

private theorem forces {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))} {keys n arena arena'}
    (ran : force_name arena shards gs keys n = ok (arena',gs',shards')) : Steadies gs.val gs'.val := by
  obtain ⟨⟨m,a1⟩,_,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨i,_,ran⟩ := parts ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,ran⟩ := parts ran
  cases same_ ran
  have kept : g1.visibility = g.visibility ∧ g1.rank = g.rank := by
    obtain ⟨o,_,made⟩ := parts made
    simp only [bald_resolve_types.Global.set_strong_ref] at made
    repeat' split at made
    all_goals obtain rfl := same_ made; exact ⟨rfl,rfl⟩
  exact (interns step).trans (written_ read kept.1 fun h => by rw [kept.2]; exact h)

private theorem forced_loop {keys} {s : Slice bald_script_name.Name} (k : Nat) {i : Nat}
    (left : s.val.length - i = k) {arena} {shards : NameIndex (σ := σ)} {gs : alloc.vec.Vec (Global (σ := σ))} {out}
    (ran : force_names_loop ⟨s,i⟩ arena shards.maps shards.keyed gs keys = ok out) : Steadies gs.val out.2.2.2.val := by
  induction k generalizing i arena shards gs with
  | zero =>
    have done_ := LoopRounds.noItem s i (List.drop_eq_nil_of_le (by omega))
    rw [force_names_loop,LoopRounds.last (y := (arena,shards.maps,shards.keyed,gs)) (by simp [force_names_loop.body,done_])] at ran
    rw [← same_ ran]; exact .refl _
  | succ k ih =>
    have inside : i < s.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item s i _ _ (List.drop_eq_getElem_cons inside)
    rw [force_names_loop,loop.eq_1] at ran
    simp only [force_names_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := parts ran
    obtain ⟨n,_,body⟩ := parts body
    obtain ⟨⟨a1,gs1,sh1⟩,step,body⟩ := parts body
    simp only [uncurry] at body
    cases same_ body
    exact (forces step).trans (ih (by omega) ran)

private theorem numbers_ {keys} {s : Slice (String × Std.U64)} {dot} (k : Nat) {i : Nat}
    (left : s.val.length - i = k) {arena} {shards : NameIndex (σ := σ)} {gs : alloc.vec.Vec (Global (σ := σ))} {values out}
    (ran : define_numbers_loop ⟨s,i⟩ arena shards gs values keys dot = ok out) : Steadies gs.val out.2.2.2.1.val := by
  induction k generalizing i arena shards gs values with
  | zero =>
    have done_ := LoopRounds.noItem s i (List.drop_eq_nil_of_le (by omega))
    rw [define_numbers_loop,LoopRounds.last (y := (arena,shards.maps,shards.keyed,gs,values)) (by simp [define_numbers_loop.body,done_])] at ran
    rw [← same_ ran]; exact .refl _
  | succ k ih =>
    have inside : i < s.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item s i _ _ (List.drop_eq_getElem_cons inside)
    generalize s.val[i] = x at next
    obtain ⟨name_,value⟩ := x
    rw [define_numbers_loop,loop.eq_1] at ran
    simp only [define_numbers_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := parts ran
    obtain ⟨n1,_,body⟩ := parts body
    obtain ⟨dot,_,body⟩ := parts body
    cases dot with
    | true =>
      simp only [ite_true] at body
      cases same_ body
      exact ih (by omega) ran
    | false =>
      simp only [Bool.false_eq_true,ite_false] at body
      obtain ⟨⟨n2,a1⟩,_,body⟩ := parts body
      simp only [uncurry] at body
      obtain ⟨⟨id,gs1,sh1⟩,step,body⟩ := parts body
      simp only [uncurry] at body
      obtain ⟨sv,_,body⟩ := parts body
      obtain ⟨vs,_,body⟩ := parts body
      obtain ⟨j,_,body⟩ := parts body
      obtain ⟨⟨g,back⟩,get,body⟩ := parts body
      simp only [uncurry] at body
      cases same_ body
      exact ((interns step).trans (written_ get (by rfl) fun _ => by simp [bald_resolve_types.RANK_STRONG])).trans (ih (by omega) ran)

omit [Calls σ] in
private theorem defines {ids : Slice bald_input_types.GlobalId} (k : Nat) {i : Nat} (left : ids.val.length - i = k) {gs gs' : Slice (Global (σ := σ))}
    (ran : define_all_loop ⟨ids,i⟩ gs = ok gs') : Steadies gs.val gs'.val ∧ ∀ j, j ∉ (ids.val.drop i).map number_ → gs'.val[j]? = gs.val[j]? := by
  induction k generalizing i gs with
  | zero =>
    have done_ := LoopRounds.noItem ids i (List.drop_eq_nil_of_le (by omega))
    rw [define_all_loop,LoopRounds.last (y := gs) (by simp [define_all_loop.body,done_])] at ran
    rw [← same_ ran]; exact ⟨.refl _,fun _ _ => rfl⟩
  | succ k ih =>
    have inside : i < ids.val.length := by omega
    obtain ⟨next,_,_⟩ := LoopRounds.item ids i _ _ (List.drop_eq_getElem_cons inside)
    rw [List.drop_eq_getElem_cons inside,List.map_cons]
    generalize ids.val[i] = x at next
    rw [define_all_loop,loop.eq_1] at ran
    simp only [define_all_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := parts ran
    obtain ⟨mid,one,body⟩ := parts body
    cases same_ body
    obtain ⟨rest,others⟩ := ih (by omega) ran
    obtain ⟨j,num,one⟩ := parts one
    obtain ⟨⟨g,back⟩,get,one⟩ := parts one
    simp only [uncurry] at one
    obtain ⟨g1,made,one⟩ := parts one
    cases same_ one
    have eq : j.val = number_ x := by
      simp only [bald_input_types.GlobalId.index] at num
      rw [← same_ num]; simp [number_]
    simp only [define_by_linker,bald_resolve_types.RANK_STRONG] at made
    have made := (same_ made).symm
    by_cases inside : j.val < gs.val.length
    · obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec gs j inside)
      cases same_ (get.symm.trans run)
      refine ⟨.trans (by simpa using Steadies.set (List.getElem?_eq_getElem inside) (g' := g1) (by rw [made]) fun _ => by rw [made]; simp) rest,fun m out => ?_⟩
      simp only [List.mem_cons,not_or] at out
      rw [others m out.2]
      simp [List.getElem?_set_ne (show j.val ≠ m from fun e => out.1 (e.symm.trans eq))]
    · simp [Slice.index_mut_usize,Slice.index_usize,inside] at get

/-- **All steps but the one for undefined names keep each visibility**, and the definitions, too. -/
theorem settled_steady {O : Type} {inst : order.Others (σ := σ) O} (idle : Idle inst) {plan : order.Plan} {arena shards values s r keys}
    {gs : alloc.vec.Vec (Global (σ := σ))} (ran : order.settle inst arena shards gs values keys plan s = ok r) :
    ∃ s sh before v out, inst.bind s sh before v = ok out ∧ Steadies gs.val before.val ∧ Steadies out.2.1.val r.2.2.1.val ∧
      -- The last step defines only names that had a definition before.
      ∀ (i : Nat) g, before.val[i]? = some g → g.rank = 0#u8 → r.2.2.1.val[i]? = out.2.1.val[i]? := by
  unfold order.settle at ran
  obtain ⟨⟨ids,sh1,gs1,s1⟩,take,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨a2,sh2,gs2,s2,v2⟩,before,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨a3,gs3,sh3,v3⟩,defsym,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨a4,sh4,gs4,s4,v4⟩,between,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨a5,gs5,sh5⟩,forced_,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨a6,sh6,gs6,s6,v6⟩,behind,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh7,gs7,s7,v7⟩,bind_,ran⟩ := parts ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh8,gs8,s8,v8⟩,alias_,ran⟩ := parts ran
  simp only [uncurry,alloc.vec.Vec.deref_mut,lift,bind_ok] at ran
  obtain ⟨gs9,last,ran⟩ := parts ran
  rw [← same_ ran]
  obtain ⟨e,f⟩ := idle.numbers before; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.forced between; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.after behind; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.aliases alias_; simp only at e f; subst e f
  have one : Steadies gs.val gs2.val ∧ ∀ id ∈ ids.val, ∃ g, gs2.val[number_ id]? = some g ∧ g.rank ≠ 0#u8 := by
    unfold order.take_bounds at take
    split at take
    · obtain ⟨⟨x,y,z⟩,first,take⟩ := parts take
      simp only [uncurry] at take
      obtain ⟨⟨sh,g3,s3,i3⟩,other,take⟩ := parts take
      simp only [uncurry] at take
      cases same_ take
      obtain ⟨e,_,f⟩ := idle.target other
      simp only at e f; subst e f
      obtain ⟨⟨i1,g1,h1⟩,b1,first⟩ := parts first
      simp only [uncurry] at first
      obtain ⟨_,p1,first⟩ := parts first
      obtain ⟨⟨i2,g2,h2⟩,b2,first⟩ := parts first
      simp only [uncurry] at first
      obtain ⟨_,p2,first⟩ := parts first
      obtain ⟨⟨i3,g3,h3⟩,b3,first⟩ := parts first
      simp only [uncurry] at first
      obtain ⟨_,p3,first⟩ := parts first
      cases same_ first
      refine ⟨((bounds_ b1).trans (bounds_ b2)).trans (bounds_ b3),fun id mem => ?_⟩
      rw [pushed_ p3,pushed_ p2,pushed_ p1] at mem
      simp only [alloc.vec.Vec.new,List.mem_append,List.mem_singleton] at mem
      have later {a b : List (Global (σ := σ))} {j : Nat} (s : Steadies a b) (h : ∃ g : Global (σ := σ), a[j]? = some g ∧ g.rank ≠ 0#u8) : ∃ g : Global (σ := σ), b[j]? = some g ∧ g.rank ≠ 0#u8 := by
        obtain ⟨g,at_,no⟩ := h
        obtain ⟨g',at',_,k⟩ := s _ g at_
        exact ⟨g',at',k no⟩
      rcases mem with ((mem | rfl) | rfl) | rfl
      · simp at mem
      · exact later (bounds_ b3) (later (bounds_ b2) (bound_strong b1))
      · exact later (bounds_ b3) (bound_strong b2)
      · exact bound_strong b3
    · cases same_ take; exact ⟨.refl _,by simp [alloc.vec.Vec.new]⟩
  have two : Steadies gs2.val gs4.val := by
    obtain ⟨it,start_,defsym⟩ := parts defsym
    simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start_
    subst start_
    obtain ⟨⟨a,v,o,g,vs⟩,walk_,defsym⟩ := parts defsym
    simp only [uncurry] at defsym
    cases same_ defsym
    exact numbers_ _ rfl walk_
  have three : Steadies gs4.val gs6.val := by
    obtain ⟨it,start_,forced_⟩ := parts forced_
    simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter] at start_
    subst start_
    obtain ⟨⟨a,v,o,g⟩,walk_,forced_⟩ := parts forced_
    simp only [uncurry] at forced_
    cases same_ forced_
    exact forced_loop _ rfl walk_
  obtain ⟨it,start_,last⟩ := parts last
  cases same_ start_
  obtain ⟨steady,others⟩ := defines _ rfl last
  refine ⟨_,_,_,_,_,bind_,(one.1.trans two).trans three,steady,fun i g at_ zero => others i fun mem => ?_⟩
  rw [List.drop_zero] at mem
  obtain ⟨id,mid,rfl⟩ := List.mem_map.mp mem
  obtain ⟨g1,a1,no⟩ := one.2 id (by simpa [alloc.vec.Vec.deref] using mid)
  obtain ⟨g2,a2,_,k⟩ := (two.trans three) _ g1 a1
  rw [at_] at a2; cases a2
  exact k no zero

/-- **So a name that has a definition in the end has the visibility that the walk gave it**, whether an object, `--defsym` or one of GNU ld's bounds defines it. The step for undefined names
has to leave the ranks alone, and the visibility of the names with a definition. -/
theorem settled_visible {O : Type} {inst : order.Others (σ := σ) O} (idle : Idle inst)
    (leaves : ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → ∀ (i : Nat) g, gs.val[i]? = some g → ∃ g', r.2.1.val[i]? = some g' ∧ g'.rank = g.rank ∧ (g.rank ≠ 0#u8 → g'.visibility = g.visibility))
    {plan : order.Plan} {arena shards values s r keys} {gs : alloc.vec.Vec (Global (σ := σ))} (ran : order.settle inst arena shards gs values keys plan s = ok r)
    {i : Nat} {g g' : Global (σ := σ)} (was : gs.val[i]? = some g) (now : r.2.2.1.val[i]? = some g') (defined : g'.rank ≠ 0#u8) : g'.visibility = g.visibility := by
  obtain ⟨_,_,_,_,_,bind_,first,last,open_⟩ := settled_steady idle ran
  obtain ⟨g1,at1,v1,_⟩ := first i g was
  obtain ⟨g2,at2,k2,v2⟩ := leaves bind_ i g1 at1
  obtain ⟨g3,at3,v3,_⟩ := last i g2 at2
  cases now.symm.trans at3
  by_cases zero : g1.rank = 0#u8
  · have := open_ i g1 at1 zero
    rw [now,at2] at this; cases this
    exact absurd (k2.trans zero) defined
  · exact v3.trans ((v2 zero).trans v1)

#print axioms settled_steady
#print axioms settled_visible
end bald_resolve_assign
