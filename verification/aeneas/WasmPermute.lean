import WasmGroups

/-! Putting the objects in another order (`bald_wasm_resolution::reorder`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve bald_wasm_archive_resolve.bald_wasm_resolution ParseRun
namespace WasmPermute
open WasmWinner (index_slice index_mut_vec index_vec)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A layout names each object once, and it names nothing else. -/
structure Layout (layout : List Std.Usize) (n : Nat) : Prop where
  length : layout.length = n
  once : (layout.map (·.val)).Nodup
  within : ∀ s ∈ layout, s.val < n

theorem Layout.same {l : List Std.Usize} {n i j : Nat} {s t : Std.Usize} (h : Layout l n) (hi : l[i]? = some s) (hj : l[j]? = some t)
    (e : s.val = t.val) : i = j := by
  have hi' : (l.map (·.val))[i]? = some s.val := by simp [hi]
  have hj' : (l.map (·.val))[j]? = some s.val := by simp [hj,e]
  exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp hi').1 h.once).mp (hi'.trans hj'.symm)

/-- Each object has a place. -/
theorem Layout.all {l : List Std.Usize} {n i : Nat} (h : Layout l n) (lt : i < n) : ∃ (p : Nat) (s : Std.Usize), l[p]? = some s ∧ s.val = i := by
  have sub : (l.map (·.val)) ⊆ List.range n := by
    intro x m
    obtain ⟨s,there,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (h.within s there)
  have perm := (h.once.subperm sub).perm_of_length_le (by simp [h.length])
  obtain ⟨s,m,e⟩ := List.mem_map.mp (perm.mem_iff.mpr (List.mem_range.mpr lt))
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp m
  exact ⟨p,s,hp,e⟩

theorem next_enum {T : Type} {s : Slice T} {k : Nat} {c : Std.Usize} {o e'}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) ⟨⟨s,k⟩,c⟩ = ok (o,e')) (c_ : c.val = k) :
    (o = none ∧ s.val.length ≤ k) ∨ ∃ x c', s.val[k]? = some x ∧ o = some (c,x) ∧ e' = ⟨⟨s,k+1⟩,c'⟩ ∧ c'.val = k+1 := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨o1,it⟩,next,run⟩ := bind_ok.mp run
  obtain ⟨sl,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at sl none_ some_ run
  cases o1 with
  | none =>
    have := same run
    simp only [Prod.mk.injEq] at this
    exact .inl ⟨this.1.symm,(none_ rfl).1⟩
  | some x =>
    obtain ⟨at_,i_⟩ := some_ x rfl
    obtain ⟨n,add,run⟩ := bind_ok.mp run
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    obtain ⟨s',i'⟩ := it
    simp only at sl i_
    subst sl i_
    exact .inr ⟨x,n,at_,rfl,rfl,by rw [plus add,c_]; rfl⟩

theorem swapped {T : Type} {s t : Slice T} {a b : Std.Usize} (run : core.slice.Slice.swap s a b = ok t) :
    ∃ x y, s.val[a.val]? = some x ∧ s.val[b.val]? = some y ∧ t.val = (s.val.set a.val y).set b.val x := by
  unfold core.slice.Slice.swap at run
  obtain ⟨x,hx,run⟩ := bind_ok.mp run
  obtain ⟨y,hy,run⟩ := bind_ok.mp run
  obtain ⟨u,put,run⟩ := bind_ok.mp run
  have set_ : ∀ {s t : Slice T} {i : Std.Usize} {x}, Slice.update s i x = ok t → t.val = s.val.set i.val x := by
    intro s t i x h
    unfold Slice.update at h
    split at h
    · simp at h
    · rw [← same h]; simp
  exact ⟨x,y,index_slice hx,index_slice hy,by rw [set_ run,set_ put]⟩

theorem next_range {it it' : core.ops.range.Range Std.Usize} {o} (run : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (o,it')) :
    it'.end = it.end ∧ (o = some it.start ∧ it.start.val < it.end.val ∧ it'.start.val = it.start.val+1 ∨ o = none ∧ it.end.val ≤ it.start.val) := by
  by_cases lt : it.start.val < it.end.val
  · obtain ⟨⟨a,b⟩,run',rfl,v,e⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec it lt)
    cases same (run'.symm.trans run)
    exact ⟨e,.inl ⟨rfl,lt,v⟩⟩
  · have : core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none,it) := by
      simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdUsize.lt,lt]
    cases same (this.symm.trans run)
    exact ⟨rfl,.inr ⟨rfl,by omega⟩⟩

/-! ## Following a cycle -/

/-- The state of one slice: what is done has its new element, and the element of `start` is at `index` in the meantime. -/
def Half {T : Type} (layout : List Std.Usize) (start index : Nat) (done_ : List Bool) (old now : List T) : Prop :=
  now.length = old.length ∧ now[index]? = old[start]? ∧ (∀ (i : Nat) (s : Std.Usize), done_[i]? = some true → layout[i]? = some s → now[i]? = old[s.val]?) ∧
    ∀ i : Nat, done_[i]? ≠ some true → i ≠ index → now[i]? = old[i]?

/-- What is done came from something that is done, except the start of the cycle. -/
structure Walk (layout : List Std.Usize) (start index : Nat) (done_ : List Bool) : Prop where
  fresh : done_[index]? ≠ some true
  from_ : ∀ i : Nat, done_[i]? = some true → i = start ∨ ∃ (p : Nat) (s : Std.Usize), done_[p]? = some true ∧ layout[p]? = some s ∧ s.val = i
  began : index = start ∨ done_[start]? = some true
  here : index = start ∨ ∃ (p : Nat) (s : Std.Usize), done_[p]? = some true ∧ layout[p]? = some s ∧ s.val = index

/-- Between the cycles. -/
structure Rest {A B : Type} (layout : List Std.Usize) (a : List A) (b : List B) (done_ : List Bool) (a' : List A) (b' : List B) : Prop where
  length : done_.length = layout.length
  from_ : ∀ i : Nat, done_[i]? = some true → ∃ (p : Nat) (s : Std.Usize), done_[p]? = some true ∧ layout[p]? = some s ∧ s.val = i
  first : a'.length = a.length ∧ (∀ (i : Nat) (s : Std.Usize), done_[i]? = some true → layout[i]? = some s → a'[i]? = a[s.val]?) ∧ ∀ i : Nat, done_[i]? ≠ some true → a'[i]? = a[i]?
  second : b'.length = b.length ∧ (∀ (i : Nat) (s : Std.Usize), done_[i]? = some true → layout[i]? = some s → b'[i]? = b[s.val]?) ∧ ∀ i : Nat, done_[i]? ≠ some true → b'[i]? = b[i]?

theorem set_done {d : List Bool} {k i : Nat} (lt : k < d.length) : (d.set k true)[i]? = some true ↔ i = k ∨ d[i]? = some true := by
  rw [List.getElem?_set]
  by_cases e : k = i
  · subst e; simp [lt]
  · simp [e,Ne.symm e]

theorem Half.close {T : Type} {layout : List Std.Usize} {start index : Nat} {d : List Bool} {old now : List T} (h : Half layout start index d old now)
    (lt : index < d.length) {s : Std.Usize} (hs : layout[index]? = some s) (e : s.val = start) :
    now.length = old.length ∧ (∀ (i : Nat) (s : Std.Usize), (d.set index true)[i]? = some true → layout[i]? = some s → now[i]? = old[s.val]?) ∧
      ∀ i : Nat, (d.set index true)[i]? ≠ some true → now[i]? = old[i]? := by
  obtain ⟨a,b,c,f⟩ := h
  refine ⟨a,fun i t hi ht => ?_,fun i hi => ?_⟩
  · rcases (set_done lt).mp hi with rfl | hi
    · rw [hs] at ht; cases ht; rw [e]; exact b
    · exact c i t hi ht
  · rw [ne_eq,set_done lt,not_or] at hi
    exact f i hi.2 hi.1

theorem Half.step {T : Type} {layout : List Std.Usize} {start index : Nat} {d : List Bool} {old now new : List T} (h : Half layout start index d old now)
    (lt : index < d.length) {s : Std.Usize} (hs : layout[index]? = some s) (ne : s.val ≠ index) (fresh : d[s.val]? ≠ some true) {x y : T}
    (hx : now[index]? = some x) (hy : now[s.val]? = some y) (new_ : new = (now.set index y).set s.val x) (off : d[index]? ≠ some true) :
    Half layout start s.val (d.set index true) old new := by
  obtain ⟨a,b,c,f⟩ := h
  have l1 := (List.getElem?_eq_some_iff.mp hx).1
  have l2 := (List.getElem?_eq_some_iff.mp hy).1
  subst new_
  refine ⟨by simp [a],?_,fun i t hi ht => ?_,fun i hi ni => ?_⟩
  · rw [List.getElem?_set,ite_eq_left rfl,ite_eq_left (by simpa using l2),← hx]; exact b
  · rcases (set_done lt).mp hi with rfl | hi
    · rw [hs] at ht; cases ht
      rw [List.getElem?_set,ite_eq_right ne,List.getElem?_set,ite_eq_left rfl,ite_eq_left l1,← hy]
      exact f _ fresh ne
    · rw [List.getElem?_set,ite_eq_right (by rintro rfl; exact fresh hi),List.getElem?_set,ite_eq_right (by rintro rfl; exact off hi)]
      exact c i t hi ht
  · rw [ne_eq,set_done lt,not_or] at hi
    rw [List.getElem?_set,ite_eq_right (Ne.symm ni),List.getElem?_set,ite_eq_right (Ne.symm hi.1)]
    exact f i hi.2 hi.1

variable {A B : Type}

theorem cycle_exact {layout : Slice Std.Usize} {n : Nat} {a a1 a' : Slice A} {b b1 b' : Slice B} {d d' : alloc.vec.Vec Bool} {start : Std.Usize}
    (lay : Layout layout.val n) (run : reorder.permute_loop0_loop0 a1 b1 layout d start start = ok (a',b',d')) (before : Rest layout.val a.val b.val d.val a1.val b1.val) :
    Rest layout.val a.val b.val d'.val a'.val b'.val ∧ d'.val[start.val]? = some true ∧ ∀ i : Nat, d.val[i]? = some true → d'.val[i]? = some true := by
  unfold reorder.permute_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun x => (x = (a1,b1,d,start) ∨ x.2.2.1.val.length = layout.val.length ∧ Walk layout.val start.val x.2.2.2.val x.2.2.1.val ∧
      Half layout.val start.val x.2.2.2.val x.2.2.1.val a.val x.1.val ∧ Half layout.val start.val x.2.2.2.val x.2.2.1.val b.val x.2.1.val) ∧
        ∀ i : Nat, d.val[i]? = some true → x.2.2.1.val[i]? = some true)
    (post := fun x => Rest layout.val a.val b.val x.2.2.val x.1.val x.2.1.val ∧ x.2.2.val[start.val]? = some true ∧ ∀ i : Nat, d.val[i]? = some true → x.2.2.val[i]? = some true)
    ?_ ⟨.inl rfl,fun _ h => h⟩ run
  rintro ⟨u,v,e,index⟩ r ⟨state,grow⟩ one
  simp only at grow one
  unfold reorder.permute_loop0_loop0.body at one
  obtain ⟨c,at_,one⟩ := bind_ok.mp one
  have at_ := index_vec at_
  rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
  · cases same one
    rw [on] at at_
    rcases state with state | ⟨_,walk,_⟩
    · simp only [Prod.mk.injEq] at state
      obtain ⟨rfl,rfl,rfl,rfl⟩ := state
      exact ⟨before,at_,fun _ h => h⟩
    · exact absurd at_ walk.fresh
  · have off' : e.val[index.val]? ≠ some true := by rw [at_]; simpa using off
    -- At first nothing of the cycle is done.
    obtain ⟨len,walk,h1,h2⟩ : e.val.length = layout.val.length ∧ Walk layout.val start.val index.val e.val ∧
        Half layout.val start.val index.val e.val a.val u.val ∧ Half layout.val start.val index.val e.val b.val v.val := by
      rcases state with state | state
      · simp only [Prod.mk.injEq] at state
        obtain ⟨rfl,rfl,rfl,rfl⟩ := state
        exact ⟨before.length,⟨off',fun i hi => .inr (before.from_ i hi),.inl rfl,.inl rfl⟩,
          ⟨before.first.1,before.first.2.2 _ off',before.first.2.1,fun i hi _ => before.first.2.2 i hi⟩,
          ⟨before.second.1,before.second.2.2 _ off',before.second.2.1,fun i hi _ => before.second.2.2 i hi⟩⟩
      · exact state
    have lt : index.val < e.val.length := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨⟨_,back⟩,got,one⟩ := bind_ok.mp one
    obtain ⟨_,put⟩ := index_mut_vec got
    obtain ⟨s,hs,one⟩ := bind_ok.mp one
    have hs := index_slice hs
    have more : ∀ i : Nat, d.val[i]? = some true → (back true).val[i]? = some true := fun i hi => by rw [put]; exact (set_done lt).mpr (.inr (grow i hi))
    rcases tested one with ⟨closed,one⟩ | ⟨open_,one⟩
    · cases same one
      have closed : s.val = start.val := by rw [closed]
      simp only
      have from_ : ∀ i : Nat, (e.val.set index.val true)[i]? = some true → ∃ (p : Nat) (t : Std.Usize), (e.val.set index.val true)[p]? = some true ∧ layout.val[p]? = some t ∧ t.val = i := by
        intro i hi
        have start_ : i = start.val → ∃ (p : Nat) (t : Std.Usize), (e.val.set index.val true)[p]? = some true ∧ layout.val[p]? = some t ∧ t.val = i :=
          fun c => ⟨_,s,(set_done lt).mpr (.inl rfl),hs,closed.trans c.symm⟩
        rcases (set_done lt).mp hi with rfl | hi
        · rcases walk.here with c | ⟨p,t,q,w⟩
          · exact start_ c
          · exact ⟨p,t,(set_done lt).mpr (.inr q),w⟩
        · rcases walk.from_ i hi with c | ⟨p,t,q,w⟩
          · exact start_ c
          · exact ⟨p,t,(set_done lt).mpr (.inr q),w⟩
      refine ⟨⟨by rw [put]; simpa using len,by rw [put]; exact from_,by rw [put]; exact h1.close lt hs closed,by rw [put]; exact h2.close lt hs closed⟩,?_,more⟩
      rw [put]
      -- The start came first.
      exact (set_done lt).mpr (walk.began.imp Eq.symm fun c => c)
    · obtain ⟨u',s1,one⟩ := bind_ok.mp one
      obtain ⟨v',s2,one⟩ := bind_ok.mp one
      cases same one
      have open_ : s.val ≠ start.val := fun c => open_ (UScalar.eq_of_val_eq c)
      have fresh : e.val[s.val]? ≠ some true := by
        intro c
        rcases walk.from_ _ c with c | ⟨p,t,q,w,z⟩
        · exact open_ c
        · cases lay.same w hs z; exact off' q
      have ne : s.val ≠ index.val := by
        intro c
        rcases walk.here with h | ⟨p,t,q,w,z⟩
        · exact open_ (c.trans h)
        · cases lay.same w hs (z.trans c.symm); exact off' q
      obtain ⟨x1,y1,p1,q1,r1⟩ := swapped s1
      obtain ⟨x2,y2,p2,q2,r2⟩ := swapped s2
      refine ⟨.inr ⟨by simp only; rw [put]; simpa using len,?_,?_,?_⟩,more⟩
      · simp only; rw [put]
        refine ⟨?_,fun i hi => ?_,.inr ((set_done lt).mpr (walk.began.imp Eq.symm fun c => c)),.inr ⟨_,s,(set_done lt).mpr (.inl rfl),hs,rfl⟩⟩
        · rw [ne_eq,set_done lt,not_or]; exact ⟨ne,fresh⟩
        · rcases (set_done lt).mp hi with rfl | hi
          · exact walk.here.imp (fun c => c) fun ⟨p,t,q,w⟩ => ⟨p,t,(set_done lt).mpr (.inr q),w⟩
          · exact (walk.from_ i hi).imp (fun c => c) fun ⟨p,t,q,w⟩ => ⟨p,t,(set_done lt).mpr (.inr q),w⟩
      · simp only; rw [put]; exact h1.step lt hs ne fresh p1 q1 r1 off'
      · simp only; rw [put]; exact h2.step lt hs ne fresh p2 q2 r2 off'

/-- **Both slices end up in the order of the layout.** -/
theorem permute_exact {layout : Slice Std.Usize} {a a' : Slice A} {b b' : Slice B} (run : reorder.permute a b layout = ok (a',b'))
    (lay : Layout layout.val a.val.length) :
    a'.val.length = a.val.length ∧ b'.val.length = b.val.length ∧
      ∀ (p : Nat) (s : Std.Usize), layout.val[p]? = some s → a'.val[p]? = a.val[s.val]? ∧ b'.val[p]? = b.val[s.val]? := by
  unfold reorder.permute at run
  obtain ⟨d,fill,run⟩ := bind_ok.mp run
  have fill : d.val = List.replicate layout.val.length false := by
    have := alloc.vec.from_elem_global_spec core.clone.CloneBool false (Slice.len layout) (by simp)
    rw [fill] at this
    simpa using (by simpa using this : _ ∧ _).1
  unfold reorder.permute_loop0 at run
  have none_ : ∀ i : Nat, d.val[i]? ≠ some true := by intro i; rw [fill,List.getElem?_replicate]; split <;> simp
  refine PartialLoop.returns (inv := fun x => x.1.end.val = layout.val.length ∧ Rest layout.val a.val b.val x.2.2.2.val x.2.1.val x.2.2.1.val ∧
      ∀ i < x.1.start.val, x.2.2.2.val[i]? = some true)
    (post := fun x => x.1.val.length = a.val.length ∧ x.2.val.length = b.val.length ∧
      ∀ (p : Nat) (s : Std.Usize), layout.val[p]? = some s → x.1.val[p]? = a.val[s.val]? ∧ x.2.val[p]? = b.val[s.val]?)
    ?_ ⟨by simp,⟨by simp [fill],fun i h => absurd h (none_ i),⟨rfl,fun i _ h => absurd h (none_ i),fun _ _ => rfl⟩,
      ⟨rfl,fun i _ h => absurd h (none_ i),fun _ _ => rfl⟩⟩,by simp⟩ run
  rintro ⟨it,u,v,e⟩ r ⟨end_,rest,all⟩ one
  simp only at end_ rest all one
  unfold reorder.permute_loop0.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨ends,steps⟩ := next_range next
  rcases steps with ⟨rfl,lt,step⟩ | ⟨rfl,ge⟩
  · obtain ⟨⟨u',v',e'⟩,cycle,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨rest',began,grow⟩ := cycle_exact lay cycle rest
    refine ⟨by simp only; rw [ends]; exact end_,rest',fun i li => ?_⟩
    simp only at li
    rw [step] at li
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ li) with l | rfl
    · exact grow i (all i l)
    · exact began
  · cases same one
    refine ⟨rest.first.1,rest.second.1,fun p s hs => ?_⟩
    have := all p (by have := (List.getElem?_eq_some_iff.mp hs).1; omega)
    exact ⟨rest.first.2.1 p s this hs,rest.second.2.1 p s this hs⟩

/-- **Where each object is afterwards.** -/
theorem positions_exact {layout : Slice Std.Usize} {n : Nat} {v} (run : reorder.positions layout = ok v) (lay : Layout layout.val n) :
    v.val.length = n ∧ ∀ (p : Nat) (s : Std.Usize), layout.val[p]? = some s → ∃ q : Std.Usize, v.val[s.val]? = some q ∧ q.val = p := by
  unfold reorder.positions at run
  obtain ⟨d,fill,run⟩ := bind_ok.mp run
  have fill : d.val.length = layout.val.length := by
    have := alloc.vec.from_elem_global_spec core.clone.CloneUsize 0#usize (Slice.len layout) (by simp)
    rw [fill] at this
    simpa using (by simpa using this : _ ∧ _).2
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  unfold reorder.positions_loop at run
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1.iter = ⟨layout,k⟩ ∧ x.1.count.val = k ∧ x.2.val.length = layout.val.length ∧
      ∀ (p : Nat) (s : Std.Usize), p < k → layout.val[p]? = some s → ∃ q : Std.Usize, x.2.val[s.val]? = some q ∧ q.val = p)
    (post := fun v => v.val.length = n ∧ ∀ (p : Nat) (s : Std.Usize), layout.val[p]? = some s → ∃ q : Std.Usize, v.val[s.val]? = some q ∧ q.val = p)
    ?_ ⟨0,rfl,rfl,fill,by simp⟩ run
  rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,len,all⟩ one
  simp only at c_ len all one
  unfold reorder.positions_loop.body at one
  obtain ⟨⟨o,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨x,c',at_,rfl,rfl,c2⟩
  · cases same one
    exact ⟨len.trans lay.length,fun p s hs => all p s (by have := (List.getElem?_eq_some_iff.mp hs).1; omega) hs⟩
  · simp only at one
    obtain ⟨⟨_,back⟩,got,one⟩ := bind_ok.mp one
    cases same one
    obtain ⟨here,put⟩ := index_mut_vec got
    refine ⟨k+1,rfl,c2,by rw [put]; simpa using len,fun p s lp hs => ?_⟩
    simp only
    rw [put,List.getElem?_set]
    by_cases e : x.val = s.val
    · cases lay.same at_ hs e
      rw [ite_eq_left e,ite_eq_left (List.getElem?_eq_some_iff.mp here).1]
      exact ⟨c,rfl,c_⟩
    · rw [ite_eq_right e]
      refine all p s ?_ hs
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lp) with l | rfl
      · exact l
      · rw [at_] at hs; cases hs; exact absurd rfl e

#print axioms permute_exact
#print axioms positions_exact
end WasmPermute
