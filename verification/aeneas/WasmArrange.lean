import WasmSteps

/-! The objects in the order in which wasm-ld lists them (`bald_wasm_archive_rounds::arrange`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_archive_rounds ParseRun
open WasmChosen (Spelled Stands Read Rows)
open WasmGroups (Sets Settled Same Has)
open WasmReplay (Setting)
open WasmWinner (Each Row winnerOf)
open WasmReorder (Call symsOf callsOf plain)
open WasmRounds (Object Handed)
open WasmSteps (Kept deref_val asserted)
namespace WasmArrange
set_option linter.unusedSectionVars false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]

theorem slice_val {α : Type} (v : alloc.vec.Vec α) : v.slice.val = v.val := by simp [alloc.vec.Vec.val]

theorem sorted_exact {s : Slice Std.Usize} {b : Bool} (run : arrange.sorted s = ok b) : b = true ↔ (s.val.map (·.val)).Pairwise (· ≤ ·) := by
  unfold arrange.sorted at run
  obtain ⟨it,into_,run⟩ := bind_ok.mp run
  have : it = ⟨s,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
  subst this
  unfold arrange.sorted_loop at run
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter Std.Usize × Std.Usize => x.1.slice = s ∧ ((s.val.take x.1.i).map (·.val)).Pairwise (· ≤ ·) ∧
      (∀ y ∈ (s.val.take x.1.i).map (·.val), y ≤ x.2.val) ∧ (x.2.val = 0 ∨ x.2.val ∈ (s.val.take x.1.i).map (·.val)))
    (post := fun b => b = true ↔ (s.val.map (·.val)).Pairwise (· ≤ ·)) ?_ ⟨rfl,by simp,by simp,.inl rfl⟩ run
  rintro ⟨it,last⟩ r ⟨rfl,up,most,mine⟩ one
  simp only at up most mine one
  unfold arrange.sorted_loop.body at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨slice_,none_,some_⟩ := PartialLoop.next_element _ next
  simp only at slice_ none_ some_
  cases o with
  | none =>
    cases same one
    rw [List.take_of_length_le (none_ rfl).1] at up
    simpa using up
  | some i =>
    obtain ⟨at_,step_⟩ := some_ i rfl
    have so : ((it.slice.val.take it'.i).map (·.val)) = (it.slice.val.take it.i).map (·.val) ++ [i.val] := by
      rw [step_,List.take_add_one,at_]; simp
    rcases tested one with ⟨low,one⟩ | ⟨high,one⟩
    · cases same one
      have low : i.val < last.val := by simpa using low
      simp only [Bool.false_eq_true,false_iff]
      intro all
      have all := all.sublist ((List.take_sublist it'.i _).map _)
      rw [so,List.pairwise_append] at all
      have := all.2.2 last.val (mine.resolve_left (by omega)) i.val (List.mem_singleton_self _)
      omega
    · cases same one
      have high : last.val ≤ i.val := by simpa using high
      refine ⟨slice_,?_,?_,.inr (by simp only [so]; simp)⟩
      · simp only [so]
        rw [List.pairwise_append]
        exact ⟨up,by simp,fun a ha b hb => by rw [List.mem_singleton.mp hb]; exact Nat.le_trans (most a ha) high⟩
      · simp only [so]
        intro y my
        rcases List.mem_append.mp my with m | m
        · exact Nat.le_trans (most y m) high
        · rw [List.mem_singleton.mp m]

/-- Only one order of all numbers goes up. -/
theorem in_place {l : List Nat} {n : Nat} (perm : l.Perm (List.range n)) (up : l.Pairwise (· ≤ ·)) : l = List.range n :=
  perm.eq_of_pairwise (fun _ _ _ _ a b => Nat.le_antisymm a b) up (List.pairwise_le_range)

/-- An object after its groups were decided on, with what was decided left open. -/
def Decided (o0 o1 : Object) : Prop :=
  Same o0 o1 ∧ (∀ p : WasmGroups.Place, p.1 ≠ .Custom → (WasmGroups.lostOf o0 p).isSome = true → (WasmGroups.lostOf o1 p).isSome = true) ∧ WasmGroups.Alone o0 o1 ∧
    ∃ f : Str → Bool, o1.comdats.val = o0.comdats.val.map fun c => {c with discarded := f c.«name»}

theorem Decided.trans {a b c : Object} (h : Decided a b) (k : Decided b c) : Decided a c := by
  obtain ⟨s1,t1,l1,f,f1⟩ := h
  obtain ⟨s2,t2,l2,g,g1⟩ := k
  refine ⟨by unfold Same at *; rw [s2,s1],fun p np x => t2 p np (t1 p np x),fun p np no => ?_,g,by rw [g1,f1,List.map_map]; rfl⟩
  rw [l2 p np ?_,l1 p np no]
  intro c mc
  rw [f1] at mc
  obtain ⟨d,md,rfl⟩ := List.mem_map.mp mc
  rw [s1.members]
  exact no d md

theorem Decided.tidy {o0 o1 : Object} (h : Decided o0 o1) (tidy : WasmGroups.Tidy o0) : WasmGroups.Tidy o1 := by
  obtain ⟨s,_,_,f,f1⟩ := h
  have members_ : ∀ c b, WasmGroups.members o1 {c with discarded := b} = WasmGroups.members o0 c := fun c b => by rw [s.members]; rfl
  have imports : o1.imports = o0.imports ∧ o1.globals = o0.globals ∧ o1.tag_imports = o0.tag_imports := by
    unfold Same at s; rw [s]; exact ⟨rfl,rfl,rfl⟩
  refine ⟨?_,?_,?_,by rw [show o1.rejected_comdats = o0.rejected_comdats by unfold Same at s; rw [s]]; exact tidy.unrejected⟩
  · rw [f1,List.pairwise_map]; exact tidy.names
  · rw [f1,List.pairwise_map]
    refine tidy.once.imp fun h => ?_
    simp only [members_]; exact h
  · intro c m e me
    rw [f1] at m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    rw [imports.1,imports.2.1,imports.2.2]
    exact tidy.after d md e me

/-- What the objects had before doesn't matter when Bald decides again. -/
theorem again {active : List Bool} {os0 os1 os2 : List Object} {order : List Nat} (size : os1.length = os0.length)
    (before : ∀ (i : Nat) o1, active[i]? = some true → os1[i]? = some o1 → ∃ o0, os0[i]? = some o0 ∧ Decided o0 o1) (h : Settled active os1 os2 order) : Settled active os0 os2 order := by
  refine ⟨h.length.trans size,fun {k i o'} hk on ho => ?_⟩
  obtain ⟨o1,h1,same_,marked,there,alone,f,f1,which⟩ := h.object hk on ho
  obtain ⟨o0,h0,d⟩ := before i o1 on h1
  obtain ⟨s,t,l,g,g1⟩ := d.trans ⟨same_,there,alone,f,f1⟩
  refine ⟨o0,h0,s,marked,t,l,f,?_,fun c mc => ?_⟩
  · obtain ⟨_,_,_,e,e1⟩ := d
    rw [f1,e1,List.map_map]; rfl
  · obtain ⟨_,_,_,e,e1⟩ := d
    have := which {c with discarded := e c.«name»} (by rw [e1]; exact List.mem_map_of_mem mc)
    rw [this]
    refine exists_congr fun k' => and_congr_right fun _ => exists_congr fun j => and_congr_right fun _ => ?_
    unfold Has
    refine and_congr_right fun on' => ?_
    constructor
    · rintro ⟨x,hx,y,my,ny⟩
      obtain ⟨x0,hx0,_,_,_,u,u1⟩ := before j x on' hx
      rw [u1] at my
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp my
      exact ⟨x0,hx0,z,mz,ny⟩
    · rintro ⟨x0,hx0,z,mz,ny⟩
      have lt := (List.getElem?_eq_some_iff.mp hx0).1
      obtain ⟨x0',hx0',_,_,_,u,u1⟩ := before j _ on' (List.getElem?_eq_getElem (by omega))
      rw [hx0] at hx0'; cases hx0'
      exact ⟨_,List.getElem?_eq_getElem (by omega),{z with discarded := u z.«name»},by rw [u1]; exact List.mem_map_of_mem mz,ny⟩

/-- Without a second definition of any name, the table has a name at most once. -/
theorem alone {os : Slice Object} {calls : List Call} {w w' : Nat → Option Row} (h : Each (WasmMeet.Entered True os) w calls w') :
    ∀ id, (w id ≠ none → WasmWinner.definers os calls id = []) ∧ (WasmWinner.definers os calls id).length ≤ 1 := by
  induction h with
  | nil => intro id; exact ⟨fun _ => rfl,Nat.zero_le _⟩
  | @cons w w1 w2 c l one _ ih =>
    classical
    intro id
    have ih := ih id
    have step : WasmWinner.definers os (c::l) id = if c.1 = id ∧ WasmWinner.Counts os c.2 then c.2 :: WasmWinner.definers os l id else WasmWinner.definers os l id := by
      unfold WasmWinner.definers
      rw [List.filter_cons]
      split <;> rename_i h <;> simp only [decide_eq_true_eq] at h
      · rw [ite_eq_left h]; rfl
      · rw [ite_eq_right h]
    rw [step]
    obtain ⟨⟨counts,rfl⟩ | ⟨no,rfl⟩,clean⟩ := one
    · have empty_ := clean trivial counts
      by_cases e : c.1 = id
      · subst e
        rw [ite_eq_left ⟨rfl,counts⟩,ih.1 (by unfold WasmWinner.learn; rw [ite_eq_left rfl,empty_]; simp)]
        exact ⟨fun h => absurd empty_ h,Nat.le_refl _⟩
      · rw [ite_eq_right (fun h => e h.1)]
        have : WasmWinner.learn os.val w c.1 (WasmWinner.row c.2) id = w id := by unfold WasmWinner.learn; rw [ite_eq_right (Ne.symm e)]
        rw [this] at ih
        exact ih
    · rw [ite_eq_right (fun h => no h.2)]
      exact ih

section
variable {has : hashbrown_1.set.HashSet Str foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global → Str → Prop}
  {first : Nat → WasmLink.ObjectFile} {lazy : List WasmOffers.Lazy} {rows : List (Slice Std.Usize)} {g : Setting} {l : WasmLink.Meaning.Link}
  {parsed listed others : List Nat} {firsts : List (Nat × Nat)}

theorem decided {st : state.State} {os0 file u} {member eager} (kept : Kept has first member eager lazy rows st os0 file os0.length u) {i : Nat} {o1 : Object}
    (h : st.objects.val[i]? = some o1) : ∃ o0, os0[i]? = some o0 ∧ Decided o0 o1 ∧ WasmGroups.Marked o1 := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨o0,h0,a,m,t,l,f,f1,_⟩ := kept.settled.object (List.getElem?_range (by rw [← kept.length_]; exact lt)) (kept.admitted.all i lt) h
  exact ⟨o0,h0,⟨a,t,l,f,f1⟩,m⟩

theorem all_of (found : g.Found l parsed listed firsts) (others_ : others = (List.range g.w.objects).filter (· ∉ parsed)) :
    (parsed ++ others).Perm (List.range g.w.objects) := by
  subst others_
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun f => ?_
  · refine List.nodup_append.mpr ⟨found.once,List.nodup_range.filter _,fun a ma b mb e => ?_⟩
    subst e
    simpa [ma] using (List.mem_filter.mp mb).2
  · simp only [List.mem_append,List.mem_filter,List.mem_range,decide_eq_true_eq]
    constructor
    · rintro (m | m)
      · exact found.within f m
      · exact m.1
    · intro lt
      by_cases m : f ∈ parsed
      · exact .inl m
      · exact .inr ⟨lt,m⟩

theorem rebind_exact {s s' : state.State} {layout : Slice Std.Usize} {rebound : Bool} {rules} (run : arrange.rebind s layout rebound rules = ok s') :
    (s'.symbols = s.symbols ∧ s'.known.names = s.known.names) ∧ s'.members = s.members ∧ s'.objects = s.objects ∧ s'.active = s.active ∧ ∀ t', s'.known.slots = some t' → ∃ t, s.known.slots = some t ∧
      bald_wasm_resolution.reorder.replay_definitions t layout (s.known.learned.duplicate_definitions || rebound) s.symbols (alloc.vec.Vec.deref s.objects)
        (alloc.vec.Vec.deref s.active) rules = ok (some (),t') := by
  unfold arrange.rebind at run
  obtain ⟨more,more_,run⟩ := bind_ok.mp run
  have more_ : more = (s.known.learned.duplicate_definitions || rebound) := by
    rcases tested more_ with ⟨a,h⟩ | ⟨a,h⟩
    · rw [← same h,a]; rfl
    · rw [← same h]; simp only [Bool.not_eq_true] at a; rw [a]; rfl
  subst more_
  cases slots : s.known.slots with
  | none =>
    rw [slots] at run
    cases same run
    exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun t' e => by rw [slots] at e; cases e⟩
  | some t =>
    rw [slots] at run
    obtain ⟨⟨o,t1⟩,replay_,run⟩ := bind_ok.mp run
    rcases tested run with ⟨some_,run⟩ | ⟨_,run⟩
    · cases same run
      refine ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun t' e => ?_⟩
      cases e
      cases o with
      | none => cases some_
      | some u => exact ⟨t,rfl,replay_⟩
    · cases same run
      exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,fun t' e => by cases e⟩

/-- **Bald arranges its objects and the table of definitions as the replayed order says.** The premises about the order are what `order_right` proves of it. Without a table,
Bald looks for the definition of each name once more. -/
theorem arrange_right (found : g.Found l parsed listed firsts) (sets : Sets has) (fresh : ∀ s z, hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok s → ¬has s z)
    {st st' : state.State} {os0 : List Object} {order : arrange.Arrangement} {rules : bald_wasm_resolution.winner.Rules} {b : Bool}
    (kept : Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length) (size : os0.length = g.w.objects) (native : WasmWinner.Native rules)
    (parse_ : order.parse.val.map (·.val) = parsed ++ others) (layout_ : order.layout.val.map (·.val) = listed ++ others)
    (others_ : others = (List.range g.w.objects).filter (· ∉ parsed)) (members_ : ∀ m, g.w.member m = (st.members.val[m]?).join.map (·.val))
    (left_ : ∀ m, m ∈ order.unreached.val.map (·.val) ↔ ∃ f, g.w.member m = some f ∧ f ∉ parsed)
    (rows_ : ∀ f ∈ parsed, Rows g.spell g.names (g.file f) (symsOf st.symbols f)) (run : arrange.arrange st order rules = ok (b,st')) :
    ((st'.symbols = st.symbols ∧ st'.known.names = st.known.names ∧ (b = false → order.layout.val.map (·.val) = List.range os0.length)) ∧ st'.members = st.members) ∧ st'.objects.val.length = os0.length ∧
    (∀ (p : Nat) (s : Std.Usize), order.layout.val[p]? = some s → ∃ o0 o1, os0[s.val]? = some o0 ∧ st'.objects.val[p]? = some o1 ∧ Decided o0 o1) ∧
    ∀ t, st'.known.slots = some t →
      ∃ calls, WasmChosen.Arranged g l parsed listed others (alloc.vec.Vec.deref st'.objects) (order.layout.val.map (·.val)) st.symbols calls (winnerOf t) := by
  have long := kept.length_
  have activity := kept.admitted.size
  have every := all_of found others_
  have every' : (listed ++ others).Perm (List.range g.w.objects) := (found.same.append_right _).trans every
  unfold arrange.arrange at run
  obtain ⟨⟨s,back⟩,view,run⟩ := bind_ok.mp run
  have := same view
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨act,active_,run⟩ := bind_ok.mp run
  obtain ⟨keeps,none_,run⟩ := bind_ok.mp run
  obtain ⟨⟨v,v1,rebound⟩,groups_,run⟩ := bind_ok.mp run
  obtain ⟨up,up_,run⟩ := bind_ok.mp run
  obtain ⟨⟨v2,v3⟩,moved_,run⟩ := bind_ok.mp run
  have view_ : st.active.slice.val = st.active.val := slice_val _
  have on := WasmChosen.active_right found active_ (fun f lt => by have := kept.admitted.all f (by omega); rwa [← view_] at this) (by show st.active.slice.val.length = _; rw [view_]; omega)
    (fun m => by rw [deref_val]; exact members_ m) (fun f a b => by
      obtain ⟨m,s,h1,h2⟩ := kept.admitted.covers f a (by omega)
      exact ⟨m,by rw [members_,h1]; simp [h2]⟩) left_
  obtain ⟨wide,exactly⟩ := WasmActive.activate_exact active_
  have wide : act.val.length = os0.length := wide.trans (by show st.active.slice.val.length = _; rw [view_]; omega)
  have keeps_ : keeps = true ↔ order.unreached.val = [] := by rw [← same none_]; simp
  have still : keeps = true → act.val = st.active.val := fun k => by
    refine List.ext_getElem? fun f => ?_
    by_cases lt : f < os0.length
    · rw [kept.admitted.all f (by omega)]
      refine (exactly f (by show f < st.active.slice.val.length; rw [view_]; omega)).mpr ⟨.inl ?_,by simp [keeps_.mp k]⟩
      show st.active.slice.val[f]? = _
      rw [view_]; exact kept.admitted.all f (by omega)
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  -- Bald decides on the groups again.
  have redo : ∀ {v1 : alloc.vec.Vec Bool} {hs rb s5 hs2}, v1.val = act.val → hashbrown_1.set.HashSetTRandomStateGlobal.new Str = ok hs →
      bald_wasm_resolution.comdat.reselect_comdats st.objects.slice (alloc.vec.Vec.deref v1) order.parse hs = ok (rb,s5,hs2) →
      Settled act.val os0 s5.val (parsed ++ others) ∧ (rb = false → s5.val = st.objects.val) ∧
        ∀ (i : Nat) o1, s5.val[i]? = some o1 → ∃ o0, os0[i]? = some o0 ∧ Decided o0 o1 := by
    intro v1 hs rb s5 hs2 e new_ run_
    obtain ⟨settled,quiet,off⟩ := WasmGroups.regroups_right sets run_ (fun o m => by
        rw [slice_val] at m
        obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp m
        obtain ⟨o0,h0,d,_⟩ := decided kept hi
        exact d.tidy (kept.read_ i o0 h0).1.tidy) (fun i o _ hi => by
        rw [slice_val] at hi
        exact (decided kept hi).choose_spec.2.2) (by rw [parse_]; exact every.nodup_iff.mpr List.nodup_range) (fresh _ · new_)
    have settled : Settled act.val st.objects.val s5.val (parsed ++ others) := by
      rw [parse_] at settled
      simpa [alloc.vec.Vec.val,alloc.vec.Vec.deref,← e] using settled
    have settled := again long (fun i o1 _ h => by
      obtain ⟨o0,h0,d,_⟩ := decided kept h
      exact ⟨o0,h0,d⟩) settled
    refine ⟨settled,fun n => by rw [quiet n,slice_val],fun i o1 h => ?_⟩
    by_cases on1 : act.val[i]? = some true
    · have lt : i < os0.length := by rw [← settled.length]; exact (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp (every.mem_iff.mpr (List.mem_range.mpr (size ▸ lt)))
      obtain ⟨o0,h0,a,_,t,l,f,f1,_⟩ := settled.object hk on1 h
      exact ⟨o0,h0,a,t,l,f,f1⟩
    · have := off i (by rw [show (alloc.vec.Vec.deref v1).val = act.val by rw [deref_val]; exact e]; exact on1)
      rw [h,slice_val] at this
      obtain ⟨o0,h0,d,_⟩ := decided kept this.symm
      exact ⟨o0,h0,d⟩
  have stage : v1.val = act.val ∧ Settled act.val os0 v.val (parsed ++ others) ∧ (rebound = false → v.val = st.objects.val) ∧
      ∀ (i : Nat) o1, v.val[i]? = some o1 → ∃ o0, os0[i]? = some o0 ∧ Decided o0 o1 := by
    rcases tested groups_ with ⟨k,groups_⟩ | ⟨_,groups_⟩
    · obtain ⟨b1,sorted_,groups_⟩ := bind_ok.mp groups_
      rcases tested groups_ with ⟨yes,groups_⟩ | ⟨_,groups_⟩
      · have := same groups_
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        have inplace := in_place (by rw [parse_]; exact every) ((sorted_exact sorted_).mp yes)
        refine ⟨by simp [alloc.vec.Vec.val],?_,fun _ => rfl,fun i o1 h => by
          obtain ⟨o0,h0,d,_⟩ := decided kept h
          exact ⟨o0,h0,d⟩⟩
        rw [← parse_,inplace,← size,still k]
        exact kept.settled
      · obtain ⟨⟨s3,back1⟩,view1,groups_⟩ := bind_ok.mp groups_
        have := same view1
        simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        obtain ⟨hs,new_,groups_⟩ := bind_ok.mp groups_
        obtain ⟨⟨rb,s5,hs2⟩,run_,groups_⟩ := bind_ok.mp groups_
        have := same groups_
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl,rfl⟩ := this
        exact ⟨by simp [alloc.vec.Vec.val],redo (v1 := ⟨act⟩) (by simp [alloc.vec.Vec.val]) new_ run_⟩
    · obtain ⟨⟨s3,back1⟩,view1,groups_⟩ := bind_ok.mp groups_
      have := same view1
      simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      obtain ⟨hs,new_,groups_⟩ := bind_ok.mp groups_
      obtain ⟨⟨rb,s5,hs2⟩,run_,groups_⟩ := bind_ok.mp groups_
      have := same groups_
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl,rfl⟩ := this
      exact ⟨by simp [alloc.vec.Vec.val],redo (v1 := ⟨act⟩) (by simp [alloc.vec.Vec.val]) new_ run_⟩
  obtain ⟨v1_,settled,quiet,from_⟩ := stage
  have size1 : v.val.length = os0.length := settled.length
  have layouts : WasmPermute.Layout order.layout.val os0.length := by
    refine ⟨?_,by rw [layout_]; exact every'.nodup_iff.mpr List.nodup_range,fun s m => ?_⟩
    · have := every'.length_eq
      rw [← layout_,List.length_map,List.length_range] at this; omega
    · have : s.val ∈ List.range g.w.objects := every'.mem_iff.mp (by rw [← layout_]; exact List.mem_map_of_mem m)
      rw [size]; exact List.mem_range.mp this
  have stay : up = true → order.layout.val.map (·.val) = List.range os0.length := fun yes => by
    rw [size]; exact in_place (by rw [layout_]; exact every') ((sorted_exact up_).mp yes)
  have placed : (∀ (p : Nat) (s : Std.Usize), order.layout.val[p]? = some s → v2.val[p]? = v.val[s.val]? ∧ v3.val[p]? = v1.val[s.val]?) ∧ (up = true → v2 = v ∧ v3 = v1) ∧ v2.val.length = v.val.length := by
    rcases tested moved_ with ⟨no,moved_⟩ | ⟨yes,moved_⟩
    · obtain ⟨⟨s3,back1⟩,view1,moved_⟩ := bind_ok.mp moved_
      have := same view1
      simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      obtain ⟨⟨s4,back2⟩,view2,moved_⟩ := bind_ok.mp moved_
      have := same view2
      simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      obtain ⟨⟨s5,s6⟩,permute_,moved_⟩ := bind_ok.mp moved_
      have := same moved_
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      obtain ⟨wide_,_,moved_⟩ := WasmPermute.permute_exact permute_ (by rw [slice_val,size1]; exact layouts)
      refine ⟨fun p s h => ?_,fun yes => absurd yes no,by simpa [alloc.vec.Vec.val] using wide_⟩
      have := moved_ p s h
      simpa [alloc.vec.Vec.val] using this
    · have := same moved_
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      have yes : up = true := by simpa using yes
      refine ⟨fun p s h => ?_,fun _ => ⟨rfl,rfl⟩,rfl⟩
      have := congrArg (·[p]?) (stay yes)
      simp only [List.getElem?_map,h,Option.map_some] at this
      have lt : p < os0.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        rw [layouts.length] at this; exact this
      rw [List.getElem?_range lt] at this
      rw [Option.some.inj this]
      exact ⟨rfl,rfl⟩
  obtain ⟨placed,unmoved,wide_⟩ := placed
  -- What is left is the table.
  suffices table : ((st'.symbols = st.symbols ∧ st'.known.names = st.known.names ∧ (b = false → order.layout.val.map (·.val) = List.range os0.length)) ∧ st'.members = st.members) ∧ st'.objects = v2 ∧ ∀ t, st'.known.slots = some t → st'.objects = v2 ∧
      ∃ calls : List Call, Each (WasmWinner.Records (alloc.vec.Vec.deref v2)) (fun _ => none) calls (winnerOf t) ∧ calls.map plain = callsOf st.symbols v3.val (order.layout.val.map (·.val)) by
    refine ⟨table.1,by rw [table.2.1,wide_,size1],fun p s h => ?_,fun t e => ?_⟩
    · have lt := layouts.within s (List.mem_of_getElem? h)
      have at_ := List.getElem?_eq_getElem (l := v.val) (i := s.val) (by omega)
      obtain ⟨o0,h0,d⟩ := from_ _ _ at_
      exact ⟨o0,_,h0,by rw [table.2.1,(placed p s h).1]; exact at_,d⟩
    obtain ⟨objects_,calls,a,b⟩ := table.2.2 t e
    have fits : os0.length ≤ Std.Usize.max := by rw [← long]; exact st.objects.property
    refine ⟨calls,WasmChosen.arranged (os0 := .from os0 fits) (os1 := alloc.vec.Vec.deref v) (act := act) (act2 := alloc.vec.Vec.deref v3) found (by rw [deref_val]; simpa using settled) on
      (fun f o h => (kept.read_ f o (by simpa using h)).1) (by simpa using size) layout_ layouts.once (fun p s h => ?_) rows_ (by rw [objects_]; exact a) (by rw [deref_val]; exact b)⟩
    rw [objects_,deref_val,deref_val,deref_val,← v1_]
    exact placed p s h
  -- The table before.
  have old : ∀ t, st.known.slots = some t → rebound = false → keeps = true → ∃ calls : List Call,
      Each (WasmMeet.Entered (st.known.learned.duplicate_definitions = false) (alloc.vec.Vec.deref v)) (fun _ => none) calls (winnerOf t) ∧
      calls.map plain = callsOf st.symbols v1.val (List.range os0.length) := fun t e n k => by
    obtain ⟨calls,a,b⟩ := kept.table_ t e
    have : alloc.vec.Vec.deref v = alloc.vec.Vec.deref st.objects := Slice.eq_iff _ _ |>.mpr (by rw [deref_val,deref_val]; exact quiet n)
    exact ⟨calls,by rw [this]; exact a,by rw [v1_,still k]; exact b⟩
  have renewed : ∀ {s : state.State}, keeps = true → arrange.rebind {st with objects := v2, active := v3} order.layout rebound rules = ok s → ((s.symbols = st.symbols ∧ s.known.names = st.known.names) ∧ s.members = st.members) ∧ s.objects = v2 ∧
      ∀ t, s.known.slots = some t → s.objects = v2 ∧ ∃ calls : List Call, Each (WasmWinner.Records (alloc.vec.Vec.deref v2)) (fun _ => none) calls (winnerOf t) ∧
        calls.map plain = callsOf st.symbols v3.val (order.layout.val.map (·.val)) := by
    intro s k run_
    obtain ⟨a,b,c,_,e⟩ := rebind_exact run_
    refine ⟨⟨a,b⟩,c,fun t h => ⟨c,?_⟩⟩
    obtain ⟨t0,h0,replay_⟩ := e t h
    simp only at h0 replay_
    cases twice : st.known.learned.duplicate_definitions || rebound with
    | true =>
      rw [twice] at replay_
      obtain ⟨calls,x,y⟩ := WasmReorder.replay_exact replay_ native
      exact ⟨calls,x,by rw [deref_val] at y; exact y⟩
    | false =>
      rw [twice] at replay_
      simp only [Bool.or_eq_false_iff] at twice
      obtain ⟨calls0,x,y⟩ := old t0 h0 twice.2 k
      obtain ⟨calls,p,q⟩ := WasmReorder.follows (os0 := alloc.vec.Vec.deref v) (active0 := alloc.vec.Vec.deref v1) replay_ native (by rw [deref_val,size1]; exact layouts)
        (WasmMeet.Each.imp (fun _ _ _ h => h.1) x) (by rw [deref_val,deref_val,size1]; exact y)
        (fun _ id => (alone (WasmMeet.Each.imp (fun _ _ _ h => ⟨h.1,fun _ => h.2 twice.1⟩) x) id).2)
        (fun p s h => by rw [deref_val,deref_val,deref_val,deref_val]; exact placed p s h)
      exact ⟨calls,p,by rw [deref_val] at q; exact q⟩
  rcases tested run with ⟨k,run⟩ | ⟨_,run⟩
  · rcases tested run with ⟨_,run⟩ | ⟨yes,run⟩
    · obtain ⟨s,run_,run⟩ := bind_ok.mp run
      cases same run
      obtain ⟨⟨⟨x1,x2⟩,x3⟩,x4⟩ := renewed k run_
      exact ⟨⟨⟨x1,x2,fun e => stay (by simpa using e)⟩,x3⟩,x4⟩
    · rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
      · obtain ⟨s,run_,run⟩ := bind_ok.mp run
        cases same run
        obtain ⟨⟨⟨x1,x2⟩,x3⟩,x4⟩ := renewed k run_
        exact ⟨⟨⟨x1,x2,fun e => stay (by simpa using e)⟩,x3⟩,x4⟩
      · cases same run
        have yes : up = true := by simpa using yes
        obtain ⟨rfl,rfl⟩ := unmoved yes
        refine ⟨⟨⟨rfl,rfl,fun e => stay (by simpa using e)⟩,rfl⟩,rfl,fun t e => ⟨rfl,?_⟩⟩
        obtain ⟨calls,a,b⟩ := old t e (by simpa using no) k
        exact ⟨calls,WasmMeet.Each.imp (fun _ _ _ h => h.1) a,by rw [stay yes]; exact b⟩
  · cases same run
    exact ⟨⟨⟨rfl,rfl,fun e => stay (by simpa using e)⟩,rfl⟩,rfl,fun t e => by cases e⟩

/-- The recorded rows are those that `arrange_right` asks for. -/
theorem rows_kept {st : state.State} {os0} (found : g.Found l parsed listed firsts)
    (kept : Kept has first g.member g.w.eager lazy rows st os0 g.file os0.length os0.length) (size : os0.length = g.w.objects)
    (handed : Handed g st.known.names st.symbols st.objects.val st.members.val rows) : ∀ f ∈ parsed, Rows g.spell g.names (g.file f) (symsOf st.symbols f) := by
  intro f m
  obtain ⟨o,_,⟨o0,stands,read,grouped⟩,made⟩ := kept.recorded.rows f (by rw [size]; exact found.within f m)
  refine WasmChosen.rows_right stands read grouped.same_ (fun i z h => ⟨?_,handed.spell_ i z h⟩) made
  obtain ⟨_,h,_⟩ := h
  rw [handed.names_]
  exact (List.getElem?_eq_some_iff.mp h).1

/-! What the order says of symbols is written into the objects last. -/

/-- They differ in nothing else. -/
def Apart (o o' : Object) : Prop :=
  o' = {o with shared_weak := o'.shared_weak, suspensions := o'.suspensions, lazy_offers := o'.lazy_offers, weak_offers := o'.weak_offers,
               symbol_ranks := o'.symbol_ranks, symbol_end_rank := o'.symbol_end_rank}

def written (p : Object × bald_wasm_symbol_ranks.Insertion) : Object :=
  {p.1 with shared_weak := p.2.shared_weak, suspensions := p.2.suspensions, lazy_offers := p.2.lazy_offers, weak_offers := p.2.weak_offers,
            symbol_ranks := p.2.symbol_ranks, symbol_end_rank := p.2.symbol_end_rank}

/-- **`insert` changes no other field.** -/
theorem insert_exact {os os' : Slice Object} {layout : Slice Std.Usize} {ins ins'} (run : arrange.insert os layout ins = ok (os',ins'))
    (size : layout.val.length = os.val.length) : List.Forall₂ Apart os.val os'.val := by
  unfold arrange.insert at run
  obtain ⟨⟨im,b0⟩,start,run⟩ := bind_ok.mp run
  have := same start
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨it,b1⟩,zip_,run⟩ := bind_ok.mp run
  obtain ⟨⟨left_,back⟩,run_,run⟩ := bind_ok.mp run
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  have zip_ : it = ⟨⟨os,0⟩,⟨layout,0⟩⟩ ∧ b1 = core.iter.adapters.zip.Zip.fst := by
    unfold core.iter.traits.iterator.Iterator.zip.trait_default_mut at zip_
    obtain ⟨b,into_,zip_⟩ := bind_ok.mp zip_
    have : b = ⟨layout,0⟩ := by simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,eq_comm] using into_
    subst this
    have := same zip_
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm,this.2.symm⟩
  obtain ⟨rfl,rfl⟩ := zip_
  unfold arrange.insert_loop at run_
  refine PartialLoop.returns (inv := fun x => ∃ k, k ≤ os.val.length ∧ x.1 = ⟨⟨os,k⟩,⟨layout,k⟩⟩ ∧ ∃ made : List Object, List.Forall₂ Apart (os.val.take k) made ∧
      ∀ im, im.fst.slice.val.length = os.val.length → (x.2.1 im).fst.slice.val = made ++ im.fst.slice.val.drop k)
    (post := fun r => List.Forall₂ Apart os.val r.2.fst.slice.val) ?_
    ⟨0,Nat.zero_le _,rfl,[],by simp,fun im _ => by simp⟩ run_
  rintro ⟨it,back,ins⟩ r ⟨k,le,rfl,made,made_,back_⟩ one
  simp only at back_ one
  have long : made.length = k := by rw [← made_.length_eq,List.length_take]; omega
  unfold arrange.insert_loop.body at one
  obtain ⟨⟨o,it',nb⟩,next,one⟩ := bind_ok.mp one
  rcases WasmGroups.next_pair size next with ⟨x,y,hx,hy,rfl,rfl,put⟩ | ⟨full,rfl,rfl,put⟩
  · have lt := (List.getElem?_eq_some_iff.mp hx).1
    simp only at one
    obtain ⟨⟨i1,b2⟩,_,one⟩ := bind_ok.mp one
    cases same one
    refine ⟨k+1,lt,rfl,made ++ [(⟨x,i1⟩ : Object × _) |> written],?_,fun im wide => ?_⟩
    · rw [List.take_add_one,hx]
      exact List.rel_append made_ (.cons rfl .nil)
    · simp only [put]
      rw [back_ _ (by simpa [Slice.setAtNat] using wide)]
      have lt' : k < im.fst.slice.val.length := by omega
      have : ∀ z, (im.fst.slice.val.set k z).drop k = z :: im.fst.slice.val.drop (k+1) := fun z => by
        rw [List.set_eq_take_append_cons_drop,ite_eq_left lt',List.drop_left' (by simp; omega)]
      simp only [Slice.setAtNat,Slice.from_val,List.append_assoc,this,List.cons_append,List.nil_append]
      rfl
  · cases same one
    simp only [put]
    rw [back_ _ rfl,List.drop_eq_nil_of_le full,List.append_nil]
    rwa [List.take_of_length_le full] at made_

theorem Apart.at {os os' : List Object} (h : List.Forall₂ Apart os os') (i : Nat) :
    os'[i]? = none ∧ os[i]? = none ∨ ∃ o o', os[i]? = some o ∧ os'[i]? = some o' ∧ Apart o o' := by
  by_cases lt : i < os.length
  · have lt' : i < os'.length := by rw [← h.length_eq]; exact lt
    exact .inr ⟨_,_,List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt',(List.forall₂_iff_get.mp h).2 i lt lt'⟩
  · exact .inl ⟨List.getElem?_eq_none (by rw [← h.length_eq]; omega),List.getElem?_eq_none (by omega)⟩

theorem Apart.symbols {o o' : Object} (h : Apart o o') : o'.symbols = o.symbols := by unfold Apart at h; rw [h]
theorem Apart.discarded {o o' : Object} (h : Apart o o') (s : WasmWinner.Symbol) :
    bald_wasm_object.object.Object.discarded o' s = bald_wasm_object.object.Object.discarded o s := by unfold Apart at h; rw [h]; rfl

theorem Apart.records {os os' : Slice Object} (h : List.Forall₂ Apart os.val os'.val) {t c t'} (one : WasmWinner.Records os t c t') : WasmWinner.Records os' t c t' := by
  have symbol : ∀ r, WasmWinner.symbol? os'.val r = WasmWinner.symbol? os.val r := by
    intro r
    unfold WasmWinner.symbol?
    rcases Apart.at h r.1 with ⟨a,b⟩ | ⟨o,o',a,b,p⟩ <;> rw [a,b]
    simp only [Option.bind_some,p.symbols]
  have counts : WasmWinner.Counts os' c.2 ↔ WasmWinner.Counts os c.2 := by
    unfold WasmWinner.Counts
    rcases Apart.at h c.2.1.val with ⟨a,b⟩ | ⟨o,o',a,b,p⟩ <;> rw [a,b]
    simp only [Option.some.injEq,exists_and_left,exists_eq_left',p.symbols,p.discarded]
  have learned : WasmWinner.learn os'.val = WasmWinner.learn os.val := by
    funext t id new i
    unfold WasmWinner.learn
    simp only [symbol]
  unfold WasmWinner.Records at one ⊢
  rw [counts,learned]; exact one

/-- **So the objects are still arranged.** -/
theorem Arranged.apart {os os' : Slice Object} {order syms calls tab} (h : WasmChosen.Arranged g l parsed listed others os order syms calls tab)
    (apart : List.Forall₂ Apart os.val os'.val) : WasmChosen.Arranged g l parsed listed others os' order syms calls tab := by
  refine ⟨h.order_,h.once,fun {p f} hp m => ?_,h.rows,WasmMeet.Each.imp (fun _ _ _ => Apart.records apart) h.table,h.calls_,h.sorted⟩
  obtain ⟨o,ho,a,b⟩ := h.object hp m
  rcases Apart.at apart p with ⟨_,none_⟩ | ⟨o1,o',h1,h2,p1⟩
  · rw [none_] at ho; cases ho
  · rw [ho] at h1; cases h1
    exact ⟨o',h2,by rw [p1.symbols]; exact a,by simp only [p1.symbols,p1.discarded]; exact b⟩

#print axioms insert_exact
#print axioms Arranged.apart
#print axioms rows_kept
#print axioms sorted_exact
#print axioms rebind_exact
#print axioms arrange_right
end
end WasmArrange
