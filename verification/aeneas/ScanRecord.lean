import ScanNames
import ClaimStep

/-! What the scan writes down for the names that a loaded member defines: the names of the visit, those of the
archive, and who provides a name of several archives. -/
open Aeneas Aeneas.Std Result
open bald_resolve_extract_pipeline
open PartialLoop
set_option linter.unusedSimpArgs false
namespace ScanRecord
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Chosen := bald_resolve_extract_chosen.Chosen (σ := σ)
abbrev Names := bald_resolve_lazy_buffers.seen.DefinitionSet
abbrev Name := bald_resolve_lazy_table.EntryRef
abbrev Kind := bald_resolve_lazy_table.Definition
abbrev Record := bald_resolve_extract_drain.OrderedRecord

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem weak_eq {a b : Kind} {r : Bool} (h : bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq a b = ok r) : r = true ↔ a = b := by
  unfold bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq at h
  have h := ok_inj h
  subst h
  cases a <;> cases b <;> simp [Discriminant.read_discriminant,bald_resolve_lazy_table.Definition.read_discriminant]

omit [Calls σ] in
theorem claim_walked {c c' : Chosen (σ := σ)} {order} {i k : Std.Usize} {claim} (run : bald_resolve_extract_chosen.Chosen.claim_name c order i claim k = ok c') :
    c'.walked = c.walked := by
  unfold bald_resolve_extract_chosen.Chosen.claim_name at run
  obtain ⟨⟨e,back⟩,_,run⟩ := bound run
  obtain ⟨⟨⟨j,cl⟩,put⟩,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  cases b with
  | false => cases ok_inj run; rfl
  | true =>
    simp only [uncurry,ite_true] at run
    split at run
    · obtain ⟨b1,_,run⟩ := bound run
      cases b1 with
      | true => cases ok_inj run; rfl
      | false =>
        obtain ⟨⟨_,set⟩,hs,run⟩ := bound run
        cases ok_inj run; rfl
    · cases ok_inj run; rfl

private theorem pair_same (x : Std.Usize × Std.Usize) : ∀ y, (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize).partialEqInst.eq y x = ok (decide (y = x)) := by
  intro y
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  change core.tuple.PartialEqPair.eq _ _ _ _ = _
  have e (u v : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq u v = ok (decide (u = v)) := rfl
  unfold core.tuple.PartialEqPair.eq
  rw [e]
  by_cases h : c = a <;> simp [h,e]

/-- One definition of the member is written down. -/
structure Wrote (r : Record) (c : Chosen (σ := σ)) (d : Names) (e : Name) (k : Kind) (c' : Chosen (σ := σ)) (d' : Names) : Prop where
  what : ∃ (key : Std.Usize) (twice several : Bool), e.key = ok key ∧ e.dup = ok twice ∧ e.multi = ok several ∧
    (if several = true ∨ (twice = true ∧ k = .Weak) then
      (∀ n, ClaimStep.got c' n = if n = key then some ((ClaimStep.got c key).getD (r.member,r.claim)) else ClaimStep.got c n) ∧
        ((∀ j, ClaimStep.got c key = some (j,.Picked) → j = r.member ∨ r.order.backward j r.member = ok true) ∧ c'.contested = c.contested ∨ c'.contested.1 = true)
    else c'.providers = c.providers ∧ c'.contested = c.contested) ∧
    (∃ b, d.insert key = ok (b,d')) ∧
    ∀ x, x ∈ c'.walked.keys ↔ x ∈ c.walked.keys ∨ (twice = true ∧ x = (key,r.archive))

omit [Calls σ] in
theorem record_exact {r : Record} {c c' : Chosen (σ := σ)} {d d' : Names} {e : Name} {k : Kind}
    (run : bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record r c d e k = ok (c',d')) :
    Wrote r c d e k c' d' := by
  unfold bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet.record at run
  obtain ⟨key,h1,run⟩ := bound run
  obtain ⟨twice,h2,run⟩ := bound run
  obtain ⟨several,h3,run⟩ := bound run
  obtain ⟨fields,h4,run⟩ := bound run
  have claims : ∃ x : Chosen (σ := σ), fields = (x.shared_commons,x.reasons,x.causal_only,x.triggers,x.read_at,x.library_passes,x.drawing,x.followed,x.released_late,x.missed_late,x.released_needed,x.load_at,x.restart_on_conflict,x.map_walk,x.group_passes,x.weak_definers,x.weak_pairs,x.weak_order,x.providers,x.contested,x.order,x.lld_frontiers,x.lld_omit_member_causes,x.lld_picks,x.lld_conflict,x.last_lld_load,x.lld_shadowed,x.walked,x.drains,x.seeds,x.redefined,x.unproved,x.sweeps,x.group_shadows,x.visit,x.strong_definers) ∧
      (if several = true ∨ (twice = true ∧ k = .Weak) then bald_resolve_extract_chosen.Chosen.claim_name c r.order r.member r.claim key = ok x else x = c) := by
    cases several with
    | true =>
      obtain ⟨x,h,fin⟩ := bound h4
      exact ⟨x,(ok_inj fin).symm,by rw [ite_eq_left (.inl rfl)]; exact h⟩
    | false =>
      cases twice with
      | false => exact ⟨c,(ok_inj h4).symm,by rw [ite_eq_right (by simp)]⟩
      | true =>
        obtain ⟨w,h,fin⟩ := bound h4
        have h := weak_eq h
        cases w with
        | true =>
          obtain ⟨x,h',fin⟩ := bound fin
          exact ⟨x,(ok_inj fin).symm,by rw [ite_eq_left (.inr ⟨rfl,h.mp rfl⟩)]; exact h'⟩
        | false =>
          exact ⟨c,(ok_inj fin).symm,by rw [ite_eq_right (by intro o; rcases o with o | o; cases o; cases h.mpr o.2)]⟩
  obtain ⟨x,rfl,claims⟩ := claims
  obtain ⟨⟨b,d1⟩,h5,run⟩ := bound run
  have same : x.walked = c.walked := by
    split at claims
    · exact claim_walked claims
    · rw [claims]
  have fin : d' = d1 ∧ c'.providers = x.providers ∧ c'.contested = x.contested ∧ ∀ y, y ∈ c'.walked.keys ↔ y ∈ c.walked.keys ∨ (twice = true ∧ y = (key,r.archive)) := by
    cases twice with
    | false => cases ok_inj run; exact ⟨rfl,rfl,rfl,fun y => by rw [← same]; simp⟩
    | true =>
      obtain ⟨⟨b2,ws⟩,h6,run⟩ := bound run
      cases ok_inj run
      refine ⟨rfl,rfl,rfl,fun y => ?_⟩
      have h6 : std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqUsize core.cmp.EqUsize) x.walked (key,r.archive) = ok (b2,ws) := h6
      rw [std.collections.hash.set.HashSet.insert.spec _ _ _ (pair_same (key,r.archive))] at h6
      obtain ⟨_,rfl⟩ := Prod.mk.inj (ok_inj h6)
      dsimp only
      rw [← same]
      by_cases h : (key,r.archive) ∈ x.walked.keys
      · rw [ite_eq_left h]; exact ⟨.inl,fun o => o.elim id fun e => e.2 ▸ h⟩
      · rw [ite_eq_right h,List.mem_cons]; simp [or_comm]
  obtain ⟨rfl,p1,p2,walks⟩ := fin
  refine ⟨key,twice,several,h1,h2,h3,?_,⟨b,h5⟩,walks⟩
  split at claims
  · rename_i yes
    rw [ite_eq_left yes]
    obtain ⟨g,rest⟩ := ClaimStep.claim_exact claims
    refine ⟨fun n => ?_,by rw [p2]; exact rest⟩
    rw [← g n]; unfold ClaimStep.got; rw [p1]
  · rename_i no
    rw [ite_eq_right no]
    subst claims
    exact ⟨p1,p2⟩

abbrev Symbol := bald_input_facts.member.LazySym
abbrev Pairs := core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter Symbol) (core.slice.iter.Iter (Option Name)))
abbrev pairs : core.iter.traits.iterator.Iterator (core.iter.adapters.zip.Zip (core.slice.iter.Iter Symbol) (core.slice.iter.Iter (Option Name))) (Symbol × Option Name) :=
  core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (core.iter.traits.iterator.IteratorSliceIter Symbol)
    (core.iter.traits.iterator.IteratorSliceIter (Option Name))

private theorem slice_next {α : Type} (s : Slice α) (k : Nat) : core.slice.iter.IteratorSliceIter.next ⟨s,k⟩ =
    match s.val[k]? with | some x => ok (some x,⟨s,k+1⟩) | none => ok (none,⟨s,k⟩) := by
  cases h : s.val.drop k with
  | cons x xs =>
    have : s.val[k]? = some x := by rw [← List.head?_drop,h]; rfl
    rw [this]; exact (LoopRounds.item s k x xs h).1
  | nil =>
    have : s.val[k]? = none := List.getElem?_eq_none_iff.mpr (List.drop_eq_nil_iff.mp h)
    rw [this]; exact LoopRounds.noItem s k h

/-- The next row of a member: a symbol and its entry in the table. -/
theorem row_next {a : Slice Symbol} {b : Slice (Option Name)} {k : Nat} {c : Std.Usize} {y}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next pairs (⟨⟨⟨a,k⟩,⟨b,k⟩⟩,c⟩ : Pairs) = ok y) :
    match (a.val.zip b.val)[k]? with
    | some p => ∃ c' : Std.Usize, y = (some (c,p),⟨⟨⟨a,k+1⟩,⟨b,k+1⟩⟩,c'⟩)
    | none => y.1 = none := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨o,z⟩,step,run⟩ := bound run
  change core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next _ _ _ = _ at step
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at step
  obtain ⟨⟨oa,ia⟩,first,step⟩ := bound step
  have first := (slice_next a k).symm.trans first
  have z_ : (a.val.zip b.val)[k]? = match a.val[k]?, b.val[k]? with | some x, some y => some (x,y) | _, _ => none := by
    unfold List.zip; rw [List.getElem?_zipWith]; cases a.val[k]? <;> cases b.val[k]? <;> rfl
  rw [z_]
  cases ha : a.val[k]? with
  | none =>
    rw [ha] at first
    cases ok_inj first
    cases ok_inj step
    cases ok_inj run; rfl
  | some x =>
    rw [ha] at first
    cases ok_inj first
    obtain ⟨⟨ob,ib⟩,second,step⟩ := bound step
    have second := (slice_next b k).symm.trans second
    cases hb : b.val[k]? with
    | none =>
      rw [hb] at second
      cases ok_inj second
      cases ok_inj step
      cases ok_inj run; rfl
    | some y =>
      rw [hb] at second
      cases ok_inj second
      cases ok_inj step
      obtain ⟨c',_,run⟩ := bound run
      cases ok_inj run
      exact ⟨c',rfl⟩

/-- A name goes on the list if several archives have it, or several members of one. -/
def wants (e : Name) (k : Kind) : Result (List (Name × Kind)) := do
  let several ← e.multi
  if several then ok [(e,k)] else do
    let twice ← e.dup
    ok (if twice then [(e,k)] else [])

/-- What a row writes down: the name that it defines, and for a default version the plain name too. -/
def rowNames (t : bald_resolve_lazy_table.LazyTable) (p : Symbol × Option Name) : Result (List (Name × Kind)) := do
  let o ← bald_resolve_extract_queue.defines p.1
  match o, p.2 with
  | some k, some e => do
    let own ← wants e k
    let plain ← e.default_plain t
    match plain with
    | none => ok own
    | some e' => do
      let more ← wants e' k
      ok (own ++ more)
  | _, _ => ok []

/-- The definitions are written down one after the other. -/
inductive Wrotes {A B R : Type} (inst : bald_resolve_extract_symbols.Record R A B) (r : R) (a : A) (b : B) : List (Name × Kind) → A → B → Prop
  | nil : Wrotes inst r a b [] a b
  | snoc {l a1 b1 a2 b2} {e : Name} {k : Kind} : Wrotes inst r a b l a1 b1 → inst.record r a1 b1 e k = ok (a2,b2) → Wrotes inst r a b (l ++ [(e,k)]) a2 b2

section
variable {A B R : Type} {inst : bald_resolve_extract_symbols.Record R A B} {r : R}

private theorem wants_step {a0 : A} {b0 : B} {l : List (Name × Kind)} {a a' : A} {b b' : B} {e : Name} {k : Kind} (so : Wrotes inst r a0 b0 l a b)
    (run : (do let several ← e.multi
               if several then inst.record r a b e k else do
                 let twice ← e.dup
                 if twice then inst.record r a b e k else ok (a,b)) = ok (a',b')) :
    ∃ more, wants e k = ok more ∧ Wrotes inst r a0 b0 (l ++ more) a' b' := by
  unfold wants
  obtain ⟨several,h1,run⟩ := bound run
  rw [h1,bind_ok]
  cases several with
  | true => exact ⟨_,rfl,.snoc so run⟩
  | false =>
    obtain ⟨twice,h2,run⟩ := bound run
    simp only [Bool.false_eq_true,ite_false,h2,bind_ok]
    cases twice with
    | true => exact ⟨_,rfl,.snoc so run⟩
    | false => obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj run); exact ⟨_,rfl,by simpa using so⟩

/-- The rows of the member are written down in order. -/
theorem written_exact {t : bald_resolve_lazy_table.LazyTable} {s : Slice Symbol × Slice bald_input_facts.member.GsymMeta × Slice (Option Name)}
    {a a' : A} {b b' : B} (run : bald_resolve_extract_symbols.raise_and_record_definitions inst t s r a b = ok (.Ok (),a',b')) :
    ∃ ls, List.Forall₂ (fun p l => rowNames t p = ok l) (s.1.val.zip s.2.2.val) ls ∧ Wrotes inst r a b ls.flatten a' b' := by
  obtain ⟨x,m,y⟩ := s
  unfold bald_resolve_extract_symbols.raise_and_record_definitions bald_resolve_extract_symbols.raise_with at run
  simp only [uncurry] at run
  obtain ⟨i,h1,run⟩ := bound run
  cases ok_inj (show ok (⟨x,0⟩ : core.slice.iter.Iter Symbol) = ok i from h1)
  obtain ⟨z,h2,run⟩ := bound run
  have starts : z = ⟨⟨x,0⟩,⟨y,0⟩⟩ := by
    have made := core.iter.traits.iterator.Iterator.zip.trait_default.spec (core.iter.traits.iterator.IteratorSliceIter Symbol)
      (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter (Option Name)) ⟨x,0⟩ y
        ⟨⟨y,0⟩,by simp [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]⟩
    obtain ⟨w,h,w',e1,e2,e3⟩ := Straight.result made
    cases ok_inj (h.symm.trans h2)
    cases ok_inj (show ok (⟨y,0⟩ : core.slice.iter.Iter (Option Name)) = ok w' from e1)
    obtain ⟨u,v⟩ := z
    cases e2; cases e3; rfl
  subst starts
  obtain ⟨en,h3,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨⟨x,0⟩,⟨y,0⟩⟩,0#usize⟩ : Pairs) = ok en from h3)
  unfold bald_resolve_extract_symbols.raise_with_loop at run
  refine Gives.loops (fun st => ∃ (k : Nat) (c : Std.Usize) (ls : List (List (Name × Kind))), st.1 = (⟨⟨⟨x,k⟩,⟨y,k⟩⟩,c⟩ : Pairs) ∧
      List.Forall₂ (fun p l => rowNames t p = ok l) ((x.val.zip y.val).take k) ls ∧ Wrotes inst r a b ls.flatten st.2.1 st.2.2)
    (post := fun z => z.1 = .Ok () → ∃ ls, List.Forall₂ (fun p l => rowNames t p = ok l) (x.val.zip y.val) ls ∧ Wrotes inst r a b ls.flatten z.2.1 z.2.2)
    ?_ ⟨0,_,[],rfl,by simp,.nil⟩ _ run rfl
  rintro ⟨_,a1,b1⟩ ⟨k,c,ls,rfl,each,so⟩ res step
  dsimp only at so step
  unfold bald_resolve_extract_symbols.raise_with_loop.body at step
  obtain ⟨⟨o,it⟩,next,step⟩ := bound step
  have next := row_next next
  cases found : (x.val.zip y.val)[k]? with
  | none =>
    rw [found] at next
    dsimp only at next
    subst next
    cases ok_inj step
    have past := List.getElem?_eq_none_iff.mp found
    rw [List.take_of_length_le past] at each
    exact fun _ => ⟨ls,each,so⟩
  | some p =>
    rw [found] at next
    obtain ⟨c',eq⟩ := next
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨sym,entry⟩ := p
    have grow {l : List (Name × Kind)} {a2 b2} (names : rowNames t (sym,entry) = ok l) (so' : Wrotes inst r a b (ls.flatten ++ l) a2 b2) :
        ∃ (k' : Nat) (c : Std.Usize) (ls : List (List (Name × Kind))), (⟨⟨⟨x,k+1⟩,⟨y,k+1⟩⟩,c'⟩ : Pairs) = ⟨⟨⟨x,k'⟩,⟨y,k'⟩⟩,c⟩ ∧
          List.Forall₂ (fun p l => rowNames t p = ok l) ((x.val.zip y.val).take k') ls ∧ Wrotes inst r a b ls.flatten a2 b2 := by
      refine ⟨k+1,c',ls ++ [l],rfl,?_,by simpa using so'⟩
      rw [List.take_add_one,found]
      exact List.rel_append each (.cons names .nil)
    simp only [uncurry] at step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨_,_,step⟩ := bound step
    obtain ⟨o,h4,step⟩ := bound step
    cases o with
    | none =>
      cases ok_inj step
      exact grow (l := []) (by unfold rowNames; rw [h4,bind_ok]) (by simpa using so)
    | some kind =>
      cases entry with
      | none =>
        obtain ⟨_,_,step⟩ := bound step
        obtain ⟨skip,_,step⟩ := bound step
        cases skip with
        | true =>
          cases ok_inj step
          exact grow (l := []) (by unfold rowNames; rw [h4,bind_ok]) (by simpa using so)
        | false =>
          obtain ⟨_,_,step⟩ := bound step
          cases ok_inj step
          exact fun h => by cases h
      | some e =>
        obtain ⟨kind',h5,walk⟩ := bound step
        have same : kind' = kind := by
          obtain ⟨_,_,h5⟩ := bound h5
          exact (ok_inj h5).symm
        subst same
        simp only [ite_true] at walk
        obtain ⟨several,h6,walk⟩ := bound walk
        obtain ⟨⟨a2,b2⟩,h7,walk⟩ := bound walk
        obtain ⟨own,h8,so2⟩ := wants_step (e := e) (k := kind') so (a' := a2) (b' := b2) (by
          change e.multi = ok several at h6
          rw [h6,bind_ok]; exact h7)
        obtain ⟨plain,h9,walk⟩ := bound walk
        change e.default_plain t = ok plain at h9
        have start (more) (h : (match plain with | none => ok own | some e' => do let more ← wants e' kind'; ok (own ++ more)) = ok more) :
            rowNames t (sym,some e) = ok more := by
          unfold rowNames
          rw [h4,bind_ok]
          dsimp only
          rw [h8,bind_ok,h9,bind_ok]
          exact h
        cases plain with
        | none => cases ok_inj walk; exact grow (start _ rfl) so2
        | some e' =>
          have last {a3 b3 more} (h : wants e' kind' = ok more) (so3 : Wrotes inst r a b (ls.flatten ++ own ++ more) a3 b3) :=
            grow (l := own ++ more) (start _ (by dsimp only; rw [h,bind_ok])) (by rw [← List.append_assoc]; exact so3)
          obtain ⟨several',h10,walk⟩ := bound walk
          change e'.multi = ok several' at h10
          cases several' with
          | true =>
            obtain ⟨⟨a3,b3⟩,h11,walk⟩ := bound walk
            cases ok_inj walk
            obtain ⟨more,h12,so3⟩ := wants_step (e := e') (k := kind') so2 (a' := a3) (b' := b3) (by rw [h10,bind_ok]; exact h11)
            exact last h12 so3
          | false =>
            obtain ⟨twice,h11,walk⟩ := bound walk
            change e'.dup = ok twice at h11
            cases twice with
            | true =>
              obtain ⟨⟨a3,b3⟩,h12,walk⟩ := bound walk
              cases ok_inj walk
              obtain ⟨more,h13,so3⟩ := wants_step (e := e') (k := kind') so2 (a' := a3) (b' := b3) (by
                rw [h10,bind_ok]; simp only [Bool.false_eq_true,ite_false,h11,bind_ok,ite_true]; exact h12)
              exact last h13 so3
            | false =>
              cases ok_inj walk
              obtain ⟨more,h13,so3⟩ := wants_step (e := e') (k := kind') so2 (a' := a2) (b' := b2) (by
                rw [h10,bind_ok]; simp only [Bool.false_eq_true,ite_false,h11,bind_ok])
              exact last h13 so3
end

/-- `OrderedRecord` claims this name for the member. -/
def Claims (p : Name × Kind) (n : Std.Usize) : Prop := p.1.key = ok n ∧ (p.1.multi = ok true ∨ (p.1.dup = ok true ∧ p.2 = .Weak))

private theorem if_iff {α : Type} {P Q : Prop} {i : Decidable P} {j : Decidable Q} (h : P ↔ Q) {a b : α} : (if P then a else b) = if Q then a else b := by
  by_cases p : P
  · rw [ite_eq_left p,ite_eq_left (h.mp p)]
  · rw [ite_eq_right p,ite_eq_right (fun q => p (h.mpr q))]

omit [Calls σ] in
/-- After all definitions of a member: the visit and the archive have its names, and each name that it claims has a provider, the first one. -/
theorem member_exact {r : Record} {c c' : Chosen (σ := σ)} {d d' : Names} {es : List (Name × Kind)} (fine : ScanNames.Fine d)
    (all : Wrotes bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet r c d es c' d') :
    ScanNames.Fine d' ∧ (∀ n, ScanNames.Has d' n ↔ ScanNames.Has d n ∨ ∃ p ∈ es, ∃ key : Std.Usize, p.1.key = ok key ∧ key.val = n) ∧
    (∀ x, x ∈ c'.walked.keys ↔ x ∈ c.walked.keys ∨ (x.2 = r.archive ∧ ∃ p ∈ es, p.1.key = ok x.1 ∧ p.1.dup = ok true)) ∧
    (∀ n, ClaimStep.got c' n = match ClaimStep.got c n with
      | some v => some v
      | none => open Classical in if ∃ p ∈ es, Claims p n then some (r.member,r.claim) else none) ∧
    (c'.contested = c.contested ∨ c'.contested.1 = true) := by
  induction all with
  | nil => exact ⟨fine,by simp,by simp,fun n => by cases ClaimStep.got c n <;> simp,.inl rfl⟩
  | @snoc l c1 d1 c2 d2 e k _ step ih =>
    obtain ⟨f1,names1,walks1,got1,con1⟩ := ih
    obtain ⟨⟨key,twice,several,h1,h2,h3,claims,⟨b,ins⟩,walks⟩⟩ := record_exact step
    obtain ⟨f2,names⟩ := ScanNames.insert_exact f1 ins
    refine ⟨f2,fun n => ?_,fun x => ?_,fun n => ?_,?_⟩
    · rw [names n,names1 n]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,h1,Result.ok.injEq,exists_eq_left']
      constructor
      · rintro (h | h | h); exacts [.inr (.inr h.symm),.inl h,.inr (.inl h)]
      · rintro (h | h | h); exacts [.inr (.inl h),.inr (.inr h),.inl h.symm]
    · rw [walks x,walks1 x]
      simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left,h1,h2,Result.ok.injEq]
      obtain ⟨u,v⟩ := x
      simp only [Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨h,g⟩) | ⟨rfl,rfl,rfl⟩); exacts [.inl h,.inr ⟨h,.inl g⟩,.inr ⟨rfl,.inr ⟨rfl,rfl⟩⟩]
      · rintro (h | ⟨h,g | ⟨rfl,rfl⟩⟩); exacts [.inl (.inl h),.inl (.inr ⟨h,g⟩),.inr ⟨rfl,rfl,h⟩]
    · have mine : Claims (e,k) n ↔ key = n ∧ (several = true ∨ (twice = true ∧ k = .Weak)) := by
        unfold Claims; simp only [h1,h2,h3,Result.ok.injEq]
      have more : (∃ p ∈ l ++ [(e,k)], Claims p n) ↔ (∃ p ∈ l, Claims p n) ∨ Claims (e,k) n := by
        simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
      have before := got1 n
      split at claims
      · rename_i yes
        rw [claims.1 n]
        by_cases same : n = key
        · subst same
          rw [ite_eq_left rfl,before]
          cases ClaimStep.got c n with
          | some v => rfl
          | none =>
            dsimp only
            rw [ite_eq_left (more.mpr (.inr (mine.mpr ⟨rfl,yes⟩)))]
            split <;> rfl
        · rw [ite_eq_right same,before]
          have : ¬Claims (e,k) n := fun h => same (mine.mp h).1.symm
          cases ClaimStep.got c n with
          | some v => rfl
          | none => exact if_iff (more.trans (or_iff_left this)).symm
      · rename_i no
        have : ClaimStep.got c2 n = ClaimStep.got c1 n := by unfold ClaimStep.got; rw [claims.1]
        have that : ¬Claims (e,k) n := fun h => no (mine.mp h).2
        rw [this,before]
        cases ClaimStep.got c n with
        | some v => rfl
        | none => exact if_iff (more.trans (or_iff_left that)).symm
    · split at claims
      · rcases claims.2 with ⟨_,h⟩ | h
        · rw [h]; exact con1
        · exact .inr h
      · rw [claims.2]; exact con1

#print axioms record_exact
#print axioms written_exact
#print axioms member_exact
end ScanRecord
