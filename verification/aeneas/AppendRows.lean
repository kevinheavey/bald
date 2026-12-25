import DrainRun

/-! What the drain queues for a loaded member, on the Rust that ships.
`append_rows` goes through the rows of the member that it gets, and adds to the queue what
`Appended` says. Three things are assumed. The rows give the strong references of the file in order
(`Reads`). No name is defined later in a group (`group_shadow`). `note_defined` reports no
contested name (`Quiet`); it does so through an atomic, which the translation does not show. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open LinkResolve (Object Demand Owners)
namespace AppendRows
open DrainRun
open SeedNeeds (Table Entry)
variable {σ : Type} [Foreign σ] [Calls σ]

theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

theorem push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

theorem loop_ok {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | .cont z => loop body z = ok y | .done w => w = y := by
  rw [loop.eq_1] at h
  obtain ⟨c,run,rest⟩ := bound h
  refine ⟨c,run,?_⟩
  cases c with
  | cont z => exact rest
  | done w => simpa using rest

abbrev Symbol := bald_input_facts.member.LazySym
abbrev Causes := alloc.vec.Vec ((Slice Std.U8) × bald_resolve_extract_types.WhyReferrer)

section
variable {R I : Type} (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (rows : core.iter.traits.iterator.Iterator I Std.Usize)

/-- One step of the loop. Its translation takes the claims field by field. -/
def body (t : Table) (c : bald_resolve_extract_chosen.Chosen (σ := σ)) := bald_resolve_extract_symbols.append_rows_loop.body false names rows t
  c.shared_commons c.reasons c.causal_only c.triggers c.read_at c.library_passes c.drawing c.followed c.released_late c.missed_late c.released_needed c.load_at c.restart_on_conflict c.map_walk c.group_passes c.weak_definers c.weak_pairs c.weak_order c.providers c.contested c.order c.lld_frontiers c.lld_omit_member_causes c.lld_picks c.lld_conflict c.last_lld_load c.lld_shadowed c.walked c.drains c.seeds c.redefined c.unproved c.sweeps c.group_shadows c.visit c.strong_definers

/-- The iterator gives these rows and ends. -/
inductive Gives : I → List Std.Usize → Prop
  | none {i i'} : rows.next i = ok (none,i') → Gives i []
  | some {i i' r rs} : rows.next i = ok (some r,i') → Gives i' rs → Gives i (r :: rs)

/-- The object hides the reference in this row, so a shared library cannot serve it. -/
def Hides (metadata : Slice bald_input_facts.member.GsymMeta) (r : Std.Usize) : Prop :=
  ∃ m, metadata.val[r.val]? = some m ∧ m.flags &&& bald_input_facts.member.GsymMeta.LOCAL_REFERENCE ≠ 0#u32

/-- What one strong reference adds. -/
def One (t : Table) (chosen : bald_resolve_extract_chosen.Chosen (σ := σ)) (flags : Slice Bool) (metadata : Slice bald_input_facts.member.GsymMeta) (r : Std.Usize) (i : Std.Usize) (e : Name) (qs : List Entry) : Prop :=
  ∃ F : Type, ∃ inst : core.ops.function.FnOnce F Unit Bool, ∃ hidden b, (¬Hides metadata r → inst.call_once hidden () = ok false) ∧ bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok b ∧
    if b then bald_resolve_extract_chosen.Chosen.group_shadow inst chosen t.order e i hidden = ok true ∧ qs = [] ∨
      ∃ r, bald_resolve_extract_queue.QueueEntry.from_member t e i flags false = ok r ∧ qs = r.toList
    else qs = []

theorem reference {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize} {flags : Slice Bool}
    {symbols : Slice Symbol} {metadata resolved fi} {it it' : I} {entries : alloc.vec.Vec Entry} {causes : Causes} {r : Std.Usize} {spelt e c}
    (next : rows.next it = ok (some r,it')) (symbol : Slice.index_usize symbols r = ok (.StrongUndef spelt)) (entry : Slice.index_usize resolved r = ok (some e))
    (run : body names rows t chosen rename why i flags symbols metadata resolved fi it entries causes = ok c) :
    ∃ entries' causes' qs, c = .cont (it',entries',causes') ∧ entries'.val = entries.val ++ qs ∧ One t chosen flags metadata r i e qs := by
  unfold body bald_resolve_extract_symbols.append_rows_loop.body at run
  simp only [next,bind_ok] at run
  replace run := bound run
  obtain ⟨s,hs,run⟩ := run
  rw [symbol] at hs; cases ok_inj hs
  replace run := bound run
  obtain ⟨o,ho,run⟩ := run
  rw [entry] at ho; cases ok_inj ho
  simp only [Bool.false_eq_true,ite_false,not_false_eq_true,ite_true] at run
  replace run := bound run
  obtain ⟨u,unmet,run⟩ := run
  replace run := bound run
  obtain ⟨d,_,run⟩ := run
  replace run := bound run
  obtain ⟨j,hj,run⟩ := run
  clear hs ho
  have shown {R' I' : Type} (names' : core.ops.function.Fn R' (Slice Std.U8) (Option (Slice Std.U8))) (rows' : core.iter.traits.iterator.Iterator I' Std.Usize) (no : ¬Hides metadata r) :
      (bald_resolve_extract_symbols.append_rows.closure_1.Insts.CoreOpsFunctionFnOnceTupleBool false names' rows').call_once (metadata,r) () = ok false := by
    have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) metadata r = ok metadata.val[r.val]? := rfl
    refine (Straight.pass (x := (false,(metadata,r))) ((Straight.pass (x := false) ((Straight.pass got _).trans ?_) _).trans rfl) _).trans rfl
    cases h : metadata.val[r.val]? with
    | none => rfl
    | some m =>
      have zero : m.flags &&& bald_input_facts.member.GsymMeta.LOCAL_REFERENCE = 0#u32 := by
        by_contra ne; exact no ⟨m,h,ne⟩
      show (do let i ← lift (m.flags &&& bald_input_facts.member.GsymMeta.LOCAL_REFERENCE); ok (i != 0#u32)) = ok false
      rw [zero]
      exact (Straight.pass (x := 0#u32) rfl _).trans rfl
  have same : j = it' := by
    split at hj
    · replace hj := bound hj
      obtain ⟨b,_,hj⟩ := hj
      replace hj := bound hj
      obtain ⟨_,_,hj⟩ := hj
      exact (ok_inj hj).symm
    · exact (ok_inj hj).symm
  subst same
  cases u with
  | false =>
    refine ⟨entries,causes,[],?_,by simp,_,_,_,false,shown _ _,unmet,by simp⟩
    simp only [Bool.false_eq_true,ite_false] at run
    replace run := bound run
    obtain ⟨m,_,run⟩ := run
    split at run
    · replace run := bound run
      obtain ⟨_,_,run⟩ := run
      exact (ok_inj run).symm
    · exact (ok_inj run).symm
  | true =>
    simp only [ite_true] at run
    replace run := bound run
    obtain ⟨so,hso,run⟩ := run
    cases ok_inj (show ok t.order = ok so from hso)
    replace run := bound run
    obtain ⟨b,shadow,run⟩ := run
    cases b with
    | true =>
      simp only [ite_true] at run
      exact ⟨entries,causes,[],(ok_inj run).symm,by simp,_,_,_,true,shown _ _,unmet,by simp only [ite_true]; exact .inl ⟨shadow,trivial⟩⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok] at run
      replace run := bound run
      obtain ⟨q,made,run⟩ := run
      have one (qs : List Entry) (e' : qs = q.toList) : One t chosen flags metadata r i e qs :=
        ⟨_,_,_,true,shown _ _,unmet,by simp only [ite_true]; exact .inr ⟨q,made,e'⟩⟩
      cases q with
      | none => exact ⟨entries,causes,[],(ok_inj run).symm,by simp,one _ rfl⟩
      | some q =>
        replace run := bound run
        obtain ⟨more,pushed,run⟩ := run
        have added : more.val = entries.val ++ [q] := push_val pushed
        split at run
        · replace run := bound run
          obtain ⟨_,_,run⟩ := run
          replace run := bound run
          obtain ⟨_,_,run⟩ := run
          replace run := bound run
          obtain ⟨_,_,run⟩ := run
          exact ⟨more,_,[q],(ok_inj run).symm,added,one _ rfl⟩
        · exact ⟨more,_,[q],(ok_inj run).symm,added,one _ rfl⟩

/-- A row that asks for nothing. -/
def Silent : Symbol → Prop
  | .StrongUndef _ | .Common _ => False
  | _ => True

theorem silent {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize} {flags : Slice Bool}
    {symbols : Slice Symbol} {metadata resolved fi} {it it' : I} {entries : alloc.vec.Vec Entry} {causes : Causes} {r : Std.Usize} {x o c}
    (next : rows.next it = ok (some r,it')) (symbol : Slice.index_usize symbols r = ok x) (quiet : Silent x) (entry : Slice.index_usize resolved r = ok o)
    (run : body names rows t chosen rename why i flags symbols metadata resolved fi it entries causes = ok c) :
    c = .cont (it',entries,causes) := by
  unfold body bald_resolve_extract_symbols.append_rows_loop.body at run
  simp only [next,bind_ok] at run
  replace run := bound run
  obtain ⟨s,hs,run⟩ := run
  rw [symbol] at hs; cases ok_inj hs
  replace run := bound run
  obtain ⟨u,hu,run⟩ := run
  rw [entry] at hu; cases ok_inj hu
  simp only [Bool.false_eq_true,ite_false] at run
  cases x with
  | StrongUndef _ | Common _ => exact quiet.elim
  | WeakUndef _ | Def _ | StrongDef _ => exact (ok_inj run).symm

/-- The rows give the strong references of the file, in order. No row is a tentative definition.
If the file hides a reference, no shared library defines the name. -/
inductive Reads (a : Archives) (symbols : Slice Symbol) (metadata : Slice bald_input_facts.member.GsymMeta) (resolved : Slice (Option Name)) : List Std.Usize → List Demand → Prop
  | nil : Reads a symbols metadata resolved [] []
  | skip {r rs ds x o} : Slice.index_usize symbols r = ok x → Silent x → Slice.index_usize resolved r = ok o →
      Reads a symbols metadata resolved rs ds → Reads a symbols metadata resolved (r :: rs) ds
  | ask {r rs d ds} {spelt : Slice Std.U8} : Slice.index_usize symbols r = ok (.StrongUndef spelt) →
      Slice.index_usize resolved r = ok (a.entry d.ref.key) → (Hides metadata r → ∀ e, a.entry d.ref.key = some e → SeedNeeds.Unshared a.base e) →
      Reads a symbols metadata resolved rs ds → Reads a symbols metadata resolved (r :: rs) (d :: ds)

/-- `note_defined` reports nothing for this name. -/
def Quiet (a : Archives) (t : Table) (own : Owners) (i : Std.Usize) (o : Object) (d : Demand) : Prop :=
  ∀ e, a.entry d.ref.key = some e → ProviderPick.several e = true → ∀ m c, own d.ref.key = some (m,c) →
    (∃ n, t.pick e i = ok n ∧ a.member (ProviderPick.number n) = some m) ∨ Back a m o

/-- The loop, from any point. -/
theorem loop_exact {a : Archives} {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize}
    {flags : Slice Bool} {own : Owners} {o : Object} {symbols : Slice Symbol} {metadata resolved fi}
    (open_ : ∀ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) e (h : F),
      bald_resolve_extract_chosen.Chosen.group_shadow inst chosen t.order e i h ≠ ok true) :
    ∀ {list : List Std.Usize} {it : I} {ds : List Demand} {entries : alloc.vec.Vec Entry} {causes : Causes} {y}, Gives rows it list →
      Reads a symbols metadata resolved list ds → (∀ d ∈ ds, ∀ e, a.entry d.ref.key = some e → SeedNeeds.Unshared a.base e → SeedNeeds.Unshared t e) → (∀ d ∈ ds, Quiet a t own i o d) →
      loop (fun (it,entries,causes) => body names rows t chosen rename why i flags symbols metadata
        resolved fi it entries causes) (it,entries,causes) = ok y →
      ∃ entries' causes' qs, y = (.Ok (),causes',entries') ∧ entries'.val = entries.val ++ qs.map Slot.entry ∧ Appended a t flags own i o ds qs := by
  intro list
  induction list with
  | nil =>
    intro it ds entries causes y gives reads _ _ run
    cases gives with | none next =>
    cases reads
    obtain ⟨c,one,rest⟩ := loop_ok run
    dsimp only at one
    unfold body bald_resolve_extract_symbols.append_rows_loop.body at one
    simp only [next,bind_ok] at one
    cases ok_inj one
    exact ⟨entries,causes,[],rest.symm,by simp,.nil⟩
  | cons r rs ih =>
    intro it ds entries causes y gives reads shared quiet run
    cases gives with | @some _ it' _ _ next more =>
    obtain ⟨c,one,rest⟩ := loop_ok run
    dsimp only at one
    cases reads with
    | skip symbol silent_ entry reads =>
      cases silent names rows next symbol silent_ entry one
      exact ih more reads shared quiet rest
    | @ask _ _ d ds spelt symbol entry hides reads =>
      cases found : a.entry d.ref.key with
      | none =>
        rw [found] at entry
        have e : c = .cont (it',entries,causes) := by
          unfold body bald_resolve_extract_symbols.append_rows_loop.body at one
          simp only [next,bind_ok] at one
          replace one := bound one
          obtain ⟨s,hs,one⟩ := one
          rw [symbol] at hs; cases ok_inj hs
          replace one := bound one
          obtain ⟨u,hu,one⟩ := one
          rw [entry] at hu; cases ok_inj hu
          simp only [Bool.false_eq_true,ite_false] at one
          exact (ok_inj one).symm
        cases e
        obtain ⟨entries',causes',qs,e,all,adds⟩ := ih more reads (fun d m => shared d (by simp [m])) (fun d m => quiet d (by simp [m])) rest
        exact ⟨entries',causes',qs,e,all,.cons (qs := []) (by unfold Appends; rw [found]) adds⟩
      | some e =>
        rw [found] at entry
        obtain ⟨entries1,causes1,new,rfl,grown,F,inst,hidden,b,shown,unmet,what⟩ := reference names rows next symbol entry one
        obtain ⟨entries',causes',qs,e',all,adds⟩ := ih more reads (fun d m => shared d (by simp [m])) (fun d m => quiet d (by simp [m])) rest
        refine ⟨entries',causes',new.map (⟨o,d,·⟩) ++ qs,e',by rw [all,grown]; simp [Function.comp_def],.cons ?_ adds⟩
        unfold Appends
        rw [found]
        refine ⟨F,inst,hidden,b,?_,unmet,?_⟩
        · by_cases h : Hides metadata r
          · exact .inl (shared _ (by simp) _ found (hides h e found))
          · exact .inr (shown h)
        cases b with
        | true =>
          simp only [ite_true] at what ⊢
          rcases what with ⟨shadow,_⟩ | ⟨res,made,e⟩
          · exact (open_ F inst _ hidden shadow).elim
          · exact ⟨res,made,by rw [e]⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at what ⊢
          exact ⟨by rw [what]; rfl,quiet d (by simp) e found⟩

/-- **What `append_rows` adds to the queue is what the model of the drain adds.** -/
theorem rows_exact {a : Archives} {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize}
    {flags : Slice Bool} {own : Owners} {o : Object} {symbols : Slice Symbol} {metadata resolved} {it : I} {list : List Std.Usize}
    {entries : alloc.vec.Vec Entry} {causes : Causes} {y} (gives : Gives rows it list) (reads : Reads a symbols metadata resolved list (hard o))
    (open_ : ∀ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) e (h : F),
      bald_resolve_extract_chosen.Chosen.group_shadow inst chosen t.order e i h ≠ ok true)
    (shared : ∀ d ∈ hard o, ∀ e, a.entry d.ref.key = some e → SeedNeeds.Unshared a.base e → SeedNeeds.Unshared t e) (quiet : ∀ d ∈ hard o, Quiet a t own i o d)
    (run : bald_resolve_extract_symbols.append_rows false names rows t chosen (symbols,metadata,resolved) it rename why i flags entries causes = ok y) :
    ∃ entries' causes' qs, y = (.Ok (),causes',entries') ∧ entries'.val = entries.val ++ qs.map Slot.entry ∧
      Appended a t flags own i o (hard o) qs := by
  unfold bald_resolve_extract_symbols.append_rows at run
  replace run := bound run
  obtain ⟨fi,_,run⟩ := run
  exact loop_exact names rows open_ gives reads shared quiet run
end
#print axioms rows_exact
end AppendRows
