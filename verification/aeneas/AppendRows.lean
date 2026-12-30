import DrainRun

/-! What the drain queues for a loaded member, on the Rust that ships.
`append_rows` goes through the rows of the member that it gets, and adds to the queue what
`Appended` says. Three things are assumed. The rows give the strong references of the file in order
(`Reads`). `note_defined` reports no contested name (`Quiet`); it does so through an atomic, which the translation does not show.
A name that a later file of a group defines (`group_shadow`) can be left out (`rows_thin`). -/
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
    if b then ∃ sh, bald_resolve_extract_chosen.Chosen.group_shadow inst chosen t.order e i hidden = ok sh ∧
      if sh then qs = [] else ∃ r, bald_resolve_extract_queue.QueueEntry.from_member t e i flags false = ok r ∧ qs = r.toList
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
      exact ⟨entries,causes,[],(ok_inj run).symm,by simp,_,_,_,true,shown _ _,unmet,by simp only [ite_true]; exact ⟨true,shadow,by simp⟩⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,bind_ok] at run
      replace run := bound run
      obtain ⟨q,made,run⟩ := run
      have one (qs : List Entry) (e' : qs = q.toList) : One t chosen flags metadata r i e qs :=
        ⟨_,_,_,true,shown _ _,unmet,by simp only [ite_true]; exact ⟨false,shadow,by simpa using ⟨q,made,e'⟩⟩⟩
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
  /-- Bald took the entry away, since a file behind the archive serves the reference (`DsoShadows::hides`). -/
  | cut {r rs ds} {spelt : Slice Std.U8} : Slice.index_usize symbols r = ok (.StrongUndef spelt) → Slice.index_usize resolved r = ok none →
      Reads a symbols metadata resolved rs ds → Reads a symbols metadata resolved (r :: rs) ds

/-- `es` has the elements of `ds` in order, but for some with `H`. The others have `K`. -/
inductive Thin {T : Type} (K H : T → Prop) : List T → List T → Prop
  | nil : Thin K H [] []
  | keep {d ds es} : K d → Thin K H ds es → Thin K H (d :: ds) (d :: es)
  | cut {d ds es} : H d → Thin K H ds es → Thin K H (d :: ds) es

theorem Thin.all {T : Type} {K : T → Prop} : ∀ {ds : List T}, (∀ d ∈ ds, K d) → ∀ {H}, Thin K H ds ds
  | [], _, _ => .nil
  | _ :: _, h, _ => .keep (h _ (by simp)) (all fun d m => h d (by simp [m]))

theorem Thin.same {T : Type} {K H : T → Prop} {ds es : List T} (h : Thin K H ds es) (no : ∀ d ∈ ds, ¬H d) : es = ds := by
  induction h with
  | nil => rfl
  | keep _ _ ih => rw [ih fun d m => no d (by simp [m])]
  | cut c _ _ => exact (no _ (by simp) c).elim

theorem Thin.imp {T : Type} {K K' H : T → Prop} (f : ∀ d, K d → K' d) {ds es : List T} (h : Thin K H ds es) : Thin K' H ds es := by
  induction h with
  | nil => exact .nil
  | cut c _ ih => exact .cut c ih
  | keep k _ ih => exact .keep (f _ k) ih

theorem Thin.mem {T : Type} {K H : T → Prop} {ds es : List T} (h : Thin K H ds es) : ∀ d ∈ es, d ∈ ds ∧ K d := by
  induction h with
  | nil => simp
  | keep k _ ih =>
    intro d m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨by simp,k⟩
    · exact ⟨by simp [(ih d m).1],(ih d m).2⟩
  | cut _ _ ih => exact fun d m => ⟨by simp [(ih d m).1],(ih d m).2⟩

theorem Thin.trans {T : Type} {K H K' H' : T → Prop} {ds es fs : List T} (h : Thin K H ds es) (h' : Thin K' H' es fs) : Thin (fun d => K d ∧ K' d) (fun d => H d ∨ H' d) ds fs := by
  induction h generalizing fs with
  | nil => cases h'; exact .nil
  | cut c _ ih => exact .cut (.inl c) (ih h')
  | keep k _ ih =>
    cases h' with
    | keep k' rest => exact .keep ⟨k,k'⟩ (ih rest)
    | cut c rest => exact .cut (.inr c) (ih rest)

/-- `note_defined` reports nothing for this name. -/
def Quiet (a : Archives) (t : Table) (own : Owners) (i : Std.Usize) (o : Object) (d : Demand) : Prop :=
  ∀ e, a.entry d.ref.key = some e → ProviderPick.several e = true → ∀ m c, own d.ref.key = some (m,c) →
    (∃ n, t.pick e i = ok n ∧ a.member (ProviderPick.number n) = some m) ∨ Back a m o

/-- The file hides a reference to this name, so only an object can define it. -/
def Local (a : Archives) (metadata : Slice bald_input_facts.member.GsymMeta) (resolved : Slice (Option Name)) (d : Demand) : Prop :=
  ∃ r, Hides metadata r ∧ Slice.index_usize resolved r = ok (a.entry d.ref.key)

/-- `append_rows` asked `group_shadow` about the reference, and this was the answer. `inst` tells whether the file hides the reference. -/
def Told (a : Archives) (t : Table) (chosen : bald_resolve_extract_chosen.Chosen (σ := σ)) (i : Std.Usize) (metadata : Slice bald_input_facts.member.GsymMeta)
    (resolved : Slice (Option Name)) (answer : Bool) (d : Demand) : Prop :=
  ∃ e, a.entry d.ref.key = some e ∧ ∃ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) (hidden : F),
    (inst.call_once hidden () = ok false ∨ Local a metadata resolved d) ∧ bald_resolve_extract_chosen.Chosen.group_shadow inst chosen t.order e i hidden = ok answer

/-- Nobody asked, since no archive has the name or a file has defined it. -/
def Unasked (a : Archives) (t : Table) (d : Demand) : Prop :=
  ∀ e, a.entry d.ref.key = some e → ∃ (F : Type) (inst : core.ops.function.FnOnce F Unit Bool) (hidden : F),
    (SeedNeeds.Unshared t e ∨ inst.call_once hidden () = ok false) ∧ bald_resolve_lazy_table.EntryRef.unmet inst e t hidden = ok false

/-- The loop, from any point. -/
theorem loop_thin {a : Archives} {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize}
    {flags : Slice Bool} {own : Owners} {o : Object} {symbols : Slice Symbol} {metadata resolved fi}
    :
    ∀ {list : List Std.Usize} {it : I} {ds : List Demand} {entries : alloc.vec.Vec Entry} {causes : Causes} {y}, Gives rows it list →
      Reads a symbols metadata resolved list ds → (∀ d ∈ ds, ∀ e, a.entry d.ref.key = some e → SeedNeeds.Unshared a.base e → SeedNeeds.Unshared t e) → (∀ d ∈ ds, Quiet a t own i o d) →
      loop (fun (it,entries,causes) => body names rows t chosen rename why i flags symbols metadata
        resolved fi it entries causes) (it,entries,causes) = ok y →
      ∃ entries' causes' qs es, y = (.Ok (),causes',entries') ∧ entries'.val = entries.val ++ qs.map Slot.entry ∧
        Thin (fun d => Unasked a t d ∨ Told a t chosen i metadata resolved false d) (Told a t chosen i metadata resolved true) ds es ∧ Appended a t flags own i o es qs := by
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
    exact ⟨entries,causes,[],[],rest.symm,by simp,.nil,.nil⟩
  | cons r rs ih =>
    intro it ds entries causes y gives reads shared quiet run
    have gone {it' : I} {spelt : Slice Std.U8} {c} (next : rows.next it = ok (some r,it')) (symbol : Slice.index_usize symbols r = ok (.StrongUndef spelt))
        (entry : Slice.index_usize resolved r = ok none) (one : body names rows t chosen rename why i flags symbols metadata resolved fi it entries causes = ok c) : c = .cont (it',entries,causes) := by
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
    cases gives with | @some _ it' _ _ next more =>
    obtain ⟨c,one,rest⟩ := loop_ok run
    dsimp only at one
    cases reads with
    | skip symbol silent_ entry reads =>
      cases silent names rows next symbol silent_ entry one
      exact ih more reads shared quiet rest
    | cut symbol entry reads =>
      cases gone next symbol entry one
      exact ih more reads shared quiet rest
    | @ask _ _ d ds spelt symbol entry hides reads =>
      cases found : a.entry d.ref.key with
      | none =>
        rw [found] at entry
        cases gone next symbol entry one
        obtain ⟨entries',causes',qs,es,e,all,thin,adds⟩ := ih more reads (fun d m => shared d (by simp [m])) (fun d m => quiet d (by simp [m])) rest
        exact ⟨entries',causes',qs,d :: es,e,all,.keep (.inl fun e h => by rw [found] at h; cases h) thin,.cons (qs := []) (by unfold Appends; rw [found]) adds⟩
      | some e =>
        rw [found] at entry
        obtain ⟨entries1,causes1,new,rfl,grown,F,inst,hidden,b,shown,unmet,what⟩ := reference names rows next symbol entry one
        obtain ⟨entries',causes',qs,es,e',all,thin,adds⟩ := ih more reads (fun d m => shared d (by simp [m])) (fun d m => quiet d (by simp [m])) rest
        have own_ : SeedNeeds.Unshared t e ∨ inst.call_once hidden () = ok false := by
          by_cases h : Hides metadata r
          · exact .inl (shared _ (by simp) _ found (hides h e found))
          · exact .inr (shown h)
        have lane : inst.call_once hidden () = ok false ∨ Local a metadata resolved d := by
          by_cases h : Hides metadata r
          · exact .inr ⟨r,h,by rw [found]; exact entry⟩
          · exact .inl (shown h)
        cases b with
        | true =>
          simp only [ite_true] at what
          obtain ⟨sh,shadow,what⟩ := what
          cases sh with
          | true =>
            simp only [ite_true] at what
            subst what
            exact ⟨entries',causes',qs,es,e',by rw [all,grown]; simp,.cut ⟨e,found,F,inst,hidden,lane,shadow⟩ thin,adds⟩
          | false =>
            simp only [Bool.false_eq_true,ite_false] at what
            obtain ⟨res,made,e⟩ := what
            refine ⟨entries',causes',new.map (⟨o,d,·⟩) ++ qs,d :: es,e',by rw [all,grown]; simp [Function.comp_def],.keep (.inr ⟨_,found,F,inst,hidden,lane,shadow⟩) thin,.cons ?_ adds⟩
            unfold Appends
            rw [found]
            exact ⟨F,inst,hidden,true,own_,unmet,by simp only [ite_true]; exact ⟨res,made,by rw [e]⟩⟩
        | false =>
          simp only [Bool.false_eq_true,ite_false] at what
          refine ⟨entries',causes',new.map (⟨o,d,·⟩) ++ qs,d :: es,e',by rw [all,grown]; simp [Function.comp_def],
            .keep (.inl fun e' h => by rw [found] at h; cases h; exact ⟨F,inst,hidden,own_,unmet⟩) thin,.cons ?_ adds⟩
          unfold Appends
          rw [found]
          refine ⟨F,inst,hidden,false,own_,unmet,?_⟩
          simp only [Bool.false_eq_true,ite_false]
          exact ⟨by rw [what]; rfl,quiet d (by simp) e found⟩

/-- **What `append_rows` adds to the queue**, for the references `ds` that the rows have. It leaves out those for which `group_shadow` says so. -/
theorem rows_thin {a : Archives} {t : Table} {chosen : bald_resolve_extract_chosen.Chosen (σ := σ)} {rename : R} {why : Bool} {i : Std.Usize}
    {flags : Slice Bool} {own : Owners} {o : Object} {symbols : Slice Symbol} {metadata resolved} {it : I} {list : List Std.Usize} {ds : List Demand}
    {entries : alloc.vec.Vec Entry} {causes : Causes} {y} (gives : Gives rows it list) (reads : Reads a symbols metadata resolved list ds)
    (shared : ∀ d ∈ ds, ∀ e, a.entry d.ref.key = some e → SeedNeeds.Unshared a.base e → SeedNeeds.Unshared t e) (quiet : ∀ d ∈ ds, Quiet a t own i o d)
    (run : bald_resolve_extract_symbols.append_rows false names rows t chosen (symbols,metadata,resolved) it rename why i flags entries causes = ok y) :
    ∃ entries' causes' qs es, y = (.Ok (),causes',entries') ∧ entries'.val = entries.val ++ qs.map Slot.entry ∧
      Thin (fun d => Unasked a t d ∨ Told a t chosen i metadata resolved false d) (Told a t chosen i metadata resolved true) ds es ∧ Appended a t flags own i o es qs := by
  unfold bald_resolve_extract_symbols.append_rows at run
  replace run := bound run
  obtain ⟨fi,_,run⟩ := run
  exact loop_thin names rows gives reads shared quiet run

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
  obtain ⟨entries',causes',qs,es,e,all,thin,adds⟩ := rows_thin names rows gives reads shared quiet run
  cases thin.same fun d _ ⟨e,_,F,inst,h,_,shadow⟩ => open_ F inst e h shadow
  exact ⟨entries',causes',qs,e,all,adds⟩
end
#print axioms rows_exact
#print axioms rows_thin
end AppendRows
