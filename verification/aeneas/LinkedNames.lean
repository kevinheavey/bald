import BindStates

/-! What Bald binds an ordinary name to if no object defines it, for every kind of x86-64 output: what the libraries offer, if other modules
can see the name. This says nothing about names that the linker can define itself, such as `_end` and `__start_x`. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
universe u
open bald_resolve_types (Global Definition)
open NameBytes (bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ] {S : Type u} {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

/-- Follow each branch of a run. -/
local macro "walk" ran:ident : tactic => `(tactic|
  repeat' first
    | (split at $ran:ident)
    | (with_reducible have more := passed $ran:ident
       clear $ran:ident
       obtain ⟨x,step,$ran:ident⟩ := more
       try obtain ⟨_,_⟩ : _ × _ := x
       try simp only [uncurry] at $ran:ident))

/-- No linker defines this name itself. -/
def Ordinary (g : Global (σ := σ)) : Prop := ∀ n, bald_resolve_types.Global.impl.name g = ok n → ¬ Reserved (bytes n)

/-- The global with which Bald asks the libraries. LLD drops the reference of a weak definition that was lost with its group. -/
def Asked (rules : bind.Rules) (g h : Global (σ := σ)) : Prop := h = g ∨ rules.symbols.ld_lld = true ∧ h = {g with strong := 0#u32}

/-- An ordinary name goes straight to `import`. -/
theorem bind_ordinary (usual : Usual rules) {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'} (ordinary : Ordinary g)
    (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) :
    ∃ n h t, bald_resolve_types.Global.impl.name g = ok n ∧ Asked rules g h ∧ Reached inst s t ∧ bind.import inst rules t at_ index h out = ok (g',out',s') := by
  obtain ⟨t,start_,ran⟩ := passed ran
  obtain ⟨h,asked,rfl⟩ : ∃ h : Global (σ := σ), Asked rules g h ∧
      t = (h.name,h.strong,h.def,h.rank,h.undef_type,h.visibility,h.tls,h.lost_copy,h.version_alias,h.variant_cc,h.unique) := by
    cases lld : rules.symbols.ld_lld with
    | false => simp only [lld,Bool.false_eq_true,ite_false] at start_; exact ⟨g,.inl rfl,(equal start_).symm⟩
    | true =>
      simp only [lld,ite_true] at start_
      repeat' first
        | (split at start_)
        | (with_reducible have more := passed start_
           clear start_
           obtain ⟨x,step,start_⟩ := more)
      all_goals first
        | exact ⟨g,.inl rfl,(equal start_).symm⟩
        | exact ⟨{g with strong := 0#u32},.inr ⟨lld,rfl⟩,by cases equal step; exact (equal start_).symm⟩
  simp only [uncurry] at ran
  change Std.bind (bald_resolve_types.Global.impl.name h) _ = _ at ran
  obtain ⟨n,named,ran⟩ := passed ran
  have own : bald_resolve_types.Global.impl.name g = ok n := by
    rcases asked with rfl | ⟨_,rfl⟩
    · exact named
    · exact named
  have plain : ¬ Reserved (bytes n) := ordinary n own
  obtain ⟨⟨b,s1⟩,first_,ran⟩ := passed ran
  simp only [uncurry] at ran
  cases b with
  | true => exact absurd (image usual first_).1 plain
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨r,second,ran⟩ := passed ran
    have reached : Reached inst s r.2.2 := (image_reached first_).trans (section_reached (b := r.1) (g' := r.2.1) second)
    have none_ : r = (false,h,r.2.2) := by
      obtain ⟨m,again,second⟩ := passed second
      obtain rfl : n = m := equal (named.symm.trans again)
      obtain ⟨o,target,second⟩ := passed second
      cases o with
      | none => rw [← equal second]
      | some r => exact absurd (marker target) plain
    rw [none_] at ran
    simp only [uncurry,Bool.false_eq_true,ite_false] at ran
    obtain ⟨m,again,ran⟩ := passed ran
    obtain rfl : n = m := equal (named.symm.trans again)
    obtain ⟨⟨o,s3⟩,third,ran⟩ := passed ran
    simp only [uncurry] at ran
    cases o with
    | some r => exact absurd (spelled third) plain
    | none =>
      obtain ⟨⟨b,s4⟩,fourth,ran⟩ := passed ran
      simp only [uncurry] at ran
      cases b with
      | true => exact absurd fourth (mapped usual)
      | false =>
        simp only [Bool.false_eq_true,ite_false] at ran
        obtain ⟨⟨b,s5⟩,fifth,ran⟩ := passed ran
        simp only [uncurry] at ran
        cases b with
        | true => exact absurd (sized fifth) plain
        | false => exact ⟨n,h,s5,own,asked,((reached.trans (spelled_reached third)).trans (load_reached fourth)).trans (measures_reached fifth),by simpa using ran⟩

/-- What becomes of a name that no library offers. -/
inductive Open_ (rules : bind.Rules) (g : Global (σ := σ)) : Definition → Prop
  | stays : Open_ rules g g.def
  /-- TLS relaxation should remove every use of `__tls_get_addr` from a program. -/
  | deferred : rules.shared = false → Open_ rules g .DeferredUndef
  /-- A shared object leaves the name to the loader. -/
  | loader {kind weak} : rules.shared = true → Open_ rules g (.Dynamic bald_resolve_types.DynamicSource.UNRESOLVED kind 0#u64 weak)

/-- A visible name gets what the libraries offer, and a hidden one nothing. -/
theorem import_exact (usual : Usual rules) {s s' : S} {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'}
    (ran : bind.import inst rules s at_ index g out = ok (g',out',s')) :
    Kept rules g g' ∧ (g.visibility ≠ 0#u8 → g'.def = g.def) ∧ (g.visibility = 0#u8 → ∃ o t, inst.provided s at_ g = ok (o,t) ∧
      (∀ d, o = some d → g'.def = d) ∧ (o = none → Open_ rules g g'.def)) := by
  obtain ⟨o,_,ran⟩ := passed ran
  simp only [usual.relocatable,Bool.false_eq_true,ite_false] at ran
  have cleared {h k : Global (σ := σ)} (e : bald_resolve_types.Global.set_strong_ref h none = ok k) : k = {h with strong := 0#u32} := (equal e).symm
  have relaxed {n b} (h : bind.relaxes_away rules n = ok b) (yes : b = true) : rules.shared = false := by
    subst yes
    unfold bind.relaxes_away at h
    cases e : rules.shared with
    | false => rfl
    | true => simp [e] at h
  by_cases visible : g.visibility = 0#u8
  · simp only [visible,ite_true] at ran
    obtain ⟨⟨o,t⟩,offered,ran⟩ := passed ran
    simp only [uncurry] at ran
    suffices h : Kept rules g g' ∧ (∀ d, o = some d → g'.def = d) ∧ (o = none → Open_ rules g g'.def) from
      ⟨h.1,fun no => absurd visible no,fun _ => ⟨o,t,offered,h.2⟩⟩
    cases o with
    | some d =>
      suffices h : Kept rules g g' ∧ g'.def = d from ⟨h.1,(fun e is => by cases is; exact h.2),(fun none_ => by cases none_)⟩
      dsimp only at ran
      walk ran
      all_goals (cases equal ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl⟩)
    | none =>
      suffices h : Kept rules g g' ∧ Open_ rules g g'.def from ⟨h.1,(fun e is => by cases is),fun _ => h.2⟩
      dsimp only at ran
      walk ran
      all_goals first
        | (cases equal ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,.stays⟩)
        | (cases equal ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,.loader (by assumption)⟩)
        | (cases equal ran; have := cleared (by assumption); subst this; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inr (by assumption)⟩⟩,.stays⟩)
        | (cases equal ran; have := cleared (by assumption); subst this; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inr (by assumption)⟩⟩,.loader (by assumption)⟩)
        | (cases equal ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,.deferred (relaxed (by assumption) (by assumption))⟩)
  · simp only [visible,ite_false] at ran
    suffices h : Kept rules g g' ∧ g'.def = g.def from ⟨h.1,fun _ => h.2,fun yes => absurd yes visible⟩
    walk ran
    all_goals first
      | (cases equal ran; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩,rfl⟩)
      | (cases equal ran; have := cleared (by assumption); subst this; exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inr (by assumption)⟩⟩,rfl⟩)

/-- The libraries answer by name: `offers` says what they have for one, given the reference that Bald keeps for it. This holds in each
state that they can come to from `start`, so what they are asked before does not matter. `asked` has the name at each place of the list. -/
def Answers (inst : bind.Surroundings (σ := σ) S) (start : S) (asked : Nat → Slice Std.U8 → Prop) (offers : Slice Std.U8 → Std.U32 → Option Definition) : Prop :=
  ∀ s at_ g o t n, Reached inst start s → bald_resolve_types.Global.impl.name g = ok n → asked at_.val n → inst.provided s at_ g = ok (o,t) → o = offers n g.strong

/-- What a link makes of an ordinary name that no object defines. -/
structure Linked (rules : bind.Rules) (offers : Slice Std.U8 → Std.U32 → Option Definition) (g g' : Global (σ := σ)) : Prop where
  kept : Kept rules g g'
  hidden : g.visibility ≠ 0#u8 → g'.def = g.def
  visible : g.visibility = 0#u8 → ∃ n h, bald_resolve_types.Global.impl.name g = ok n ∧ Asked rules g h ∧
    (∀ d, offers n h.strong = some d → g'.def = d) ∧ (offers n h.strong = none → Open_ rules g g'.def)

theorem bind_linked (usual : Usual rules) {asked offers} {start : S} (answers : Answers inst start asked offers) {s s' : S} (from_ : Reached inst start s) {at_ : Std.Usize} {index}
    {g g' : Global (σ := σ)} {out out'} (ordinary : Ordinary g) (place : ∀ n, bald_resolve_types.Global.impl.name g = ok n → asked at_.val n)
    (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) : Linked rules offers g g' := by
  obtain ⟨n,h,t,named,is,reached,ran⟩ := bind_ordinary usual ordinary ran
  obtain ⟨kept,hidden,visible⟩ := import_exact usual ran
  have like : h.def = g.def ∧ h.visibility = g.visibility ∧ h.name = g.name ∧ Kept rules g h := by
    rcases is with rfl | ⟨lld,rfl⟩
    · exact ⟨rfl,rfl,rfl,⟨⟨rfl,rfl,rfl,rfl⟩,.inl rfl⟩⟩
    · exact ⟨rfl,rfl,rfl,⟨⟨rfl,rfl,rfl,rfl⟩,.inr ⟨rfl,.inl lld⟩⟩⟩
  have named' : bald_resolve_types.Global.impl.name h = ok n := by
    simpa only [bald_resolve_types.Global.impl.name,like.2.2.1] using named
  refine ⟨like.2.2.2.trans kept,fun no => (hidden (by rwa [like.2.1])).trans like.1,fun yes => ⟨n,h,named,is,?_⟩⟩
  obtain ⟨o,u,offered,some_,none_⟩ := visible (by rwa [like.2.1])
  have law := answers _ _ _ _ _ n (from_.trans reached) named' (place n named) offered
  refine ⟨fun d is => some_ d (law.trans is),fun is => ?_⟩
  have := none_ (law.trans is)
  generalize g'.def = d at this ⊢
  cases this with
  | stays => rw [like.1]; exact .stays
  | deferred e => exact .deferred e
  | loader e => exact .loader e

/-- Each name of the list has had one step, at its place in the list, and no other global has changed. -/
def Stepped (inst : bind.Surroundings (σ := σ) S) (rules : bind.Rules) (start : S) (before after : List (Global (σ := σ))) (done : List Nat) : Prop :=
  after.length = before.length ∧ ∀ (i : Nat) g g', before[i]? = some g → after[i]? = some g' →
    if i ∈ done then ∃ (at_ : Std.Usize) (s s' : S) (index : _) (out out' : _), done[at_.val]? = some i ∧ Reached inst start s ∧ bind.bind inst rules s at_ index g out = ok (g',out',s')
    else g' = g

private theorem one_stepped {s s' : S} {at_ i : Std.Usize} {gs gs' : Slice (Global (σ := σ))} {out out'}
    (ran : bind.bind_at inst rules s at_ i gs out = ok (gs',out',s')) {start_ : List (Global (σ := σ))} {done : List Nat}
    {first_ : S} (from_ : Reached inst first_ s) (prior : Stepped inst rules first_ start_ gs.val done) (new : i.val ∉ done) (here_ : at_.val = done.length) :
    Stepped inst rules first_ start_ gs'.val (done ++ [i.val]) ∧ Reached inst first_ s' := by
  obtain ⟨id,_,ran⟩ := passed ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := passed ran
  simp only [uncurry] at ran
  obtain ⟨⟨g1,out1,s1⟩,step,ran⟩ := passed ran
  simp only [uncurry] at ran
  cases equal ran
  by_cases inside : i.val < gs.val.length
  · obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec gs i inside)
    cases equal (read.symm.trans run)
    refine ⟨⟨by simpa using prior.1,?_⟩,from_.trans (bind_reached step)⟩
    intro j g g' was now
    have now : (gs.val.set i.val g1)[j]? = some g' := by simpa using now
    by_cases here : i.val = j
    · subst here
      rw [List.getElem?_set_self inside] at now
      cases now
      have old := prior.2 _ _ _ was (List.getElem?_eq_getElem inside)
      rw [ite_eq_right new] at old
      rw [ite_eq_left (by simp),← old]
      exact ⟨_,_,_,_,_,_,by rw [here_]; simp,from_,step⟩
    · rw [List.getElem?_set_ne here] at now
      have old := prior.2 _ _ _ was now
      have mem : j ∈ done ++ [i.val] ↔ j ∈ done := by simp [Ne.symm here]
      by_cases d : j ∈ done
      · rw [ite_eq_left d] at old
        rw [ite_eq_left (mem.mpr d)]
        obtain ⟨a,b,c,e,f,h,place,came,run⟩ := old
        exact ⟨a,b,c,e,f,h,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp place).1]; exact place,came,run⟩
      · rw [ite_eq_right d] at old
        rw [ite_eq_right (fun m => d (mem.mp m))]
        exact old
  · have wrong : Slice.index_mut_usize gs i = fail .arrayOutOfBounds := by
      simp [Slice.index_mut_usize,Slice.index_usize,inside]
    rw [wrong] at read
    simp at read

private theorem all_stepped {undefined : Slice Std.Usize} (n : Nat) {a b : Std.Usize}
    (left : b.val - a.val = n) (stop : b.val = undefined.val.length) (low : a.val ≤ b.val) (once : (undefined.val.map (·.val)).Nodup)
    {start_ : List (Global (σ := σ))} {gs : Slice (Global (σ := σ))} {s : S} {v v1 v2 v3 v4 out}
    {first_ : S} (from_ : Reached inst first_ s) (prior : Stepped inst rules first_ start_ gs.val ((undefined.val.take a.val).map (·.val)))
    (ran : bind.bind_all_loop inst ⟨a,b⟩ rules s gs undefined v v1 v2 v3 v4 = ok out) :
    Stepped inst rules first_ start_ out.2.1.val (undefined.val.map (·.val)) := by
  induction n generalizing a gs s v v1 v2 v3 v4 with
  | zero =>
    have done_ := LoopRounds.noNumber a b (by omega)
    have stop_ : bind.bind_all_loop inst ⟨a,b⟩ rules s gs undefined v v1 v2 v3 v4 = ok (s,gs,v,v1,v2,v3,v4) := by
      rw [bind.bind_all_loop,loop.eq_1]; simp [bind.bind_all_loop.body,done_]
    rw [stop_] at ran
    rw [← equal ran]
    rwa [List.take_of_length_le (by omega)] at prior
  | succ n ih =>
    obtain ⟨j,val,next⟩ := LoopRounds.number a b (by omega)
    rw [bind.bind_all_loop,loop.eq_1] at ran
    simp only [bind.bind_all_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := passed ran
    obtain ⟨i,read,body⟩ := passed body
    obtain ⟨⟨gs1,out1,s1⟩,step,body⟩ := passed body
    simp only [uncurry] at body
    cases equal body
    have read : undefined.val[a.val]? = some i := by
      by_cases inside : a.val < undefined.val.length
      · simp [Slice.index_usize,inside] at read
        rw [List.getElem?_eq_getElem inside,read]
      · simp [Slice.index_usize,inside] at read
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp read
    have grown : (undefined.val.take j.val).map (·.val) = (undefined.val.take a.val).map (·.val) ++ [i.val] := by
      rw [val,List.take_add_one,List.getElem?_eq_getElem inside,eq]; simp
    suffices new : i.val ∉ (undefined.val.take a.val).map (·.val) by
      obtain ⟨now,came⟩ := one_stepped step from_ prior new (by simp; omega)
      exact ih (by omega) (by omega) came (by rw [grown]; exact now) ran
    intro m
    have whole := once.sublist ((List.take_sublist j.val undefined.val).map (·.val))
    rw [grown] at whole
    exact (List.nodup_append.mp whole).2.2 _ m _ List.mem_cons_self rfl

/-- `bind_all` is one step of `bind` for each name of the list, whatever kind of file the link makes. -/
theorem all_steps {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := σ))} {s s' : S} {out out'}
    (ran : bind.bind_all inst rules s gs undefined out = ok (gs',out',s')) :
    Stepped inst rules s gs.val gs'.val (undefined.val.map (·.val)) := by
  obtain ⟨t,walk_,ran⟩ := passed ran
  have := all_stepped _ rfl (by simp) (by simp) once (gs := gs) (start_ := gs.val) .refl ⟨rfl,fun i g g' a b => by simp_all⟩ walk_
  obtain ⟨s1,gs1,v,v1,v2,v3,v4⟩ := t
  simp only [uncurry] at ran
  cases equal ran
  exact this

/-- **Every ordinary name that no object defines gets what the libraries offer**, in any kind of x86-64 output. `asked` holds of the names on
the list, each at its place, since Bald looks them all up before this walk. -/
theorem all_linked (usual : Usual rules) {asked offers} {s : S} (answers : Answers inst s asked offers) {undefined : Slice Std.Usize}
    (once : (undefined.val.map (·.val)).Nodup) {gs gs' : Slice (Global (σ := σ))} {s' : S} {out out'}
    (places : ∀ (k i : Nat) g n, (undefined.val.map (·.val))[k]? = some i → gs.val[i]? = some g → bald_resolve_types.Global.impl.name g = ok n → asked k n)
    (ran : bind.bind_all inst rules s gs undefined out = ok (gs',out',s')) :
    gs'.val.length = gs.val.length ∧ ∀ (i : Nat) g g', gs.val[i]? = some g → gs'.val[i]? = some g' →
      (i ∉ undefined.val.map (·.val) → g' = g) ∧ (i ∈ undefined.val.map (·.val) → Ordinary g → Linked rules offers g g') := by
  obtain ⟨size,steps⟩ := all_steps once ran
  refine ⟨size,fun i g g' was now => ?_⟩
  have step := steps i g g' was now
  by_cases d : i ∈ undefined.val.map (·.val)
  · rw [ite_eq_left d] at step
    obtain ⟨at_,_,_,_,_,_,place,came,run⟩ := step
    exact ⟨fun no => absurd d no,fun _ ordinary => bind_linked usual answers came ordinary (fun n named => places _ _ _ _ place was named) run⟩
  · rw [ite_eq_right d] at step
    exact ⟨fun _ => step,fun yes => absurd yes d⟩

#print axioms bind_ordinary
#print axioms import_exact
#print axioms bind_linked
#print axioms all_steps
#print axioms all_linked
end bald_resolve_bind_undefined
