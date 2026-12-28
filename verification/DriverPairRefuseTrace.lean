import LinkRoutesMir

/-! A full, loaded route with collection off. Both forks complete before
the ordinary bind reports failure. The words come from the MIR table.
The values supplied by stage calls remain parameters. -/
namespace LinkReference.Equivalence.DriverPairRefuseTrace
open LinkRoutes LinkSchedule

def prefixCalls : List (Atom Call) :=
  [.call .openInputs true,.call .select true,.call .parse true,
   .call .comdat true,.call .globals true,.call .winners true,.call .classify true]

def trace := prefixCalls ++ [.call .bind false]

theorem local_failure : Atom.foreign ∉ trace ∧
    ∀ a ∈ trace, a.failed ↔ a = .call .bind false := by
  constructor
  · decide
  · simp [trace,prefixCalls,Atom.failed]

private theorem fit {r : Bool} : Fits (some r) r := by
  intro q h
  cases h
  rfl

private theorem nested {f g : Fn} {r : Bool} {as : List (Atom Call)} {n : Nat}
    (mem : ⟨[.enter g (some r)],r⟩ ∈ table f) (sub : Within table n g r as) :
    Within table (n+1) f r as :=
  ⟨_,mem,rfl,by simpa using Runs.enter (as := []) (bs := as) fit sub .nil⟩

private theorem prepare (n : Nat) :
    Within table (n+4) .prepare true [.call .select true,.call .parse true] := by
  refine nested (g := .loaded) (by decide) (nested (g := .population) (by decide) ?_)
  refine ⟨⟨[.enter .select (some true),did .parse],true⟩,by decide,rfl,?_⟩
  exact .enter (bs := [.call Call.select true]) (as := [.call Call.parse true]) fit
    ⟨⟨[did .select],true⟩,by decide,rfl,.call fit .nil⟩ (.call fit .nil)

private theorem finish (n : Nat) :
    Within table (n+3) (.finish .off .nothing) false
      [.call Call.comdat true,.call Call.globals true,.call Call.winners true,
       .call Call.classify true,.call Call.bind false] := by
  refine ⟨⟨[.fork .comdat (some true) (.beside .off) (some true),
    .enter (.run .off .nothing) (some false)],false⟩,by decide,rfl,?_⟩
  refine .fork (bs := [.call Call.comdat true]) (cs := [.call Call.globals true])
    (ds := [.call Call.comdat true,.call Call.globals true])
    (as := [.call Call.winners true,.call Call.classify true,.call Call.bind false]) fit fit
    ⟨⟨[did .comdat],true⟩,by decide,rfl,.call fit .nil⟩ ?_ (.left (.right .nil)) ?_
  · exact ⟨⟨[.fork .globals (some true) (.edges .off) (some true)],true⟩,by decide,rfl,
      .fork (bs := [.call Call.globals true]) (cs := []) (ds := [.call Call.globals true]) (as := [])
        fit fit ⟨⟨[did .globals],true⟩,by decide,rfl,.call fit .nil⟩
        ⟨⟨[],true⟩,by decide,rfl,.nil⟩ (.left .nil) .nil⟩
  refine .enter (bs := [.call Call.winners true,.call Call.classify true,.call Call.bind false])
    (as := []) fit ?_ .nil
  refine ⟨⟨[.fork (.resolve .off) (some true) (.classify .nothing) (some true),
    .enter .bind (some false)],false⟩,by decide,rfl,?_⟩
  exact .fork (bs := [.call Call.winners true]) (cs := [.call Call.classify true])
    (ds := [.call Call.winners true,.call Call.classify true]) (as := [.call Call.bind false]) fit fit
    ⟨⟨[did .winners],true⟩,by decide,rfl,.call fit .nil⟩
    ⟨⟨[did .classify],true⟩,by decide,rfl,.call fit .nil⟩ (.left (.right .nil))
    (.enter (bs := [.call Call.bind false]) (as := []) fit
      ⟨⟨[.call Call.bind (some false)],false⟩,by decide,rfl,.call fit .nil⟩ .nil)

theorem returns : Returns table .link false trace := by
  refine ⟨11,nested (g := .linkInner) (by decide) (nested (g := .runFull) (by decide)
    (nested (g := .full) (by decide) ?_))⟩
  refine ⟨⟨[did .openInputs,.enter .fullExpanded (some false)],false⟩,by decide,rfl,?_⟩
  let last : List (Atom Call) := [.call .comdat true,.call .globals true,
    .call .winners true,.call .classify true,.call .bind false]
  refine .call fit (.enter (bs := [.call .select true,.call .parse true] ++ last)
    (as := []) fit ?_ .nil)
  refine nested (g := .expanded) (by decide) (nested (g := .expandedRun) (by decide) ?_)
  exact ⟨⟨[.enter .prepare (some true),.enter (.finish .off .nothing) (some false)],false⟩,
    by decide,rfl,.enter (bs := [.call .select true,.call .parse true]) (as := last)
      fit (prepare 0) (.enter (bs := last) (as := []) fit (finish 1) .nil)⟩

#print axioms returns

variable {T : Types} {c : Calls T} {fs : T.Files} {args : T.Args}
  {x : T.Settings} {xs : T.Inputs} {raw : List T.Raw} {us : List T.Object}
  {d : T.Dropped} {g : T.Shards} {k : T.Classes}

/-- Data dependencies up to winner selection, independent of the
classification task, the binding result and every later stage. -/
structure Prepared (c : Calls T) (fs : T.Files) (args : T.Args)
    (x : T.Settings) (xs : T.Inputs) (raw : List T.Raw) (us : List T.Object)
    (d : T.Dropped) (g : T.Shards) : Prop where
  opened : c.openInputs fs args = some (x,xs)
  selected : c.select fs x xs = some raw
  parsed : raw.mapM c.parse = some us
  dropped : c.comdat x us = some d
  globals : c.globals x us = some g

def ready (c : Calls T) (x : T.Settings) (xs : T.Inputs) (raw : List T.Raw)
    (us : List T.Object) (d : T.Dropped) (g : T.Shards) (k : T.Classes) : State T :=
  { start c with
    command := some (x,xs), raw := some raw, objects := some us,
    dropped := some d, shards := some g, winners := some (c.winners x us d g),
    classes := some k }

variable (mix : Nat → List Stores → ByteArray)

theorem Prepared.execute (h : Prepared c fs args x xs raw us d g)
    (classes : c.classify x us d = some k) :
    Does c mix fs args (start c) prefixCalls (ready c x xs raw us d g k) := by
  let s₁ := { start c with command := some (x,xs) }
  let s₂ := { s₁ with raw := some raw }
  let s₃ := { s₂ with objects := some us }
  let s₄ := { s₃ with dropped := some d }
  let s₅ := { s₄ with shards := some g }
  let s₆ := { s₅ with winners := some (c.winners x us d g) }
  refine .returned (t := s₁) ?_ (.returned (t := s₂) ?_ (.returned (t := s₃) ?_
    (.returned (t := s₄) ?_ (.returned (t := s₅) ?_ (.returned (t := s₆) rfl
      (.returned ?_ .nil))))))
  all_goals simp only [act,s₁,s₂,s₃,s₄,s₅,s₆,ready,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def,h.opened,h.selected,h.parsed,h.dropped,h.globals,classes]

theorem append {s t u : State T} {as bs : List (Atom Call)}
    (a : Does c mix fs args s as t) (b : Does c mix fs args t bs u) :
    Does c mix fs args s (as ++ bs) u := by
  induction a with
  | nil => exact b
  | returned step _ ih => exact .returned step (ih b)
  | failed step _ ih => exact .failed step (ih b)
  | foreign _ ih => exact .foreign (ih b)

theorem bind_failed (bad : c.bind x us d (c.winners x us d g) = none) :
    act c mix fs args (ready c x xs raw us d g k) .bind = some none := by
  simp [act,ready,bad]

theorem Prepared.failure (h : Prepared c fs args x xs raw us d g)
    (classes : c.classify x us d = some k)
    (bad : c.bind x us d (c.winners x us d g) = none) :
    Does c mix fs args (start c) trace (ready c x xs raw us d g k) ∧
    Stage.link c fs args = none := by
  refine ⟨append mix (h.execute mix classes) (.failed ?_ .nil),?_⟩
  · exact bind_failed mix bad
  · simp [Stage.link,Stage.inputs,Stage.bind,h.opened,h.selected,h.parsed,h.dropped,h.globals,bad]

private theorem cancel {s t u : State T} {as bs : List (Atom Call)}
    (a : Does c mix fs args s as t) (b : Does c mix fs args s (as ++ bs) u) :
    Does c mix fs args t bs u := by
  induction a with
  | nil => exact b
  | returned step _ ih =>
    cases b with
    | returned other rest =>
      cases step.symm.trans other
      exact ih rest
  | failed _ _ ih => cases b with | failed _ rest => exact ih rest
  | foreign _ ih => cases b with | foreign rest => exact ih rest

/-- An executable rejection on this path has exactly this cause and
terminal state. In particular a successful bind cannot fake the error. -/
theorem Prepared.failure_iff (h : Prepared c fs args x xs raw us d g)
    (classes : c.classify x us d = some k) {t : State T} :
    Does c mix fs args (start c) trace t ↔
      c.bind x us d (c.winners x us d g) = none ∧ t = ready c x xs raw us d g k := by
  constructor
  · intro run
    have last := cancel mix (bs := [.call .bind false]) (h.execute mix classes) run
    cases last with
    | failed step rest =>
      cases rest
      refine ⟨?_,rfl⟩
      cases eq : c.bind x us d (c.winners x us d g) with
      | none => rfl
      | some b => simp [act,ready,eq] at step
  · rintro ⟨bad,rfl⟩
    exact (h.failure mix classes bad).1

/-- Repeated calls may recompute data but cannot change the inputs to
bind. Track just one required output component to rule out identify. -/
private structure Before (c : Calls T) (x : T.Settings) (xs : T.Inputs) (raw : List T.Raw)
    (us : List T.Object) (d : T.Dropped) (g : T.Shards) (s : State T) : Prop where
  command : s.command = none ∨ s.command = some (x,xs)
  selected : s.raw = none ∨ s.raw = some raw
  objects : s.objects = none ∨ s.objects = some us
  dropped : s.dropped = none ∨ s.dropped = some d
  globals : s.shards = none ∨ s.shards = some g
  winners : s.winners = none ∨ s.winners = some (c.winners x us d g)
  binding : s.binding = none
  contents : s.contents = none
  out : s.out = none

set_option maxHeartbeats 1000000 in
private theorem preserve {s t : State T} {call : Call}
    (h : Prepared c fs args x xs raw us d g)
    (bad : c.bind x us d (c.winners x us d g) = none)
    (ok : Before c x xs raw us d g s)
    (step : act c mix fs args s call = some (some t)) :
    Before c x xs raw us d g t := by
  -- Eliminate calls requiring a binding or contents before expanding the
  -- successful binds into witnesses for every argument.
  cases call
  case finishMarks | collect | keepAll | undefined | references | scan | place | shape |
      frames | assign | again | settled | extent | contents | dynamic | unwind | tables |
      headers | identify =>
    simp only [act,ok.binding,ok.contents,Option.bind_eq_bind,Option.bind_none,
      Option.bind_fun_none,Option.pure_def,reduceCtorEq] at step
  all_goals
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.exists] at step
  case openInputs =>
    obtain ⟨a,b,e,rfl⟩ := step
    rw [h.opened] at e
    cases e
    exact { ok with command := .inr rfl }
  case select =>
    obtain ⟨a,b,e,r,f,rfl⟩ := step
    rcases ok.command with q | q <;> rw [q] at e <;> cases e
    rw [h.selected] at f
    cases f
    exact { ok with selected := .inr rfl }
  case parse =>
    obtain ⟨r,e,v,f,rfl⟩ := step
    rcases ok.selected with q | q <;> rw [q] at e <;> cases e
    rw [h.parsed] at f
    cases f
    exact { ok with objects := .inr rfl }
  case comdat | globals | winners | bind =>
    obtain ⟨a,b,e,v,f,rest⟩ := step
    rcases ok.command with q | q <;> rw [q] at e <;> cases e
    rcases ok.objects with q | q <;> rw [q] at f <;> cases f
    first
    | rw [h.dropped] at rest
      obtain ⟨_,eq,rfl⟩ := rest
      cases eq
      exact { ok with dropped := .inr rfl }
    | rw [h.globals] at rest
      obtain ⟨_,eq,rfl⟩ := rest
      cases eq
      exact { ok with globals := .inr rfl }
    | obtain ⟨_,ed,_,eg,last⟩ := rest
      rcases ok.dropped with z | z <;> rw [z] at ed <;> cases ed
      first
      | rcases ok.globals with z | z <;> rw [z] at eg <;> cases eg
        subst t
        exact { ok with winners := .inr rfl }
      | rcases ok.winners with z | z <;> rw [z] at eg <;> cases eg
        simp [bad] at last
  all_goals
    repeat obtain ⟨_,step⟩ := step
    exact ⟨ok.command,ok.selected,ok.objects,ok.dropped,ok.globals,ok.winners,
      ok.binding,ok.contents,ok.out⟩

/-- Even schedules outside the table cannot manufacture an output.
A successful table word must have made the identify call. -/
theorem Prepared.no_success (h : Prepared c fs args x xs raw us d g)
    (bad : c.bind x us d (c.winners x us d g) = none)
    {as : List (Atom Call)} {t : State T} (run : Does c mix fs args (start c) as t) :
    t.binding = none ∧ t.out = none ∧ ¬ Returns table .link true as := by
  have invariant : ∀ {s u : State T} {bs}, Does c mix fs args s bs u →
      Before c x xs raw us d g s → Before c x xs raw us d g u := by
    intro s u bs steps
    induction steps with
    | nil => exact id
    | returned step _ ih => exact fun ok => ih (preserve mix h bad ok step)
    | failed _ _ ih | foreign _ ih => exact ih
  have ok := invariant run ⟨.inl rfl,.inl rfl,.inl rfl,.inl rfl,.inl rfl,.inl rfl,rfl,rfl,rfl⟩
  refine ⟨ok.binding,ok.out,?_⟩
  intro good
  obtain ⟨e,path,gives⟩ := (ordered order _ _ _ good).2 0 (by decide)
  have made : Atom.call Call.identify true ∈ as := by
    rcases follow_made path (sub_bits.mp (gives rfl) 29 (by decide)) with z | ⟨call,eq,mem⟩
    · simp at z
    · exact written eq ▸ mem
  have produced := does_out run (.inl made)
  rw [ok.out] at produced
  cases produced

#print axioms Prepared.execute
#print axioms Prepared.failure
#print axioms Prepared.failure_iff
#print axioms Prepared.no_success
end LinkReference.Equivalence.DriverPairRefuseTrace
