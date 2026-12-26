import DriverProductionGuardsTable

/-! The bridge to LinkRoutes.Calls. The observation boundary stops at
resolve_mid. It requires neither successful binding nor a successful edge
call, nor agreement between early and late collection. -/
namespace LinkReference.Equivalence.DriverProductionGuards
open LinkRoutes LinkSchedule
variable {T : Types} {c : Calls T} {fs : T.Files} {args : T.Args}

abbrev Inspect (T : Types) := T.Settings → List T.Object → T.Winners → Tests

/-- Wiring for a production implementation. The two equalities are field
projections, restricted to values actually returned by the preceding
calls. An arbitrary Calls record need not even make the same decision
in its two guards. The edge computation is *inside* the enabled branch. -/
structure Wiring (c : Calls T) (fs : T.Files) (args : T.Args)
    (gc : Bool) (inspect : Inspect T) : Prop where
  layout : ∀ x xs, Ideal.command c fs args = some (x,xs) → c.collects x = gc
  resolve : ∀ x xs us w work, Ideal.command c fs args = some (x,xs) →
    Ideal.objects c fs args = some us → Ideal.winners c fs args = some w →
    prepass gc (fun _ => c.edges x us) = some work →
    c.overlaps x us w = (arm gc work (inspect x us w) == .early)

/-- Construct the pure guard fields without changing a single fallible
call. The winner test need not evaluate precompute a second time. -/
def connect (base : Calls T) (layout : T.Settings → Bool) (inspect : Inspect T) : Calls T :=
  { base with
    collects := layout
    overlaps := fun x us w => earlyArm (layout x) (inspect x us w) }

variable {gc : Bool} {inspect : Inspect T}

theorem connected (layout : T.Settings → Bool)
    (reads : ∀ x xs, c.openInputs fs args = some (x,xs) → layout x = gc) :
    Wiring (connect c layout inspect) fs args gc inspect := by
  refine ⟨reads,?_⟩
  intro x xs us w work opened _ _ ready
  change earlyArm (layout x) (inspect x us w) = _
  rw [reads _ _ opened]
  cases gc
  · cases Option.some.inj ready
    rfl
  · simp only [prepass,↓reduceIte,Option.map_eq_some_iff] at ready
    obtain ⟨e,_,rfl⟩ := ready
    simp only [arm]
    cases earlyArm true (inspect x us w) <;> rfl

theorem prefix_results {x xs raw us d s}
    (h₀ : c.openInputs fs args = some (x,xs)) (h₁ : c.select fs x xs = some raw)
    (h₂ : raw.mapM c.parse = some us) (h₃ : c.comdat x us = some d)
    (h₄ : c.globals x us = some s) :
    Ideal.objects c fs args = some us ∧
    Ideal.winners c fs args = some (c.winners x us d s) := by
  simp [Ideal.winners,Ideal.dropped,Ideal.shards,Ideal.objects,Ideal.raw,Ideal.command,
    h₀,h₁,h₂,h₃,h₄]

/-- Reachable even when bind fails. The right side is the actual Option
returned by resolve_finish and its policies, never an invented success. -/
theorem resolve_off (wire : Wiring c fs args false inspect) {x xs raw us d s}
    (h₀ : c.openInputs fs args = some (x,xs)) (h₁ : c.select fs x xs = some raw)
    (h₂ : raw.mapM c.parse = some us) (h₃ : c.comdat x us = some d)
    (h₄ : c.globals x us = some s) :
    let w := c.winners x us d s
    c.overlaps x us w = false ∧ Ideal.edges c fs args = none ∧
    Ideal.binding c fs args = c.bind x us d w ∧
    Ideal.live c fs args = (c.bind x us d w).map (fun _ => c.kept d) := by
  obtain ⟨objects,winners⟩ := prefix_results h₀ h₁ h₂ h₃ h₄
  have cmd : Ideal.command c fs args = some (x,xs) := h₀
  have dropped : Ideal.dropped c fs args = some d := by simp [Ideal.dropped,cmd,objects,h₃]
  have off := wire.layout _ _ cmd
  refine ⟨wire.resolve x xs us _ none cmd objects winners rfl,?_⟩
  simp only [Ideal.edges,Ideal.live,Ideal.binding,cmd,objects,winners,dropped,off,
    Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true,↓reduceIte]
  cases c.bind x us d (c.winners x us d s) <;> exact ⟨trivial,trivial,rfl⟩

/-- Preserve the entire input-stage result, including every early
failure. The disabled prepass introduces no synthetic edge result and
the unmodified bind can still reject a collision. -/
theorem inputs (wire : Wiring c fs args false inspect) :
    Stage.inputs c fs args = (do
      let (x,xs) ← c.openInputs fs args
      let raw ← c.select fs x xs
      let us ← raw.mapM c.parse
      let d ← c.comdat x us
      let s ← c.globals x us
      let b ← c.bind x us d (c.winners x us d s)
      return ⟨x,us,b,c.kept d⟩) := by
  cases cmd : c.openInputs fs args with
  | none => simp [Stage.inputs,cmd]
  | some p =>
    obtain ⟨x,xs⟩ := p
    have off := wire.layout _ _ cmd
    simp only [Stage.inputs,Stage.bind,Stage.live,cmd,off,Bool.false_eq_true,↓reduceIte,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases c.select fs x xs with
    | none => rfl
    | some raw =>
      simp only [Option.bind_some]
      cases raw.mapM c.parse with
      | none => rfl
      | some us =>
        simp only [Option.bind_some]
        cases c.comdat x us with
        | none => rfl
        | some d => simp only [Option.bind_some]; cases c.globals x us <;> rfl

/-- The stronger guard-only obligation in Faithful. In particular the
unguarded c.edges may itself return some value on these inputs. -/
theorem overlap (wire : Wiring c fs args false inspect) :
    ∀ x xs raw us d s e b, c.openInputs fs args = some (x,xs) → c.select fs x xs = some raw →
    raw.mapM c.parse = some us → c.comdat x us = some d → c.globals x us = some s → c.edges x us = some e →
    c.overlaps x us (c.winners x us d s) = true → c.bind x us d (c.winners x us d s) = some b →
    c.finishMarks x us d b (c.drain us (c.markEarly x us d (c.winners x us d s) e)) =
      c.collect x us d b e := by
  intro x xs raw us d s e b h₀ h₁ h₂ h₃ h₄ _ early _
  rw [(resolve_off wire h₀ h₁ h₂ h₃ h₄).1] at early
  contradiction

/-- Exclude even a failing markEarly at any consistent intermediate
state, before asking whether edges or binding have a value. -/
theorem cannot_start (wire : Wiring c fs args false inspect)
    {st : State T} (below : st.Below (Ideal.state c fs args st.hints))
    (mix : Nat → List Stores → ByteArray) :
    act c mix fs args st .markEarly = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro result called
  simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,guard_some] at called
  obtain ⟨x,xs,h₀,us,h₁,w,h₂,_,yes,_⟩ := called
  have no := wire.resolve x xs us w none (below.command _ h₀)
    (below.objects _ h₁) (below.winners _ h₂) rfl
  rw [no] at yes
  contradiction

/-- Exactly the independent writer obligation of Faithful. -/
def Separated (c : Calls T) (fs : T.Files) (args : T.Args) : Prop :=
  ∀ p o a one two three four five, Stage.inputs c fs args = some p →
    Stage.arrange c p = some o → Stage.assign c p = some a →
    c.contents p.settings p.files p.binding o a = some one → c.dynamic p.settings p.files p.binding o a = some two →
    c.unwind p.settings p.files p.binding o a = some three → c.tables p.settings p.files p.binding o a = some four →
    c.headers p.settings p.files p.binding o a = some five → Apart [one.inputs,two,three,one.notes,four,five]

theorem faithful (wire : Wiring c fs args false inspect) (apart : Separated c fs args) :
    Faithful c fs args := ⟨overlap wire,apart⟩

/-- Apply to the actual replay, without assuming it returns a file.
A failed call and a foreign failure both preserve the prior state. -/
theorem executed (wire : Wiring c fs args false inspect) (apart : Separated c fs args)
    {mix} (threads : Threads mix) {xs st} (run : Does c mix fs args (start c) xs st) :
    ∀ b, Atom.call .markEarly b ∉ xs := by
  suffices ∀ {s xs st}, Does c mix fs args s xs st → Agrees c fs args s →
      ∀ b, Atom.call .markEarly b ∉ xs from this run start_agrees
  intro s xs last replay
  induction replay with
  | nil => simp
  | returned step _ ih =>
    intro agree b mem
    rcases List.mem_cons.mp mem with h | later
    · cases h
      rw [cannot_start wire agree.below] at step
      contradiction
    · exact ih (act_agrees (faithful wire apart) threads agree step) b later
  | failed step _ ih =>
    intro agree b mem
    rcases List.mem_cons.mp mem with h | later
    · cases h
      rw [cannot_start wire agree.below] at step
      contradiction
    · exact ih agree b later
  | foreign _ ih =>
    intro agree b mem
    exact ih agree b ((List.mem_cons.mp mem).resolve_left (by simp))

#print axioms connected
#print axioms resolve_off
#print axioms inputs
#print axioms overlap
#print axioms cannot_start
#print axioms faithful
#print axioms executed
end LinkReference.Equivalence.DriverProductionGuards
