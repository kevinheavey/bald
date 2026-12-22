import DynNamespaceClose

/-! Each accepted operation has a checked effect. A lookup and a
release require the mapping generation on which the request was made. -/
namespace Relr.Dynamic.Namespace

variable {c : Catalog}

inductive Transition (st : State c) : Op → Event → State c → Prop where
  | startup {g xs now t} (first : st.serial = 0) (h : Added st g xs (bootFlags now) true t) :
      Transition st (.startup g.key now) .started t
  | load {g xs flags t} (h : Added st g xs flags false t) :
      Transition st (.load g.key flags) .opened t
  | failed {key flags e} (rejected : st.load key flags = .error e) :
      Transition st (.load key flags) (.failed e) st
  | close {key gen alive t} (h : Released st key gen alive t) :
      Transition st (.release key gen) .closed t
  | invoke {key gen site f s} (mapped : st.get key = some f) (current : f.generation = gen)
      (jump : ⟨site,.jump s⟩ ∈ f.obj.rs) :
      Transition st (.invoke key gen site)
        (.called (f.image.slots.pending site) (f.dispatch st.globals site s).1)
        (st.update (f.invoke st.globals site s jump))

  | lookup {q f} (mapped : st.get q.key = some f) (current : f.generation = q.generation)
      (ok : Lookup.allowed st q) :
      Transition st (.lookup q) (.looked (Lookup.path st f q.mode) (Lookup.answer st f q))
        (Lookup.commit st q (Lookup.answer st f q))

variable {st t : State c} {op : Op} {e : Event} {key : NameBytes} {gen site : Nat}

theorem transition (ok : advance st op = .ok (e,t)) : Transition st op e t := by
  cases op <;> simp only [advance] at ok
  · split at ok <;> try contradiction
    rename_i initial
    obtain ⟨_,success,ok⟩ := Dir.bound ok
    cases ok
    obtain ⟨g,rfl,xs,loaded⟩ := loaded success
    exact .startup (by simpa using initial) loaded
  · split at ok
    · rename_i err fail
      cases ok
      exact .failed fail
    · rename_i other success
      cases ok
      obtain ⟨g,rfl,xs,loaded⟩ := loaded success
      exact .load loaded
  · obtain ⟨_,success,ok⟩ := Dir.bound ok
    cases ok
    obtain ⟨alive,close⟩ := closed success
    exact .close close
  · unfold State.invoke at ok
    obtain ⟨f,look,ok⟩ := Dir.bound ok
    obtain ⟨⟨s,jump⟩,_,ok⟩ := Dir.bound ok
    cases ok
    exact .invoke (checked look).1 (checked look).2 jump

  · obtain ⟨f,look,ok⟩ := Dir.bound ok
    split at ok <;> try contradiction
    rename_i allowed
    cases ok
    exact .lookup (checked look).1 (checked look).2 (by simpa using allowed)

theorem validated (ok : step st op = .ok (e,t)) : Transition st op e t ∧ Valid t := by
  unfold step at ok
  obtain ⟨⟨e',t'⟩,move,ok⟩ := Dir.bound ok
  obtain ⟨⟨valid⟩,_,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨transition move,valid⟩

theorem empty (c : Catalog) : Valid ({} : State c) := by
  refine ⟨by simp [Listed,State.root],by simp [Registered],⟨[[]],rfl,by simp [State.keys]⟩⟩

theorem Transition.call (h : Transition st (.invoke key gen site) e t) :
    ∃ f, st.get key = some f ∧ f.generation = gen ∧
    ∃ (s : Symbol) (jump : ⟨site,.jump s⟩ ∈ f.obj.rs),
      let active := installed f.policy c.config.bindNot f.obj f.symbols f.calls site
      let symbols := active.getD (c.symbols (f.scope st.globals))
      e = .called (f.image.slots.pending site)
        ((resolveWith f.policy.dynamicWeak symbols s).map (·%2^64)) ∧
      t = st.update (f.invoke st.globals site s jump) := by
  cases h with
  | @invoke _ _ _ f s found current jump =>
    exact ⟨f,found,current,s,jump,congrArg _ (f.trace.returned (u := f.demand st.globals site s) jump),rfl⟩

theorem Transition.stale (h : Valid st) (f : Frame c) (mem : f ∈ st.frames)
    (wrong : gen ≠ f.generation) :
    ¬ Transition st (.invoke f.key gen site) e t ∧ ¬ Transition st (.release f.key gen) e t := by
  have live := h.lookup.mpr ⟨mem,rfl⟩
  constructor
  · intro call
    obtain ⟨g,eq,now,_⟩ := call.call
    rw [eq] at live
    cases live
    exact wrong now.symm
  · intro close
    cases close with
    | close released =>
      obtain ⟨g,eq,now⟩ := released.current
      rw [eq] at live
      cases live
      exact wrong now.symm

theorem invoked (old : Valid st) {f : Frame c} (mem : f ∈ st.frames)
    {s : Symbol} (jump : ⟨site,.jump s⟩ ∈ f.obj.rs)
    (pending : f.image.slots.pending site)
    (win : provider f.policy (c.symbols (f.scope st.globals)) s = some key) :
    st.live key ∧ (key ∈ st.globals ∨
      ∃ g ∈ f.locals, g.key ∈ st.keys ∧ Reach g.root.node (c.others g.root) key) ∧
      key ∈ (f.invoke st.globals site s jump).image.pins := by
  have visible := (c.providerAt win).1
  exact ⟨old.present mem visible,(old.visible mem _).mp visible,pins.mpr (.inr ⟨pending,win⟩)⟩

end Relr.Dynamic.Namespace
