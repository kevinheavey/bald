import DynNamespaceTransitions

/-! During one mapping generation, calls accumulate and a dependency
can never disappear. If an object survives an arbitrary interval, every
supplier it had already bound survives that interval too. -/
namespace Relr.Dynamic.Namespace
open Elf

variable {c : Catalog} {st t : State c} {f g x : Frame c} {op : Op} {e : Event}

structure Carries (f g : Frame c) : Prop where
  home : f.home = g.home
  origin : f.origin = g.origin
  generation : f.generation = g.generation
  initial : f.symbols = g.symbols
  policy : f.now = g.now
  calls : f.calls <+: g.calls
  dependencies : f.image.pins ⊆ g.image.pins
  lookups : f.lookups ⊆ g.lookups

theorem Carries.key (h : Carries f g) : f.key = g.key := congrArg Group.key h.home

theorem Carries.refl (f : Frame c) : Carries f f :=
  ⟨rfl,rfl,rfl,rfl,rfl,by simp,List.Subset.refl _,List.Subset.refl _⟩

theorem Carries.trans (h : Carries f g) (k : Carries g x) : Carries f x :=
  ⟨h.home.trans k.home,h.origin.trans k.origin,h.generation.trans k.generation,h.initial.trans k.initial,
    h.policy.trans k.policy,h.calls.trans k.calls,h.dependencies.trans k.dependencies,h.lookups.trans k.lookups⟩

theorem Carries.needed (h : Carries f g) : f.node.needed ⊆ g.node.needed := by
  intro k mem
  simp only [Frame.node,Frame.obj,List.mem_append,h.home] at mem ⊢
  exact mem.imp (fun left => left.imp_right (fun pin => h.lookups pin)) (fun pin => h.dependencies pin)

theorem installed_prefix {p bindNot o scope us vs a xs}
    (earlier : installed p bindNot o scope us a = some xs) (pref : us <+: vs) :
    installed p bindNot o scope vs a = some xs := by
  obtain ⟨tail,rfl⟩ := pref
  unfold installed at *
  split at earlier
  · rename_i now
    rw [ite_eq_left now]
    exact earlier
  · rename_i later
    rw [ite_eq_right later]
    cases bindNot
    · simp only [Bool.false_eq_true,ite_false,List.find?_append] at *
      cases found : us.find? (resolves p a) <;> rw [found] at earlier
      · contradiction
      · exact earlier
    · simp at earlier

theorem Carries.cached (h : Carries f g) {a : Nat} {s : Symbol}
    (jump : ⟨a,.jump s⟩ ∈ f.obj.rs) (done : f.image.slots.pending a = false) :
    g.image.slots.pending a = false ∧
    peek 8 g.image.slots.mem a = peek 8 f.image.slots.mem a := by
  have left := f.trace.slot jump
  change Holds _ _ _ _ _ (installed _ _ _ f.symbols _ _) at left
  cases eq : installed (c.config.policy f.now) c.config.bindNot f.home.root f.symbols f.calls a with
  | none =>
    rw [eq] at left
    exact False.elim (Bool.noConfusion (left.1.symm.trans done))
  | some xs =>
    rw [eq] at left
    have still := installed_prefix eq h.calls
    rw [h.policy,h.home,h.initial] at still
    have same : f.obj = g.obj := congrArg Group.root h.home
    rw [same] at jump
    have right := g.trace.slot jump
    change Holds _ _ _ _ _ (installed _ _ _ g.symbols _ _) at right
    rw [still] at right
    obtain ⟨_,v,bound,word⟩ := left
    obtain ⟨kept,w,other,read⟩ := right
    have hit := (resolveWith_iff _ _ _ _).mpr bound
    rw [h.policy] at hit
    have value := Option.some.inj (hit.symm.trans ((resolveWith_iff _ _ _ _).mpr other))
    exact ⟨kept,by rw [word,read,value]⟩

theorem Frame.follows (f : Frame c) (group : Group c) : Carries f (f.attach group) := by
  unfold Frame.attach
  split
  · exact ⟨rfl,rfl,rfl,rfl,rfl,by simp,List.Subset.refl _,List.Subset.refl _⟩
  · exact .refl _

theorem Frame.advanced (f : Frame c) (globals : Names) {a : Nat} {s : Symbol}
    (jump : ⟨a,.jump s⟩ ∈ f.obj.rs) : Carries f (f.invoke globals a s jump) :=
  ⟨rfl,rfl,rfl,rfl,rfl,List.prefix_append _ _,(fun _ pin => pins.mpr (.inl pin)),List.Subset.refl _⟩

theorem Transition.clock (h : Transition st op e t) : st.serial ≤ t.serial := by
  cases h with
  | startup _ a | load a => rw [a.result]; exact Nat.le_succ _
  | failed _ | invoke _ _ _ | lookup _ _ _ => exact Nat.le_refl _
  | close a => rw [a.handles.2.2.2]; exact Nat.le_refl _

theorem Transition.forward (h : Transition st op e t) (valid : Valid st)
    (mem : f ∈ st.frames) (survives : f.key ∈ t.keys) : ∃ y ∈ t.frames, Carries f y := by
  cases h with
  | @startup root _ _ _ _ a | @load root _ _ _ a =>
    rw [a.result]
    rcases (reused st root).2.1 _ mem with old|updated
    · exact ⟨_,List.mem_append_left _ old,.refl _⟩
    · exact ⟨_,List.mem_append_left _ updated,f.follows _⟩
  | failed => exact ⟨_,mem,.refl _⟩
  | @lookup q y _ _ _ =>
    refine ⟨Lookup.retain q (Lookup.answer st y q) f,List.mem_map_of_mem mem,
      rfl,rfl,rfl,rfl,rfl,by simp [Lookup.retain],List.Subset.refl _,?_⟩
    exact fun _ pin => List.mem_append_left _ pin
  | close a =>
    exact ⟨_,(a.survivor mem survives).1,rfl,rfl,rfl,rfl,rfl,show f.calls <+: f.calls by simp,List.Subset.refl _,List.Subset.refl _⟩
  | @invoke k _ _ y _ known _ jump =>
    let z := y.invoke st.globals _ _ jump
    have changed : z.key = k := (valid.lookup.mp known).2
    have present := List.mem_map_of_mem (f := fun old : Frame c => if old.key = z.key then z else old) mem
    by_cases eq : f.key = z.key
    · have same := Option.some.inj ((valid.lookup.mpr ⟨mem,eq.trans changed⟩).symm.trans known)
      rw [ite_eq_left eq] at present
      subst f
      exact ⟨_,present,y.advanced _ jump⟩
    · rw [ite_eq_right eq] at present
      exact ⟨_,present,.refl _⟩

theorem Transition.previous (h : Transition st op e t)
    (mem : g ∈ t.frames) (prior : g.generation ≤ st.serial) : g.key ∈ st.keys := by
  cases h with
  | @startup root _ _ _ _ a | @load root _ _ _ a =>
    rw [a.result] at mem
    rcases List.mem_append.mp mem with old|new
    · obtain ⟨x,hx,eq⟩ := (reused st root).2.2 _ old
      rcases eq with rfl|rfl
      · exact List.mem_map_of_mem hx
      · rw [← (x.follows root).key]
        exact List.mem_map_of_mem hx
    · rw [(a.born _ new).1] at prior
      omega
  | failed => exact List.mem_map_of_mem mem
  | lookup =>
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    change y.key ∈ st.keys
    exact List.mem_map_of_mem (f := Frame.key) hy
  | close a =>
    obtain ⟨x,hx,_,rfl⟩ := a.members.mp mem
    change x.key ∈ st.keys
    exact List.mem_map_of_mem hx
  | invoke known _ jump =>
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    split at eq
    · subst g
      have inFrames := List.mem_of_find?_eq_some known
      have was := List.mem_map_of_mem (f := Frame.key) inFrames
      exact was
    · subst g
      exact List.mem_map_of_mem hx

theorem Transition.backward (h : Transition st op e t) (old : Valid st) (next : Valid t)
    (mem : g ∈ t.frames) (prior : g.generation ≤ st.serial) :
    ∃ x ∈ st.frames, Carries x g := by
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp (h.previous mem prior)
  obtain ⟨y,hy,keep⟩ := h.forward old hx (eq.symm ▸ List.mem_map_of_mem mem)
  have same := Option.some.inj ((next.lookup.mpr ⟨hy,keep.key.symm.trans eq⟩).symm.trans
    (next.lookup.mpr ⟨mem,rfl⟩))
  exact ⟨x,hx,same ▸ keep⟩

end Relr.Dynamic.Namespace
