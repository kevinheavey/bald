import DynNamespaceFrame

/-! Resident objects are precisely those reachable from a direct handle
or a permanent root through DT_NEEDED or a live relocation dependency.
A cycle without a root does not keep itself loaded. -/
namespace Relr.Dynamic.Namespace

structure State (c : Catalog) where
  serial : Nat := 0
  startup : Option NameBytes := none
  globals : Names := []
  handles : Names := []
  permanent : Names := []
  frames : List (Frame c) := []
  unique : Unique.Table := []

variable {c : Catalog}

def State.keys (st : State c) := st.frames.map Frame.key
def State.root (st : State c) : Node := ⟨[],st.handles ++ st.permanent⟩
def State.nodes (st : State c) := st.frames.map Frame.node
def State.get (st : State c) (k : NameBytes) := st.frames.find? (·.key == k)

def State.live (st : State c) (k : NameBytes) :=
  k ≠ [] ∧ Reach st.root st.nodes k

def Coherent (st : State c) (f : Frame c) :=
  0 < f.generation ∧ f.generation ≤ st.serial ∧
  (∀ k ∈ f.node.needed, k ∈ st.keys) ∧
  (f.locals.map Group.key).Nodup ∧ (∃ g ∈ f.locals, f.key ∈ g.search) ∧
  ∀ g ∈ f.locals, g.key ∈ st.keys ∧
    (f.key ∈ g.search ∨ c.id ≠ 0 ∧ st.keys.head? = some g.key ∧
      (f.locals.map Group.key).head? = some g.key) ∧
    ∀ x ∈ g.search, x ∈ st.keys

instance (st : State c) (f : Frame c) : Decidable (Coherent st f) := by
  unfold Coherent
  infer_instance

def Listed (st : State c) :=
  st.globals.Nodup ∧ st.permanent.Nodup ∧
  (∀ k ∈ st.globals ++ st.root.needed, k ∈ st.keys) ∧
  ∀ f ∈ st.frames, Coherent st f

instance (st : State c) : Decidable (Listed st) := by
  unfold Listed
  infer_instance

/-- A canonical name denotes a real definition in a permanently
resident image. Failed opens cannot leave a dangling entry. -/
def Registered (st : State c) :=
  (st.unique.map Symbol.name).Nodup ∧
    ∀ s ∈ st.unique, s.unique ∧ s.owner ∈ st.permanent ∧
      ∃ f ∈ st.frames, f.key = s.owner ∧ s ∈ f.obj.symbols

instance (st : State c) : Decidable (Registered st) := by unfold Registered; infer_instance

structure Valid (st : State c) : Prop where
  listed : Listed st
  registered : Registered st
  retained : ∃ xs, discover st.root st.nodes = .ok xs ∧ ∀ k ∈ st.keys, k ∈ xs

def validate (st : State c) : Except String (PLift (Valid st)) := do
  if listed : Listed st ∧ Registered st then
    match disc : discover st.root st.nodes with
    | .error e => throw e
    | .ok xs =>
      if all : ∀ k ∈ st.keys, k ∈ xs then return ⟨listed.1,listed.2,xs,disc,all⟩
      throw "unreachable object still resident"
  throw "inconsistent handle, scope or relocation dependency"

variable {st : State c} {key : NameBytes} {f : Frame c}

theorem Frame.named (f : Frame c) : f.key ≠ [] := (c.compatible _ f.home.present).2.2

theorem Valid.canonical (h : Valid st) {s : Symbol} (hit : Unique.find st.unique key = some s) :
    s.unique ∧ s.owner ∈ st.permanent ∧ ∃ f ∈ st.frames, f.key = s.owner ∧ s ∈ f.obj.symbols :=
  h.registered.2 _ (List.mem_of_find?_eq_some hit)

theorem Valid.unique (h : Valid st) : st.keys.Nodup := by
  obtain ⟨_,disc,_⟩ := h.retained
  have names := (discover_sound disc).identities
  simpa [State.nodes,State.keys,Function.comp_def,Frame.node] using (List.nodup_cons.mp names).2

theorem Valid.resident (h : Valid st) : key ∈ st.keys ↔ st.live key := by
  obtain ⟨xs,disc,all⟩ := h.retained
  have d := discover_sound disc
  constructor
  · intro mem
    refine ⟨?_,(d.exact key).mp (all key mem)⟩
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp mem
    exact f.named
  · rintro ⟨ne,path⟩
    have mem := d.available key ((d.exact key).mpr path)
    simpa [State.root,State.nodes,State.keys,Function.comp_def,Frame.node,ne] using mem

theorem Valid.lookup (h : Valid st) : st.get key = some f ↔ f ∈ st.frames ∧ f.key = key := by
  constructor
  · intro hit
    have ok := List.find?_some hit
    exact ⟨List.mem_of_find?_eq_some hit,eq_of_beq ok⟩
  · rintro ⟨mem,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    have pos : st.keys[i]? = some f.key := by simp [State.keys,hi]
    cases hit : st.get f.key with
    | none =>
      have miss := (List.find?_eq_none.mp hit) f mem
      simp at miss
    | some y =>
      have eq : y.key = f.key := by
        have ok := List.find?_some hit
        exact eq_of_beq ok
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
      have same : i = j := (List.Nodup.getElem?_inj
        (List.getElem?_eq_some_iff.mp pos).choose h.unique).mp (by simp [State.keys,hi,hj,eq])
      subst j
      exact hj.symm.trans hi

theorem Valid.pinned (h : Valid st) (mem : f ∈ st.frames) (pin : key ∈ f.image.pins) :
    st.live key := h.resident.mp ((h.listed.2.2.2 f mem).2.2.1 key (List.mem_append_right _ pin))

theorem Valid.visible (h : Valid st) (mem : f ∈ st.frames) (k : NameBytes) :
    k ∈ f.scope st.globals ↔ k ∈ st.globals ∨
      ∃ g ∈ f.locals, g.key ∈ st.keys ∧ g.Visible k := by
  rw [Frame.scope_exact]
  have localGroup := (h.listed.2.2.2 f mem).2.2.2.2.2
  constructor
  · rintro (pub|⟨g,hg,reach⟩)
    · exact .inl pub
    exact .inr ⟨g,hg,(localGroup g hg).1,(g.visible k).mp reach⟩
  · rintro (pub|⟨g,hg,_,reach⟩)
    · exact .inl pub
    exact .inr ⟨g,hg,(g.visible k).mpr reach⟩

theorem Valid.present (h : Valid st) (mem : f ∈ st.frames)
    (visible : key ∈ f.scope st.globals) : st.live key := by
  apply h.resident.mp
  rcases (f.scope_exact _ _).mp visible with pub|⟨g,hg,reach⟩
  · exact h.listed.2.2.1 _ (List.mem_append_left _ pub)
  · exact ((h.listed.2.2.2 f mem).2.2.2.2.2 _ hg).2.2 _ reach

theorem Valid.cached (h : Valid st) (mem : f ∈ st.frames) {a : Nat} {s : Symbol}
    (hr : ⟨a,.jump s⟩ ∈ f.obj.rs) {xs : List Symbol}
    (cached : installed f.policy c.config.bindNot f.obj f.symbols f.calls a = some xs)
    (won : provider f.policy xs s = some key) : st.live key :=
  h.pinned mem (f.trace.boundPin hr cached won)

end Relr.Dynamic.Namespace
