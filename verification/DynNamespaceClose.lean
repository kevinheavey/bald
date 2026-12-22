import DynNamespaceLoad

/-! Recompute reachability after removing exactly one direct handle.
The graph for this walk uses the relocation pins from before the close.
Trimming local search lists happens only after the walk. -/
namespace Relr.Dynamic.Namespace

variable {c : Catalog} {st next : State c} {key k : NameBytes} {f : Frame c}
    {gen : Nat} {alive : Names}

theorem checked (ok : st.check key gen = .ok f) :
    st.get key = some f ∧ f.generation = gen := by
  unfold State.check at ok
  split at ok <;> try contradiction
  rename_i frame hit
  split at ok <;> try contradiction
  rename_i good
  cases ok
  exact ⟨hit,by simpa using good⟩

structure Released (st : State c) (key : NameBytes) (gen : Nat)
    (alive : Names) (next : State c) : Prop where
  current : ∃ f, st.get key = some f ∧ f.generation = gen
  handle : key ∈ st.handles
  walk : discover (st.dropHandle key).root st.nodes = .ok alive
  result : next = (st.dropHandle key).sweep alive

theorem closed (ok : st.release key gen = .ok next) :
    ∃ alive, Released st key gen alive next := by
  unfold State.release at ok
  obtain ⟨f,hf,ok⟩ := Dir.bound ok
  split at ok <;> try contradiction
  rename_i direct
  obtain ⟨xs,disc,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨xs,⟨f,checked hf⟩,by simpa using direct,disc,rfl⟩

theorem Released.handles (h : Released st key gen alive next) :
    next.handles = st.handles.erase key ∧ next.permanent = st.permanent ∧
    next.globals = st.globals.filter alive.contains ∧ next.serial = st.serial := by
  rw [h.result]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem Released.members (h : Released st key gen alive next) :
    f ∈ next.frames ↔ ∃ x ∈ st.frames, x.key ∈ alive ∧ x.trim alive = f := by
  rw [h.result]
  simp [State.dropHandle,State.sweep,and_assoc]

theorem Released.remaining (h : Released st key gen alive next) :
    k ∈ next.keys ↔ (st.dropHandle key).live k := by
  have paths := discover_sound h.walk
  constructor
  · intro mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    obtain ⟨y,_,here,rfl⟩ := h.members.mp hx
    exact ⟨y.named,(paths.exact _).mp here⟩
  · rintro ⟨nonempty,reach⟩
    have here := (paths.exact k).mpr reach
    have avail := paths.available k here
    have prior : k ∈ st.keys := by
      simpa [State.root,State.nodes,State.keys,Function.comp_def,Frame.node,nonempty] using avail
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp prior
    exact List.mem_map.mpr ⟨_,h.members.mpr ⟨_,hx,here,rfl⟩,rfl⟩

theorem Released.survivor (h : Released st key gen alive next)
    (mem : f ∈ st.frames) (live : f.key ∈ next.keys) :
    f.trim alive ∈ next.frames ∧ (f.trim alive).image = f.image ∧
    (f.trim alive).generation = f.generation ∧ (f.trim alive).calls = f.calls := by
  have reach := (h.remaining.mp live).2
  have kept := ((discover_sound h.walk).exact _).mpr reach
  exact ⟨h.members.mpr ⟨f,mem,kept,rfl⟩,rfl,rfl,rfl⟩

/-- Losing the first mapping cannot introduce an unrelated list in its
place. In particular an old caller does not inherit the new first group. -/
theorem Released.inherited (h : Released st key gen alive next)
    (mem : f ∈ st.frames) (live : f.key ∈ next.keys) {g : Group c} (external : f.key ∉ g.search) :
    f.trim alive ∈ next.frames ∧
      (g ∈ (f.trim alive).locals ↔ g ∈ f.locals ∧ g.key ∈ next.keys) := by
  have different : g ≠ f.home.replacement := by
    rintro rfl
    exact external f.home.replacement.self
  have named : g.key ≠ [] := (c.compatible _ g.present).2.2
  refine ⟨(h.survivor mem live).1,?_⟩
  rw [f.trimmed,h.remaining]
  simp [different,State.live,named,(discover_sound h.walk).exact]
  exact fun _ => Iff.rfl

/-- Closing the final handle retains a NODELETE mapping, including
its generation and every already bound relocation word. -/
theorem Released.permanent (h : Released st key gen alive next)
    (mem : f ∈ st.frames) (kept : f.key ∈ st.permanent) :
    f.key ∈ next.permanent ∧ f.trim alive ∈ next.frames ∧
    (f.trim alive).image = f.image ∧ (f.trim alive).generation = f.generation ∧
    (f.trim alive).calls = f.calls := by
  have live : (st.dropHandle key).live f.key :=
    ⟨f.named,.edge (n := (st.dropHandle key).root) (by simp) .start (List.mem_append_right _ kept)⟩
  exact ⟨by rw [h.handles.2.1]; exact kept,h.survivor mem (h.remaining.mpr live)⟩

/-- If the requester survives, its provider's original mapping survives
even when this operation erases the provider's final direct handle. -/
theorem Released.keepsPin (h : Released st key gen alive next)
    (old : Valid st) (mem : f ∈ st.frames) (live : f.key ∈ next.keys)
    (pin : k ∈ f.image.pins) :
    ∃ x ∈ st.frames, x.key = k ∧ x.trim alive ∈ next.frames ∧
      (x.trim alive).generation = x.generation := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (old.resident.mpr (old.pinned mem pin))
  have path : (st.dropHandle key).live x.key :=
    ⟨x.named,.edge (n := f.node) (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))
      (h.remaining.mp live).2 (List.mem_append_right _ pin)⟩
  exact ⟨x,hx,rfl,(h.survivor hx (h.remaining.mpr path)).1,rfl⟩

end Relr.Dynamic.Namespace
