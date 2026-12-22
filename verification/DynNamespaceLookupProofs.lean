import DynNamespaceHistory

/-! Explicit lookup uses a live mapping generation and the exact
physical definition, followed by namespace-local unique redirection.
A missing definition does not change any part of the namespace. -/
namespace Relr.Dynamic.Namespace.Lookup

variable {c : Catalog} {st t : State c} {f : Frame c} {q : Query} {s : Symbol}
    {dw : Bool} {rows : List Symbol} {xs : Names} {result : Option Symbol}

theorem chosen (ok : choose dw rows q = some s) :
    s ∈ rows ∧ SelectedWith dw (rows.map publicInterface) (request q) (publicInterface s) := by
  unfold choose at ok
  cases hit : search dw (rows.map publicInterface) (request q) with
  | none => simp [hit] at ok
  | some w =>
    simp only [hit,Option.bind_eq_bind,Option.bind_some] at ok
    have eq : publicInterface s = w := by simpa using List.find?_some ok
    exact ⟨List.mem_of_find?_eq_some ok,(selected_iff ..).mp (by rw [eq,hit])⟩

theorem missing : choose dw rows q = none ↔
    ∀ w, ¬ SelectedWith dw (rows.map publicInterface) (request q) w := by
  simp only [← selected_iff]
  unfold choose
  cases hit : search dw (rows.map publicInterface) (request q) with
  | none => simp
  | some w =>
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp
      (selected_visible_with _ _ _ _ ((selected_iff ..).mp hit)).1
    have found : (rows.find? (fun x => publicInterface x == w)).isSome :=
      List.find?_isSome.mpr ⟨v,hv,by simp [eq]⟩
    simp [Option.isSome_iff_ne_none.mp found]

theorem version (ok : choose dw rows q = some s) :
    match requestedVersion (request q) with
    | some v => s.noVersions = true ∨ s.versionName = some v
    | none => s.noVersions = true ∨ s.versionName = none ∨ s.hiddenVersion = false := by
  obtain ⟨owner,win,_⟩ := selected_object_with _ _ _ _ (chosen ok).2
  rcases (object_iff ..).mp win with ⟨now,_⟩|⟨_,later,_⟩
  · have h := now.2.2.2
    cases hv : requestedVersion (request q) <;> simp [hv,publicInterface] at h ⊢ <;> grind
  · have h := later.2.2.2
    cases hv : requestedVersion (request q) <;> simp only [hv] at h <;>
      simp [publicInterface,request] at h ⊢ <;> grind

/-- The selected row is in the requested scope and discoverable through
each of the object's hash tables. For GNU unique symbols this is the
local candidate, before any redirect to the namespace's first owner. -/
theorem indexed (hit : selected st f q = some s) :
    s.owner ∈ path st f q.mode ∧ s.name = q.name ∧ publicRow s ∧
      ∃ o ∈ c.files, o.node.soname = s.owner ∧ ∃ i, o.symbols[i]? = some s ∧
        ∃ ts, HashIndex.decode o.src.bytes o.dir.ss o.dir.ts = .ok (o.raw.length,ts) ∧
          ts ≠ [] ∧ ∀ t ∈ ts, i ∈ t.candidates (o.raw.map DynSym.name)
            (publicIndices o.symbols) q.name := by
  obtain ⟨mem,won⟩ := chosen hit
  obtain ⟨_,name,defined,vis,external⟩ := selected_visible_with _ _ _ _ won
  simp only [request,publicInterface] at name defined vis external
  have visible : publicRow s := by simp [publicRow,defined,vis,external]
  obtain ⟨o,ho,i,hi,tables⟩ := public_indexed mem visible
  obtain ⟨file,inNames⟩ := c.inScope.mp ho
  have same : o.node.soname = s.owner := by
    rw [Dso.symbols,symbolsOf,List.getElem?_map] at hi
    obtain ⟨⟨_,sym⟩,_,rfl⟩ := Option.map_eq_some_iff.mp hi
    rfl
  rw [name] at tables
  exact ⟨same ▸ inNames,name,visible,o,file,same,i,hi,tables⟩

theorem observed (move : Transition st (.lookup q) (.looked xs result) t) :
    ∃ f, st.get q.key = some f ∧ f.generation = q.generation ∧ allowed st q ∧
      xs = path st f q.mode ∧ result = answer st f q ∧ t = commit st q result := by
  cases move with
  | lookup mapped current ok => exact ⟨_,mapped,current,ok,rfl,rfl,rfl⟩

theorem untouched (move : Transition st (.lookup q) (.looked xs result) t) :
    st.keys = t.keys ∧ st.handles = t.handles ∧ st.globals = t.globals ∧ st.serial = t.serial ∧
      ∀ f ∈ st.frames, ∃ g ∈ t.frames, f.key = g.key ∧ f.generation = g.generation ∧
        f.image = g.image ∧ f.calls = g.calls := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := observed move
  refine ⟨?_,rfl,rfl,rfl,fun f h => ⟨retain q result f,List.mem_map_of_mem h,rfl,rfl,rfl,rfl⟩⟩
  simp [State.keys,commit,List.map_map,Function.comp_def,retain,Frame.key]

theorem unchanged (move : Transition st (.lookup q) (.looked xs none) t) :
    t = st ∧ ∀ w, ¬ SelectedWith c.config.dynamicWeak ((c.symbols xs).map publicInterface) (request q) w := by
  obtain ⟨f,_,_,_,rfl,miss,rfl⟩ := observed move
  have same : retain (c := c) q none = id := by funext g; simp [retain]
  have absent : selected st f q = none := by simpa [answer] using miss.symm
  exact ⟨by simp [commit,same,Unique.extend],missing.mp absent⟩

end Relr.Dynamic.Namespace.Lookup
