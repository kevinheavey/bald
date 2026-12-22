import DynNamespaceLookupProofs

namespace Relr.Dynamic.Namespace.Lookup
variable {c : Catalog} {st t u : State c} {f g : Frame c} {q : Query} {s : Symbol}
    {xs : Names} {result : Option Symbol}

private theorem suffix {keys : Names} {caller k : NameBytes}
    (mem : k ∈ (keys.dropWhile (· != caller)).tail) :
    ∃ before after, keys = before ++ caller::after ∧ caller ∉ before ∧ k ∈ after := by
  induction keys with
  | nil => simp at mem
  | cons a l ih =>
    by_cases h : a = caller
    · subst a
      exact ⟨[],l,rfl,by simp,by simpa using mem⟩
    obtain ⟨pre,post,eq,ne,inside⟩ := ih (by simpa [h] using mem)
    exact ⟨a::pre,post,by simp [eq],by simp [Ne.symm h,ne],inside⟩

/-- Once the first requester is gone, a surviving mapping is its
own loader root even if that SONAME has been mapped again. -/
theorem detached (past : Across st t) (before : f ∈ st.frames) (later : g ∈ t.frames)
    (name : f.key = g.key) (gen : f.generation = g.generation) {key : NameBytes}
    (first : opener f.origin f.key = some key)
    (gone : ∀ p ∈ t.frames, p.key = key → p.generation ≠ f.generation) :
    top t g.origin g = g := by
  have keep := (past.survives before later name gen).1
  rw [keep.origin,name] at first
  rw [top]
  split
  · rfl
  · rename_i p found
    obtain ⟨opened,hit,same⟩ := parent_iff.mp found
    exact False.elim (gone p (List.mem_of_find?_eq_some hit)
      (Option.some.inj (opened.symm.trans first)) (same.trans gen.symm))

theorem nextScope (move : Transition st (.lookup q) (.looked xs result) t)
    (next : q.mode = .next) {k : NameBytes} (mem : k ∈ xs) :
    ∃ f before after, st.get q.key = some f ∧
      loader st f = before ++ q.key::after ∧ q.key ∉ before ∧ k ∈ after := by
  obtain ⟨f,hit,_,_,rfl,_,_⟩ := observed move
  have key : f.key = q.key := by simpa using List.find?_some hit
  rw [next] at mem
  obtain ⟨pre,post,h⟩ := suffix mem
  exact ⟨f,pre,post,hit,by rw [← key]; exact h⟩

/-- DT_SYMBOLIC/DF_SYMBOLIC changes priority, never membership. A
resident caller already occurs in at least one local search list. -/
theorem defaultScope (valid : Valid st) (mem : f ∈ st.frames) :
    let scope := f.scope st.globals
    let order := path st f .defaultScope
    order.Perm scope ∧ (if f.obj.dir.symbolic then order = f.key :: scope.erase f.key
                        else order = scope) := by
  have coherent := valid.listed.2.2.2 _ mem
  obtain ⟨_,_,_,_,groups,all⟩ := coherent
  have self : f.key ∈ f.scope st.globals := by
    apply (f.scope_exact _ _).mpr
    cases h : f.locals with
    | nil => simp [h] at groups
    | cons g gs => exact .inr ⟨g,by simp,(all g (by simp [h])).2.1⟩
  dsimp only [path]
  split
  · exact ⟨(List.perm_cons_erase self).symm,rfl⟩
  exact ⟨.refl _,rfl⟩

theorem liveScope (valid : Valid st) (mem : f ∈ st.frames) (mode : Mode) :
    path st f mode ⊆ st.keys := by
  have globals (k) (hk : k ∈ st.globals) := valid.listed.2.2.1 k (List.mem_append_left _ hk)
  have localGroups := (valid.listed.2.2.2 _ mem).2.2.2.2.2
  intro k hk
  cases mode with
  | handle => exact valid.groupLive (g := f.home) (List.mem_map_of_mem (f := Frame.key) mem) hk
  | defaultScope =>
    have visible := (defaultScope valid mem).1.mem_iff.mp hk
    rcases (f.scope_exact _ _).mp visible with global|⟨group,member,inside⟩
    · exact globals k global
    exact (localGroups group member).2.2 k inside
  | next =>
    obtain ⟨pre,post,eq,_,inside⟩ := suffix hk
    have belongs : k ∈ loader st f := by rw [eq]; simp [inside]
    have root := (top_live (origin := f.origin) mem).1
    simp only [loader] at belongs
    split at belongs
    · exact globals k belongs
    exact valid.groupLive (g := (top st f.origin f).home)
      (List.mem_map_of_mem (f := Frame.key) root) belongs

theorem found (valid : Valid st) (move : Transition st (.lookup q) (.looked xs (some s)) t) :
    s.owner ∈ st.keys ∧ s.name = q.name ∧
      ∃ f localRow, st.get q.key = some f ∧ selected st f q = some localRow ∧
        localRow.owner ∈ xs ∧ Unique.canonical st.unique localRow = s ∧
        (s = localRow ∨ s.unique = true ∧ s.owner ∈ st.permanent) := by
  obtain ⟨f,hf,_,_,rfl,eq,_⟩ := observed move
  obtain ⟨r,win,rfl⟩ := Option.map_eq_some_iff.mp eq.symm
  obtain ⟨owner,name,_⟩ := indexed win
  have present := liveScope valid (valid.lookup.mp hf).1 q.mode owner
  suffices h : Unique.canonical st.unique r = r ∨
      ∃ a, Unique.canonical st.unique r = a ∧ a.unique ∧ a.name = q.name ∧ a.owner ∈ st.permanent by
    rcases h with same | ⟨a,ha,hu,hn,hp⟩
    · exact ⟨by rw [same]; exact present,by rw [same,name],f,r,hf,win,owner,rfl,.inl same⟩
    · rw [ha]
      exact ⟨valid.listed.2.2.1 _ (by simp [State.root,hp]),hn,f,r,hf,win,owner,ha,.inr ⟨hu,hp⟩⟩
  unfold Unique.canonical
  split
  · cases registered : Unique.find st.unique r.name with
    | none => exact .inl rfl
    | some a =>
      obtain ⟨u,p,_⟩ := valid.canonical registered
      have same : a.name = r.name := by simpa using List.find?_some registered
      exact .inr ⟨a,rfl,u,same.trans name,p⟩
  · exact .inl rfl

theorem registered (valid : Valid st) (move : Transition st (.lookup q) (.looked xs (some s)) t)
    (unique : s.unique) : Unique.find t.unique q.name = some s ∧ s.owner ∈ t.permanent := by
  obtain ⟨_,name,_,r,_,_,_,canonical,_⟩ := found valid move
  have prior : Unique.find st.unique s.name = none ∨ Unique.find st.unique s.name = some s := by
    by_cases u : r.unique
    · cases h : Unique.find st.unique r.name with
      | none =>
        have same : r = s := by simpa [Unique.canonical,u,h] using canonical
        exact .inl (same ▸ h)
      | some a =>
        have same : a = s := by simpa [Unique.canonical,u,h] using canonical
        have eq : a.name = r.name := by simpa using List.find?_some h
        rw [← same,eq]
        exact .inr h
    · have same : r = s := by simpa [Unique.canonical,u] using canonical
      exact False.elim (u (same ▸ unique))
  obtain ⟨_,_,_,_,_,_,rfl⟩ := observed move
  rw [← name]
  constructor
  · simp only [commit,Unique.extend_find]
    rcases prior with miss|hit
    · rw [miss]; simp [Unique.find,unique]
    · rw [hit]; rfl
  · by_cases h : s.owner ∈ st.permanent <;> simp [commit,unique,h]

/-- If DEFAULT reaches outside the caller's normal dependencies,
closing the selected provider cannot retire it while the original
caller generation lives. This holds over arbitrary later operations. -/
theorem lifetime (move : Transition st (.lookup q) (.looked xs (some s)) t)
    (kind : q.mode = .defaultScope) (caller : st.get q.key = some f) (outside : s.owner ∉ f.home.order)
    (span : Across t u) (later : g ∈ u.frames) (key : g.key = q.key) (gen : g.generation = q.generation) :
    ∃ a ∈ t.frames, a.key = s.owner ∧ ∃ b ∈ u.frames,
      b.key = s.owner ∧ b.generation = a.generation := by
  obtain ⟨x,hit,current,_,_,_,rfl⟩ := observed move
  have same : x = f := Option.some.inj (hit.symm.trans caller)
  subst x
  have name : f.key = q.key := by simpa using List.find?_some caller
  let user := retain q (some s) f
  have hu : user ∈ (commit st q (some s)).frames := List.mem_map_of_mem (List.mem_of_find?_eq_some caller)
  have pin : s.owner ∈ user.node.needed := by
    apply List.mem_append_left
    apply List.mem_append_right
    by_cases h : s.owner ∈ f.lookups <;> simp [user,retain,h,kind,name,outside]
  have resident := (span.states.1.listed.2.2.2 _ hu).2.2.1 _ pin
  obtain ⟨a,ha,eq⟩ := List.mem_map.mp resident
  obtain ⟨b,hb,kept⟩ := (span.survives hu later (name.trans key.symm) (current.trans gen.symm)).2
    a ha (eq.symm ▸ pin)
  exact ⟨a,ha,eq,b,hb,kept.key.symm.trans eq,kept.generation.symm⟩

end Relr.Dynamic.Namespace.Lookup
