import MachoLinkBaldStubEntries

/-! For a stub of version 4, the Lean linker makes the same library of the tree as Bald. -/
namespace MachoLink.Bald.Stub
open CoreLink Read Yaml
set_option linter.unusedSimpArgs false

def fourKeys : List String := ["tbd-version","targets","uuids","flags","install-name","current-version","compatibility-version",
  "swift-abi-version","parent-umbrella","allowable-clients","reexported-libraries","exports","reexports","undefineds"]
def symbolKeys : List String := ["targets","symbols","objc-classes","objc-eh-types","objc-ivars","weak-symbols","thread-local-symbols"]

def fourExport (e : Node) : Result (For LibraryExport) := do
  known e symbolKeys
  return ⟨← readTargets e,← names e "weak-symbols" id⟩
def fourUmbrella (e : Node) : Result (For String) := do
  known e ["targets","umbrella"]
  let some u := e.get? "umbrella" | throw "missing umbrella"
  return ⟨← readTargets e,[← u.string "umbrella"]⟩

/-- What the Lean linker takes from a stub of version 4. -/
structure Four (rows : List (String × Node)) (st : Read.Stub) : Prop where
  keys : ∀ k v, (k,v) ∈ rows → k ∈ fourKeys
  name_ : rows.lookup "install-name" = some (.text st.installName)
  current : version (.table rows) "current-version" = .ok st.current
  compatibility : version (.table rows) "compatibility-version" = .ok st.compatibility
  targets : ∃ ts, readTargets (.table rows) = .ok (some ts) ∧ st.targets = ts.map (·,0)
  exports : ∃ xs, ["exports","reexports"].mapM (Node.table rows).items = Except.ok xs ∧ xs.flatten.mapM fourExport = Except.ok st.exports
  umbrella : ∃ xs, (Node.table rows).items "parent-umbrella" = Except.ok xs ∧ xs.mapM fourUmbrella = Except.ok st.umbrella
  reexports : entries (.table rows) "reexported-libraries" "libraries" ["targets","libraries"] = .ok st.reexports
  clients : entries (.table rows) "allowable-clients" "clients" ["targets","clients"] = .ok st.clients
  runpaths : st.runpaths = []

theorem four_is {rows : List (String × Node)} {st : Read.Stub} (h : readFour (.table rows) = .ok st) : Four rows st := by
  unfold readFour at h
  obtain ⟨_,h1,h⟩ := ok_split h
  obtain ⟨xs,h3,h⟩ := ok_split h
  obtain ⟨es,h2,h⟩ := ok_split h
  cases n : rows.lookup "install-name" with
  | none => simp only [Node.get?,n] at h; cases h
  | some v =>
  simp only [Node.get?,n] at h
  obtain ⟨o,h4,h⟩ := ok_split h
  cases o with
  | none => cases h
  | some ts =>
  simp only at h
  obtain ⟨ys,h6,h⟩ := ok_split h
  obtain ⟨us,h5,h⟩ := ok_split h
  obtain ⟨name_,h7,h⟩ := ok_split h
  obtain ⟨cur,h8,h⟩ := ok_split h
  obtain ⟨com,h9,h⟩ := ok_split h
  obtain ⟨re,h10,h⟩ := ok_split h
  obtain ⟨cl,h11,h⟩ := ok_split h
  cases h
  cases v with
  | list => cases h7
  | table => cases h7
  | text w =>
  cases h7
  exact ⟨fun k v m => known_is h1 m,n,h8,h9,⟨ts,h4,rfl⟩,⟨xs,h3,h2⟩,⟨ys,h6,h5⟩,h10,h11,rfl⟩

/-- Only these have entries. -/
theorem sections_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (v : rows.lookup "tbd-version" = some (.text "4"))
    {sec items e} (m : (sec,.list items) ∈ rows) (i : .table e ∈ items) : sec ∈ ignored ∨ sec ∈ ["exports","reexports","parent-umbrella","allowable-clients","reexported-libraries"] := by
  have k := f.keys _ _ m
  have l := (mem_lookup d).mp m
  have ver {key n} (h : version (.table rows) key = .ok n) : sec ≠ key := by
    rintro rfl
    unfold version at h
    simp only [Node.get?,l] at h
    obtain ⟨_,h,_⟩ := ok_split h
    cases h
  simp only [fourKeys,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; rw [v] at l; cases l
  · subst h
    obtain ⟨ts,h,_⟩ := f.targets
    unfold readTargets at h
    split at h
    · cases h
    obtain ⟨ws,h,_⟩ := ok_split h
    unfold Node.strings at h
    obtain ⟨xs,h1,h⟩ := ok_split h
    rcases items_is h1 with ⟨_,x | x⟩ | x <;> rw [x] at l <;> cases l
    exact absurd i (texts_only h)
  · exact .inl (by rw [h]; decide)
  · exact .inl (by rw [h]; decide)
  · subst h; rw [f.name_] at l; cases l
  · exact absurd h (ver f.current)
  · exact absurd h (ver f.compatibility)
  · exact .inl (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inl (by rw [h]; decide)

/-- What the first four sections of exports say. -/
theorem symbols_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r) (v : rows.lookup "tbd-version" = some (.text "4"))
    {on : Option (List String) → Bool} {w : Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all (·.any w))
    {N : Kind → String → List String} {Q : LibraryExport → Prop} {x : String}
    (rel : ∀ e xs sec, Distinct e → names (.table e) "weak-symbols" id = .ok xs → (∀ k v, (k,v) ∈ e → k ∈ symbolKeys) → sec ∉ ignored → sec ≠ "parent-umbrella" →
      ((∃ y ∈ xs, Q y) ↔ x ∈ e.flatMap fun (k,v) => symbols_ 4 N sec k v)) :
    x ∈ gather on (symbols_ 4 N) nothing rows ↔ ∃ y ∈ pick w st.exports, Q y := by
  obtain ⟨xs,h1,h2⟩ := f.exports
  obtain ⟨a,xs1,e1,h3,rfl⟩ := mapM_cons_ok h1
  obtain ⟨b,xs2,e2,h4,rfl⟩ := mapM_cons_ok h3
  cases h4
  have flat : (a::b::List.reverse []).flatten = a++b := by simp
  rw [flat] at h2
  -- Both read the same entry.
  have one {e z} (h : fourExport (.table e) = .ok z) : ∃ xs, readTargets (.table e) = .ok z.targets ∧ names (.table e) "weak-symbols" id = .ok xs ∧ z.items = xs ∧ ∀ k v, (k,v) ∈ e → k ∈ symbolKeys := by
    unfold fourExport at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    exact ⟨xs,t,n,rfl,fun _ _ m => known_is k m⟩
  rw [mem_gather]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    by_cases n1 : sec ∈ ignored
    · have := symbols_idle (v := 4) (names := N) sec n1
      simp only [this] at h
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      cases h
    have use (key : String) (k : sec = key) {xs} (e1 : (Node.table rows).items key = .ok xs) (sub : ∀ y ∈ xs, y ∈ a++b) (n2 : key ≠ "parent-umbrella") : ∃ y ∈ pick w st.exports, Q y := by
      subst k
      obtain ⟨z,mz,hz⟩ := (mapM_mem h2).2 _ (sub _ ((mem_items d e1).mpr ⟨items,m,i⟩))
      obtain ⟨xs,r1,r2,r3,r4⟩ := one hz
      obtain ⟨y,my,q⟩ := (rel e xs sec (entry_at neat n1 m i) r2 r4 n1 n2).mpr h
      refine ⟨y,mem_pick.mpr ⟨z,mz,?_,r3 ▸ my⟩,q⟩
      rw [← same e _ r1 (fun v m => absurd (r4 _ _ m) (by decide))]; exact o
    have other {key what} {zs : List (For String)} (k : sec = key) (h' : entries (.table rows) key what ["targets",what] = .ok zs) (no : ∀ k ∈ ["targets",what], kindOf 4 k = none) (ne : (["targets",what] : List String).isEmpty = false) : False := by
      subst k
      unfold entries at h'
      obtain ⟨ys,h1,h'⟩ := ok_split h'
      obtain ⟨z,_,h'⟩ := (mapM_mem h').2 _ ((mem_items d h1).mpr ⟨items,m,i⟩)
      obtain ⟨_,k,_⟩ := ok_split (α := Unit) h'
      rw [no_kind fun k' v' m => no _ (known_is k m)] at h
      cases h
    rcases (sections_four f d v m i).resolve_left n1 |> (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ·) with k | k | k | k | k
    · exact use _ k e1 (fun y m => List.mem_append.mpr (.inl m)) (by decide)
    · exact use _ k e2 (fun y m => List.mem_append.mpr (.inr m)) (by decide)
    · subst k
      obtain ⟨⟨k,v⟩,_,h⟩ := List.mem_flatMap.mp h
      simp [symbols_] at h
    · exact (other k f.clients (by decide) rfl).elim
    · exact (other k f.reexports (by decide) rfl).elim
  · rintro ⟨y,my,q⟩
    obtain ⟨z,mz,o,i⟩ := mem_pick.mp my
    obtain ⟨n,mn,hz⟩ := (mapM_mem h2).1 _ mz
    have hz' := hz
    unfold fourExport at hz'
    obtain ⟨_,k,_⟩ := ok_split hz'
    obtain ⟨e,rfl⟩ := table_known k
    obtain ⟨xs,r1,r2,r3,r4⟩ := one hz
    have o' : on (aims e) = true := by rw [same e _ r1 (fun v m => absurd (r4 _ _ m) (by decide))]; exact o
    rcases List.mem_append.mp mn with m | m
    · obtain ⟨ys,m,i'⟩ := (mem_items d e1).mp m
      exact ⟨_,ys,e,m,i',o',(rel e xs "exports" (entry_at neat (by decide) m i') r2 r4 (by decide) (by decide)).mp ⟨y,r3 ▸ i,q⟩⟩
    · obtain ⟨ys,m,i'⟩ := (mem_items d e2).mp m
      exact ⟨_,ys,e,m,i',o',(rel e xs "reexports" (entry_at neat (by decide) m i') r2 r4 (by decide) (by decide)).mp ⟨y,r3 ▸ i,q⟩⟩

/-- An entry of a list of libraries or clients. -/
def Named_ (what : String) (e : List (String × Node)) (z : For String) : Prop :=
  readTargets (.table e) = .ok z.targets ∧ z.items = wordsOf (e.lookup what) ∧ ∀ k v, (k,v) ∈ e → k ∈ ["targets",what]

theorem entries_is {rows : List (String × Node)} {key what} {zs : List (For String)} (h : entries (.table rows) key what ["targets",what] = .ok zs) :
    ∃ xs, (Node.table rows).items key = .ok xs ∧ (∀ z ∈ zs, ∃ e, .table e ∈ xs ∧ Named_ what e z) ∧ ∀ e, .table e ∈ xs → ∃ z ∈ zs, Named_ what e z := by
  unfold entries at h
  obtain ⟨xs,h1,h⟩ := ok_split h
  refine ⟨xs,h1,fun z m => ?_,fun e m => ?_⟩
  · obtain ⟨n,mn,h⟩ := (mapM_mem h).1 _ m
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    obtain ⟨e,rfl⟩ := table_known k
    exact ⟨e,mn,t,strings_is n,fun _ _ m => known_is k m⟩
  · obtain ⟨z,mz,h⟩ := (mapM_mem h).2 _ m
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    exact ⟨_,mz,t,strings_is n,fun _ _ m => known_is k m⟩

/-- What a list of libraries or clients says. -/
theorem entries_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r) (v : rows.lookup "tbd-version" = some (.text "4"))
    {on : Option (List String) → Bool} {P : List Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all P)
    {part : Part} {g : String → Bool} (l : Listed part g) {key what} {zs : List (For String)} (h : entries (.table rows) key what ["targets",what] = .ok zs)
    (g1 : g what = true) (g2 : ∀ k ∈ symbolKeys, g k = false) (what_ : "archs" ∉ ["targets",what]) (kn : key ∉ ignored ∧ key ≠ "parent-umbrella")
    (g3 : key = "allowable-clients" ∧ g "libraries" = false ∨ key = "reexported-libraries" ∧ g "clients" = false) {x : String} :
    x ∈ gather on part nothing rows ↔ ∃ z ∈ zs, z.targets.all P = true ∧ x ∈ z.items := by
  have g0 : g "targets" = false := g2 _ (by decide)
  obtain ⟨xs,h1,i1,i2⟩ := entries_is h
  rw [mem_gather]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    obtain ⟨⟨k,w⟩,mk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨n1,n2,gk,ws,t,mw⟩ := l.found h
    have refuse {ks : List String} (all : ∀ k v, (k,v) ∈ e → k ∈ ks) (no : ∀ k ∈ ks, g k = false) : False := by rw [no k (all _ _ mk)] at gk; cases gk
    have here (e0 : sec = key) : ∃ z ∈ zs, z.targets.all P = true ∧ x ∈ z.items := by
      subst e0
      obtain ⟨z,mz,t1,t2,t3⟩ := i2 e ((mem_items d h1).mpr ⟨items,m,i⟩)
      refine ⟨z,mz,by rw [← same e _ t1 fun v m => what_ (t3 _ _ m)]; exact o,?_⟩
      rw [t2]
      refine (mem_words (entry_at neat n1 m i)).mpr ⟨w,ws,?_,t,mw⟩
      have := t3 _ _ mk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl | rfl
      · rw [g0] at gk; cases gk
      · exact mk
    have other {key' what'} {zs' : List (For String)} (e0 : sec = key') (h' : entries (.table rows) key' what' ["targets",what'] = .ok zs') (no : g what' = false) : False := by
      subst e0
      obtain ⟨xs',h1',_,i2'⟩ := entries_is h'
      obtain ⟨z,mz,t1,t2,t3⟩ := i2' e ((mem_items d h1').mpr ⟨items,m,i⟩)
      exact refuse t3 (by simp [g0,no])
    have exports_ {key'} (e0 : sec = key') (k' : key' ∈ ["exports","reexports"]) : False := by
      subst e0
      obtain ⟨ys,h1',h2'⟩ := f.exports
      obtain ⟨zs',mz,e1⟩ := (mapM_mem h1').2 _ k'
      obtain ⟨z,_,h'⟩ := (mapM_mem h2').2 (.table e) (List.mem_flatten.mpr ⟨zs',mz,(mem_items d e1).mpr ⟨items,m,i⟩⟩)
      unfold fourExport at h'
      obtain ⟨_,k,_⟩ := ok_split h'
      exact refuse (fun _ _ m => known_is k m) g2
    rcases (sections_four f d v m i).resolve_left n1 |> (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ·) with k | k | k | k | k
    · exact (exports_ k (by decide)).elim
    · exact (exports_ k (by decide)).elim
    · exact absurd k n2
    · rcases g3 with ⟨a,b⟩ | ⟨a,b⟩
      · exact here (k.trans a.symm)
      · exact (other k f.clients b).elim
    · rcases g3 with ⟨a,b⟩ | ⟨a,b⟩
      · exact (other k f.reexports b).elim
      · exact here (k.trans a.symm)
  · rintro ⟨z,mz,o,i⟩
    obtain ⟨e,m,t1,t2,t3⟩ := i1 z mz
    obtain ⟨ys,m,i'⟩ := (mem_items d h1).mp m
    rw [t2] at i
    obtain ⟨v,ws,mv,t,mw⟩ := (mem_words (entry_at neat kn.1 m i')).mp i
    exact ⟨key,ys,e,m,i',by rw [same e _ t1 fun v m => what_ (t3 _ _ m)]; exact o,List.mem_flatMap.mpr ⟨_,mv,l.all kn.1 kn.2 g1 t mw⟩⟩

theorem umbrella_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r)
    {on : Option (List String) → Bool} {w : Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all (·.any w)) :
    gather on umbrella_ covers rows = pick w st.umbrella := by
  obtain ⟨xs,h1,h2⟩ := f.umbrella
  unfold gather
  rw [one_key (k := "parent-umbrella") (distinct_reversed.mpr d),look_reverse d]
  · have items_ : ∀ {xs : List Node} {us}, (∀ e, .table e ∈ xs → Distinct e) → xs.mapM fourUmbrella = Except.ok us → xs.flatMap (ofEntry on umbrella_ "parent-umbrella") = pick w us := by
      intro xs
      induction xs with
      | nil => intro us _ h; cases h; rfl
      | cons x xs ih =>
        intro us de h
        obtain ⟨z,zs,hz,h',e0⟩ := mapM_cons_ok h
        subst e0
        clear h
        unfold fourUmbrella at hz
        obtain ⟨_,k,h⟩ := ok_split hz
        clear hz
        obtain ⟨e,e0⟩ := table_known k
        subst e0
        rw [List.flatMap_cons,ih (fun e m => de e (List.mem_cons_of_mem _ m)) h']
        have ke : ∀ k v, (k,v) ∈ e → k ∈ ["targets","umbrella"] := fun _ _ m => known_is k m
        cases u : e.lookup "umbrella" with
        | none => simp only [Node.get?,u] at h; cases h
        | some v =>
        simp only [Node.get?,u] at h
        obtain ⟨o,t,h⟩ := ok_split h
        obtain ⟨ws,n,h⟩ := ok_split h
        cases h
        cases v with
        | list => cases n
        | table => cases n
        | text v =>
        cases n
        have all : e.flatMap (fun (k,v) => umbrella_ "parent-umbrella" k v) = [ws] := by
          rw [one_key (k := "umbrella") (de e List.mem_cons_self),u]
          · simp [umbrella_,isAim]
          · rintro ⟨k,v⟩ m n
            have := ke _ _ m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at this
            rcases this with rfl | rfl
            · simp [umbrella_,isAim]
            · exact absurd rfl n
        unfold ofEntry pick
        simp only [all,same e _ t fun v m => absurd (ke _ _ m) (by decide),List.filter_cons]
        split <;> simp
    rcases items_is h1 with ⟨rfl,e | e⟩ | e
    · rw [e,← Except.ok.inj h2]; rfl
    · rw [e,← Except.ok.inj h2]; simp [ofRow,pick]
    · rw [e]; exact items_ (fun e' m => entry_at neat (by decide) ((mem_lookup d).mpr e) m) h2
  · rintro ⟨k,v⟩ _ n
    cases v with
    | table => rfl
    | text => simp [ofRow,covers,n]
    | list xs =>
      simp only [ofRow]
      rw [List.flatMap_eq_nil_iff]
      intro x _
      cases x with
      | table e => simp only [ofEntry]; split <;> simp [umbrella_,n]
      | _ => rfl

theorem bare_four : bare 4 = id := by
  funext s
  unfold bare
  split <;> rfl

theorem Four.turn {rows : List (String × Node)} {st : Read.Stub} (d : Distinct rows) (f : Four rows.reverse st) : Four rows st := by
  have get_ (k : String) : (Node.table rows.reverse).get? k = (Node.table rows).get? k := look_reverse d
  have items_ : (Node.table rows.reverse).items = (Node.table rows).items := by funext k; unfold Node.items; simp only [get_]
  have strings_ : (Node.table rows.reverse).strings = (Node.table rows).strings := by funext k; unfold Node.strings; rw [items_]
  have version_ {k} : version (.table rows.reverse) k = version (.table rows) k := by unfold version; rw [get_]
  have targets_ : readTargets (.table rows.reverse) = readTargets (.table rows) := by unfold readTargets; simp only [get_,strings_]
  have entries_ {k w a} : entries (.table rows.reverse) k w a = entries (.table rows) k w a := by unfold entries; rw [items_]
  exact ⟨fun k v m => f.keys k v (List.mem_reverse.mpr m),look_reverse d ▸ f.name_,version_ ▸ f.current,version_ ▸ f.compatibility,targets_ ▸ f.targets,items_ ▸ f.exports,items_ ▸ f.umbrella,
    entries_ ▸ f.reexports,entries_ ▸ f.clients,f.runpaths⟩

/-- The same library for a document of version 4. -/
theorem choose_four {want a} (fit : Fitting want a) {s : State} {t : Tree} (h : Says a s t) (dt : t.Distinct) (d : Distinct t.rows) (four : s.version = 4)
    (tag : t.rows.lookup "tbd-version" = some (.text "4")) {st : Read.Stub} (run : readFour (.table t.rows.reverse) = .ok st) (path : String) :
    (s.here a = some true ↔ (st.choose path want s.implicit).isSome = true) ∧ ∀ l, st.choose path want s.implicit = some l → Agrees a s l := by
  have f := (four_is run).turn d
  have neat := dt.neat
  have named : s.name = some st.installName := by
    have := h.name_.symm.trans f.name_
    cases x : s.name with
    | none => rw [x] at this; cases this
    | some w => rw [x] at this; cases this; rfl
  have none_ : s.platform = none := by
    cases x : s.platform with
    | none => rfl
    | some w =>
      have := h.platform
      rw [x] at this
      exact absurd (f.keys _ _ (lookup_mem this)) (by decide)
  obtain ⟨ts,ht,hs⟩ := f.targets
  have here_ : (s.here a = some true) = (ts.any (st.runs want s.implicit) = true) := by
    have aimed := h.targets
    unfold Aimed at aimed
    rcases targets_is ht with ⟨_,x⟩ | ⟨v,ts',h1,x,h2⟩
    · cases x
    cases x
    cases x : s.targets with
    | none => rw [x] at aimed; rw [aimed.1] at h1; cases h1
    | some ws =>
      rw [x] at aimed
      obtain ⟨v',tx,⟨l,_⟩ | ⟨_,l⟩⟩ := aimed
      · rw [l] at h1; cases h1
        rw [tx] at h2
        exact here_four fit named none_ x h2
      · rw [l] at h1; cases h1
  have mine : (st.targets.filter fun t => st.runs want s.implicit t.1).isEmpty = !ts.any (st.runs want s.implicit) := by
    rw [hs]; exact filter_empty
  unfold Read.Stub.choose
  simp only
  rw [mine]
  cases any_ : ts.any (st.runs want s.implicit) with
  | false =>
    rw [any_] at here_
    simp only [Bool.not_false,ite_true,Option.isSome_none,Bool.false_eq_true,iff_false]
    exact ⟨fun x => by rw [here_] at x; exact absurd x (by decide),fun l x => absurd x (by simp)⟩
  | true =>
  rw [any_] at here_
  have here : s.here a = some true := by rw [here_]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,Option.isSome_some,iff_true]
  refine ⟨here,fun l e => ?_⟩
  cases e
  have on_ : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → s.on a (aims e) = o.all (·.any (st.runs want s.implicit)) := fun e o r n => on_four fit named r n here
  have any1 : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → anyone (aims e) = o.all (!·.isEmpty) := fun e o r n => anyone_four r n
  have names_ {e xs sec} (de : Distinct e) (n : names (.table e) "weak-symbols" id = .ok xs) (k : ∀ k v, (k,v) ∈ e → k ∈ symbolKeys) (n1 : sec ∉ ignored) (n2 : sec ≠ "parent-umbrella") :=
    entry_names de (ver := 4) (by decide) (show names (.table e) (weakKey 4) (bare 4) = .ok xs by rw [bare_four]; exact n)
      (fun k' m => by
        cases x : e.lookup k' with
        | none => rfl
        | some v =>
          have : ∀ k ∈ ["global","thread_local","objc_class","objc_eh_type","objc_ivar"], k ∉ symbolKeys := by decide
          exact absurd (k _ _ (lookup_mem x)) (this _ m)) (fun l => absurd l (by decide)) n1 n2
  have clients_ {x} : x ∈ gather anyone Stub.clients_ nothing t.rows ↔ x ∈ Read.distinct ((st.clients.filter fun x => x.targets.all (!·.isEmpty)).flatMap (·.items)) := by
    rw [entries_four f d neat tag any1 listed_clients f.clients (by decide) (by decide) (by decide) (by decide) (.inl ⟨rfl,by decide⟩),mem_distinct,List.mem_flatMap]
    constructor
    · rintro ⟨z,m,o,i⟩; exact ⟨z,List.mem_filter.mpr ⟨m,o⟩,i⟩
    · rintro ⟨z,m,i⟩; exact ⟨z,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,i⟩
  refine ⟨named,given f.current h.current,given f.compatibility h.compatibility,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,fun r x => ?_,fun l => ?_,fun r => ?_⟩
  · rw [h.exports,List.mem_filter,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).1 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.weak,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x ∧ y.weak = true) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).2.1 x]
    simp only [mem_distinct]
  · rw [h.threads,List.mem_filter,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x ∧ y.threadLocal = true) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).2.2 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.reexports,entries_four f d neat tag on_ listed_libraries f.reexports (by decide) (by decide) (by decide) (by decide) (.inr ⟨rfl,by decide⟩)]
    simp only [List.mem_mergeSort,mem_distinct,mem_pick]
  · rw [h.clients,r]; exact clients_
  · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ l
    exact limited_of h (clients_.mpr m)
  · rw [h.umbrella,r,umbrella_four f d neat on_]; rfl


end MachoLink.Bald.Stub
