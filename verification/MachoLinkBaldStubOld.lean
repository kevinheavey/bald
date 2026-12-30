import MachoLinkBaldStubEntries

/-! For a stub of versions 1 to 3, the Lean linker makes the same library of the tree as Bald. -/
namespace MachoLink.Bald.Stub
open CoreLink Read Yaml
set_option linter.unusedSimpArgs false

/-! Architectures -/

def oldNames : List String := ["zippered","macosx","iosmac"]++platformNames.map (·.1)

/-- What an entry for this platform is for, whatever architecture of a family it names. -/
def suits (arch : String) (platform : Nat) (implicit : Bool) (ps : List Nat) : Bool :=
  ps.any fun p => stubPlatform arch p == platform || implicit && platform == 6 && stubPlatform arch p == 1

theorem suits_table (arch : Arch) : ∀ p ∈ oldNames, ∀ q ∈ platformNames, ∀ implicit, ∀ c ∈ family arch,
    (match stubPlatforms p with | .ok ps => !ps.isEmpty && suits c q.2 implicit ps == isPlatform (archName arch) q.1 implicit p | .error _ => true) = true := by
  cases arch <;> decide +kernel

theorem platform_name {p ps} (h : stubPlatforms p = .ok ps) : p ∈ oldNames := by
  unfold stubPlatforms at h
  split at h
  · decide
  · decide
  · decide
  · cases e : platformNames.lookup p with
    | none => rw [e] at h; cases h
    | some n => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,lookup_mem e,rfl⟩))

theorem suits_is {want a} (fit : Fitting want a) {p ps} (h : stubPlatforms p = .ok ps) {c} (m : (family want.arch).contains c = true) {implicit : Bool} :
    ps ≠ [] ∧ suits c want.platform implicit ps = isPlatform a.cpu a.platform implicit p := by
  have := suits_table want.arch p (platform_name h) _ (lookup_mem fit.platform) implicit c (by simpa using m)
  rw [h] at this
  simp only [Bool.and_eq_true,beq_iff_eq] at this
  rw [fit.cpu]
  exact ⟨by simpa using this.1,this.2⟩

theorem archs_is {rows : List (String × Node)} {ps ts} (h : readArchs ps (.table rows) = .ok ts) :
    ∃ v, rows.lookup "archs" = some v ∧ (∀ w ∈ (texts v).getD [], w.toList.contains '-' = false) ∧ ts = ((texts v).getD []).flatMap fun w => ps.map fun p => (w,stubPlatform w p) := by
  unfold readArchs at h
  obtain ⟨_,h1,h⟩ := ok_split h
  obtain ⟨ws,h2,h⟩ := ok_split h
  obtain ⟨_,h3,h⟩ := ok_split h
  cases h
  have h1 := ok_require h1
  have h3 := ok_require h3
  cases e : rows.lookup "archs" with
  | none => simp [Node.get?,e] at h1
  | some v =>
    have := strings_is h2
    rw [e] at this
    obtain rfl : ws = (texts v).getD [] := this
    exact ⟨v,rfl,by simpa using h3,rfl⟩

theorem arch_self {w : String} (h : w.toList.contains '-' = false) : archOf w = w := by
  unfold archOf
  rw [while_all fun c m => ?_,String.ofList_toList]
  simp only [bne_iff_ne]
  rintro rfl
  exact absurd (List.contains_iff_mem.mpr m) (by rw [h]; decide)

theorem exact_old {cpu platform implicit} : ∀ {ws : List String}, (∀ w ∈ ws, w.toList.contains '-' = false) → ws.any (isExact cpu platform implicit) = ws.any (hasCpu cpu)
  | [], _ => rfl
  | w::ws, h => by
    rw [List.any_cons,List.any_cons,exact_old fun w m => h w (List.mem_cons_of_mem _ m)]
    unfold isExact
    rw [h w List.mem_cons_self]; simp

theorem any_old {want a} (fit : Fitting want a) {implicit : Bool} {st : Read.Stub} {p ps} (h : stubPlatforms p = .ok ps) : ∀ {ws : List String}, (∀ w ∈ ws, w.toList.contains '-' = false) →
    (ws.flatMap fun w => ps.map fun p => (w,stubPlatform w p)).any (st.runs want implicit) = (ws.any (hasCpu a.cpu) && (isPlatform a.cpu a.platform implicit p || exemptName st.installName))
  | [], _ => rfl
  | w::ws, no => by
    rw [List.flatMap_cons,List.any_append,List.any_cons,any_old fit h fun w m => no w (List.mem_cons_of_mem _ m)]
    have c := cpu_is (arch := want.arch) (w := w)
    rw [arch_self (no w List.mem_cons_self),← fit.cpu] at c
    have one : (ps.map fun p => (w,stubPlatform w p)).any (st.runs want implicit) = (hasCpu a.cpu w && (isPlatform a.cpu a.platform implicit p || exemptName st.installName)) := by
      rw [List.any_map]
      unfold Stub.runs
      cases x : hasCpu a.cpu w with
      | false => rw [x] at c; simp only [Function.comp_def,c,Bool.false_and]; simp
      | true =>
        rw [x] at c
        obtain ⟨some_,s⟩ := suits_is fit h c (implicit := implicit)
        simp only [Function.comp_def,c,Bool.true_and]
        rw [← s]
        unfold suits exemptName
        cases anyPlatform.contains st.installName with
        | false => simp
        | true => obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil some_; simp
    rw [one]
    cases hasCpu a.cpu w <;> cases ws.any (hasCpu a.cpu) <;> simp

theorem aims_old {e : List (String × Node)} {ps ts} (h : readArchs ps (.table e) = .ok ts) (no : ∀ v, ("targets",v) ∉ e) :
    ∃ ws, aims e = some ws ∧ (∀ w ∈ ws, w.toList.contains '-' = false) ∧ ts = ws.flatMap fun w => ps.map fun p => (w,stubPlatform w p) := by
  obtain ⟨v,l,n,r⟩ := archs_is h
  refine ⟨_,?_,n,r⟩
  rw [aims_is (key := "archs") (by decide) fun k v m i => ?_,l]; rfl
  rcases (by simpa [isAim] using i : k = "targets" ∨ k = "archs") with h | h
  · subst h; exact absurd m (no v)
  · exact h

theorem here_old {want a} (fit : Fitting want a) {s : State} {st : Read.Stub} (named : s.name = some st.installName) {p ps ws} (platform : s.platform = some p) (h : stubPlatforms p = .ok ps)
    (t : s.targets = some ws) (no : ∀ w ∈ ws, w.toList.contains '-' = false) :
    (s.here a = some true) = ((ws.flatMap fun w => ps.map fun p => (w,stubPlatform w p)).any (st.runs want s.implicit) = true) := by
  rw [any_old fit h no]
  unfold State.here
  rw [t,platform,named]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.all_some,ladder,exact_old no]
  cases ws.any (hasCpu a.cpu) <;> simp

theorem on_old {want a} (fit : Fitting want a) {s : State} {st : Read.Stub} (named : s.name = some st.installName) {p ps ws} (platform : s.platform = some p) (h : stubPlatforms p = .ok ps)
    (t : s.targets = some ws) (no : ∀ w ∈ ws, w.toList.contains '-' = false) (here : s.here a = some true) {e : List (String × Node)} {ts} (r : readArchs ps (.table e) = .ok ts)
    (n : ∀ v, ("targets",v) ∉ e) : s.on a (aims e) = ts.any (st.runs want s.implicit) := by
  obtain ⟨ws',e1,no',rfl⟩ := aims_old r n
  have big := here
  rw [here_old fit named platform h t no,any_old fit h no,Bool.and_eq_true] at big
  rw [any_old fit h no',big.2,Bool.and_true,e1]
  unfold State.on
  rw [here]
  simp only [decide_true,Bool.true_and]
  unfold State.applies
  rw [named]
  simp only [ladder,exact_old no']
  cases ws'.any (hasCpu a.cpu) <;> simp

theorem anyone_old {e : List (String × Node)} {p ps ts} (h : stubPlatforms p = .ok ps) (r : readArchs ps (.table e) = .ok ts) (n : ∀ v, ("targets",v) ∉ e) : anyone (aims e) = !ts.isEmpty := by
  obtain ⟨ws,e1,_,rfl⟩ := aims_old r n
  rw [e1]
  have : ps ≠ [] := by
    unfold stubPlatforms at h
    split at h
    · cases h; simp
    · cases h; simp
    · cases h; simp
    · split at h <;> cases h; simp
  obtain ⟨q,qs,rfl⟩ := List.exists_cons_of_ne_nil this
  cases ws <;> simp [anyone]

/-! What the Lean linker takes from such a stub -/

def clientKey (v : Nat) : String := if v == 1 then "allowed-clients" else "allowable-clients"
def oldKeys (v : Nat) : List String := ["archs","platform","install-name","current-version","compatibility-version","exports","objc-constraint"]++
    (if v ≥ 2 then ["uuids","flags","parent-umbrella","undefineds"] else [])++(if v ≤ 2 then ["swift-version"] else ["swift-abi-version"])
def entryKeys (v : Nat) : List String := ["archs","re-exports",clientKey v,"symbols","objc-classes","objc-ivars","weak-def-symbols","thread-local-symbols"]++(if v == 3 then ["objc-eh-types"] else [])

theorem text_of {what w} {n : Node} (h : n.string what = .ok w) : n = .text w := by
  cases n with
  | text => cases h; rfl
  | list => cases h
  | table => cases h

structure Old (v : Nat) (rows : List (String × Node)) (st : Read.Stub) (p : String) (ps : List Nat) (ts : List Read.Slice) (xs : List Node) (es : List (For LibraryExport × For String × For String)) : Prop where
  keys : ∀ k v', (k,v') ∈ rows → k ∈ oldKeys v
  name_ : rows.lookup "install-name" = some (.text st.installName)
  current : version (.table rows) "current-version" = .ok st.current
  compatibility : version (.table rows) "compatibility-version" = .ok st.compatibility
  platform : rows.lookup "platform" = some (.text p) ∧ stubPlatforms p = .ok ps
  archs : readArchs ps (.table rows) = .ok ts
  targets : st.targets = ts.map (·,0)
  items : (Node.table rows).items "exports" = .ok xs
  entries_ : xs.mapM (oldEntry v ps) = Except.ok es
  exports : st.exports = es.map (·.1)
  reexports : st.reexports = es.map (·.2.1)
  clients : st.clients = es.map (·.2.2)
  umbrella : st.umbrella = [] ∧ (rows.lookup "parent-umbrella" = none ∨ rows.lookup "parent-umbrella" = some (.text "")) ∨
    ∃ w, w ≠ "" ∧ st.umbrella = [⟨none,[w]⟩] ∧ rows.lookup "parent-umbrella" = some (.text w)
  runpaths : st.runpaths = []

theorem old_is {v : Nat} {rows : List (String × Node)} {st : Read.Stub} (h : readOld v (.table rows) = .ok st) : ∃ p ps ts xs es, Old v rows st p ps ts xs es := by
  unfold readOld at h
  obtain ⟨_,h1,h⟩ := ok_split h
  cases np : rows.lookup "platform" with
  | none => simp only [Node.get?,np] at h; cases h
  | some pl =>
  simp only [Node.get?,np] at h
  obtain ⟨p,h2,h⟩ := ok_split h
  rw [text_of h2] at np
  obtain ⟨ps,h3,h⟩ := ok_split h
  obtain ⟨xs,h4,h⟩ := ok_split h
  obtain ⟨es,h5,h⟩ := ok_split h
  cases n : rows.lookup "install-name" with
  | none => simp only [n] at h; cases h
  | some v' =>
  simp only [n] at h
  have rest {us : List (For String)} (h : (do
      let name_ ← Node.string "install-name" v'
      let cur ← version (.table rows) "current-version"
      let com ← version (.table rows) "compatibility-version"
      let ts ← readArchs ps (.table rows)
      pure ({ installName := name_, current := cur, compatibility := com, targets := ts.map (·,0), exports := es.map (·.1), reexports := es.map (·.2.1), clients := es.map (·.2.2), umbrella := us } : Read.Stub) : Result Read.Stub) = .ok st)
      (u : us = [] ∧ (rows.lookup "parent-umbrella" = none ∨ rows.lookup "parent-umbrella" = some (.text "")) ∨ ∃ w, w ≠ "" ∧ us = [⟨none,[w]⟩] ∧ rows.lookup "parent-umbrella" = some (.text w)) :
      ∃ p ps ts xs es, Old v rows st p ps ts xs es := by
    obtain ⟨name_,h7,h⟩ := ok_split h
    obtain ⟨cur,h8,h⟩ := ok_split h
    obtain ⟨com,h9,h⟩ := ok_split h
    obtain ⟨ts,h10,h⟩ := ok_split h
    rw [text_of h7] at n
    cases h
    exact ⟨p,ps,ts,xs,es,fun k v m => known_is h1 m,n,h8,h9,⟨np,h3⟩,h10,rfl,h4,h5,rfl,rfl,rfl,u,rfl⟩
  cases u : rows.lookup "parent-umbrella" with
  | none => simp only [u] at h; exact rest h (.inl ⟨rfl,.inl u⟩)
  | some x =>
    simp only [u] at h
    cases x with
    | list =>
      split at h
      · rename_i c; cases c
      · rename_i c; cases c
      · rename_i c; cases c; cases h
    | table =>
      split at h
      · rename_i c; cases c
      · rename_i c; cases c
      · rename_i c; cases c; cases h
    | text x =>
      by_cases e : x = ""
      · subst e; exact rest h (.inl ⟨rfl,.inr u⟩)
      · refine rest (us := [⟨none,[x]⟩]) ?_ (.inr ⟨x,e,rfl,u⟩)
        split at h
        · rename_i c; cases c
        · rename_i c; cases c; exact absurd rfl e
        · rename_i c; cases c; exact h

theorem Old.turn {v : Nat} {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (d : Distinct rows) (f : Old v rows.reverse st p ps ts xs es) : Old v rows st p ps ts xs es := by
  have get_ (k : String) : (Node.table rows.reverse).get? k = (Node.table rows).get? k := look_reverse d
  have items_ : (Node.table rows.reverse).items = (Node.table rows).items := by funext k; unfold Node.items; simp only [get_]
  have strings_ : (Node.table rows.reverse).strings = (Node.table rows).strings := by funext k; unfold Node.strings; rw [items_]
  have version_ {k} : version (.table rows.reverse) k = version (.table rows) k := by unfold version; rw [get_]
  have archs_ : readArchs ps (.table rows.reverse) = readArchs ps (.table rows) := by unfold readArchs; simp only [get_,strings_]
  exact ⟨fun k v m => f.keys k v (List.mem_reverse.mpr m),look_reverse d ▸ f.name_,version_ ▸ f.current,version_ ▸ f.compatibility,⟨look_reverse d ▸ f.platform.1,f.platform.2⟩,archs_ ▸ f.archs,
    f.targets,items_ ▸ f.items,f.entries_,f.exports,f.reexports,f.clients,by have := f.umbrella; rw [look_reverse d] at this; exact this,f.runpaths⟩

/-- Both read the same entry. -/
theorem old_entry {v ps e z} (h : oldEntry v ps (.table e) = .ok z) : ∃ ts, readArchs ps (.table e) = .ok ts ∧ names (.table e) "weak-def-symbols" (bare v) = .ok z.1.items ∧
    z.1.targets = some ts ∧ z.2.1 = ⟨some ts,wordsOf (e.lookup "re-exports")⟩ ∧ z.2.2 = ⟨some ts,wordsOf (e.lookup (clientKey v))⟩ ∧ ∀ k v', (k,v') ∈ e → k ∈ entryKeys v := by
  unfold oldEntry at h
  obtain ⟨_,k,h⟩ := ok_split h
  obtain ⟨ts,t,h⟩ := ok_split h
  obtain ⟨ns,n,h⟩ := ok_split h
  obtain ⟨re,h1,h⟩ := ok_split h
  obtain ⟨cl,h2,h⟩ := ok_split h
  cases h
  exact ⟨ts,t,n,rfl,by rw [strings_is h1],by rw [strings_is h2]; rfl,fun _ _ m => known_is k m⟩

/-- Only `exports` has entries. -/
theorem sections_old {v : Nat} {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (f : Old v rows st p ps ts xs es) (d : Distinct rows)
    {sec items e} (m : (sec,.list items) ∈ rows) (i : .table e ∈ items) : sec ∈ ignored ∨ sec = "exports" := by
  have k := f.keys _ _ m
  have l := (mem_lookup d).mp m
  have ver {key n} (h : version (.table rows) key = .ok n) : sec ≠ key := by
    rintro rfl
    unfold version at h
    simp only [Node.get?,l] at h
    obtain ⟨_,h,_⟩ := ok_split h
    cases h
  have k : sec ∈ ["archs","platform","install-name","current-version","compatibility-version","exports","parent-umbrella"]++ignored := by
    unfold oldKeys at k
    have all : ∀ sec ∈ ["archs","platform","install-name","current-version","compatibility-version","exports","objc-constraint"]++["uuids","flags","parent-umbrella","undefineds"]++["swift-version","swift-abi-version"],
      sec ∈ ["archs","platform","install-name","current-version","compatibility-version","exports","parent-umbrella"]++ignored := by decide
    refine all _ ?_
    rcases List.mem_append.mp k with k | k
    · rcases List.mem_append.mp k with k | k
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl k)))
      · split at k
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr k)))
        · cases k
    · refine List.mem_append.mpr (.inr ?_)
      split at k <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at k <;> subst k <;> decide
  rcases List.mem_append.mp k with k | k
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at k
    rcases k with h | h | h | h | h | h | h
    · subst h
      have h := f.archs
      unfold readArchs at h
      obtain ⟨_,_,h⟩ := ok_split h
      obtain ⟨ws,h,_⟩ := ok_split h
      unfold Node.strings at h
      obtain ⟨xs,h1,h⟩ := ok_split h
      rcases items_is h1 with ⟨_,x | x⟩ | x <;> rw [x] at l <;> cases l
      exact absurd i (texts_only h)
    · subst h; rw [f.platform.1] at l; cases l
    · subst h; rw [f.name_] at l; cases l
    · exact absurd h (ver f.current)
    · exact absurd h (ver f.compatibility)
    · exact .inr h
    · subst h
      rcases f.umbrella with ⟨_,x | x⟩ | ⟨_,_,_,x⟩ <;> rw [x] at l <;> cases l
  · exact .inl k

/-! What each part of the text says -/

/-- An entry that both read. -/
theorem entry_either {v : Nat} {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (f : Old v rows st p ps ts xs es) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r) :
    (∀ sec items e, sec ∉ ignored → (sec,.list items) ∈ rows → .table e ∈ items → sec = "exports" ∧ Distinct e ∧ ∃ z ∈ es, oldEntry v ps (.table e) = .ok z) ∧
    ∀ z ∈ es, ∃ items e, ("exports",.list items) ∈ rows ∧ .table e ∈ items ∧ Distinct e ∧ oldEntry v ps (.table e) = .ok z := by
  constructor
  · intro sec items e n m i
    obtain rfl := (sections_old f d m i).resolve_left n
    exact ⟨rfl,entry_at neat n m i,(mapM_mem f.entries_).2 _ ((mem_items d f.items).mpr ⟨items,m,i⟩)⟩
  · intro z mz
    obtain ⟨n,mn,hz⟩ := (mapM_mem f.entries_).1 _ mz
    have hz' := hz
    unfold oldEntry at hz'
    obtain ⟨_,k,_⟩ := ok_split hz'
    obtain ⟨e,rfl⟩ := table_known k
    obtain ⟨ys,m,i⟩ := (mem_items d f.items).mp mn
    exact ⟨ys,e,m,i,entry_at neat (by decide) m i,hz⟩

theorem small_keys {v : Nat} (small : v = 1 ∨ v = 2 ∨ v = 3) : (∀ k ∈ ["targets","global","thread_local","objc_class","objc_eh_type","objc_ivar"], k ∉ entryKeys v) ∧ (v < 3 → "objc-eh-types" ∉ entryKeys v) ∧
    (∀ k ∈ entryKeys v, isLibraries k = true → k = "re-exports") ∧ (∀ k ∈ entryKeys v, isClients k = true → k = clientKey v) ∧ isClients (clientKey v) = true ∧ weakKey v = "weak-def-symbols" ∧ v ≤ 4 := by
  rcases small with rfl | rfl | rfl <;> decide

theorem symbols_old {v : Nat} (small : v = 1 ∨ v = 2 ∨ v = 3) {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (f : Old v rows st p ps ts xs es) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r)
    {on : Option (List String) → Bool} {w : Read.Slice → Bool} (same : ∀ e ts, readArchs ps (.table e) = .ok ts → (∀ v, ("targets",v) ∉ e) → on (aims e) = ts.any w)
    {N : Kind → String → List String} {Q : LibraryExport → Prop} {x : String}
    (rel : ∀ e xs sec, Distinct e → names (.table e) (weakKey v) (bare v) = .ok xs → (∀ k ∈ ["global","thread_local","objc_class","objc_eh_type","objc_ivar"], e.lookup k = none) → (v < 3 → e.lookup "objc-eh-types" = none) →
      sec ∉ ignored → sec ≠ "parent-umbrella" → ((∃ y ∈ xs, Q y) ↔ x ∈ e.flatMap fun (k,v') => symbols_ v N sec k v')) :
    x ∈ gather on (symbols_ v N) nothing rows ↔ ∃ y ∈ pick w st.exports, Q y := by
  obtain ⟨to_,back⟩ := entry_either f d neat
  obtain ⟨s1,s2,_,_,_,s6,_⟩ := small_keys small
  have one {e z} (de : Distinct e) (hz : oldEntry v ps (.table e) = .ok z) : on (aims e) = z.1.targets.all (·.any w) ∧ ((∃ y ∈ z.1.items, Q y) ↔ x ∈ e.flatMap fun (k,v') => symbols_ v N "exports" k v') := by
    obtain ⟨ts,r1,r2,r3,_,_,k⟩ := old_entry hz
    have no {k'} (m : k' ∉ entryKeys v) : e.lookup k' = none := by
      cases x : e.lookup k' with
      | none => rfl
      | some v => exact absurd (k _ _ (lookup_mem x)) m
    refine ⟨by rw [r3,same e _ r1 fun v m => s1 _ (by decide) (k _ _ m)]; rfl,?_⟩
    exact rel e _ "exports" de (by rw [s6]; exact r2) (fun k m => no (s1 k (List.mem_cons_of_mem _ m))) (fun l => no (s2 l)) (by decide) (by decide)
  rw [mem_gather,f.exports]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    by_cases n1 : sec ∈ ignored
    · have := symbols_idle (v := v) (names := N) sec n1
      simp only [this] at h
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      cases h
    obtain ⟨rfl,de,z,mz,hz⟩ := to_ sec items e n1 m i
    obtain ⟨t,r⟩ := one de hz
    obtain ⟨y,my,q⟩ := r.mpr h
    exact ⟨y,mem_pick.mpr ⟨_,List.mem_map_of_mem (f := (·.1)) mz,t ▸ o,my⟩,q⟩
  · rintro ⟨y,my,q⟩
    obtain ⟨z1,mz1,o,i⟩ := mem_pick.mp my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mz1
    obtain ⟨items,e,m,i',de,hz⟩ := back z mz
    obtain ⟨t,r⟩ := one de hz
    exact ⟨_,items,e,m,i',t.trans o,r.mp ⟨y,i,q⟩⟩

theorem entries_old {v : Nat} (small : v = 1 ∨ v = 2 ∨ v = 3) {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (f : Old v rows st p ps ts xs es) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r)
    {on : Option (List String) → Bool} {P : List Read.Slice → Bool} (same : ∀ e ts, readArchs ps (.table e) = .ok ts → (∀ v, ("targets",v) ∉ e) → on (aims e) = P ts)
    {part : Part} {g : String → Bool} (l : Listed part g) {what : String} {get : For LibraryExport × For String × For String → For String} (g1 : g what = true) (g2 : ∀ k ∈ entryKeys v, g k = true → k = what)
    (got : ∀ e z ts, oldEntry v ps (.table e) = .ok z → readArchs ps (.table e) = .ok ts → get z = ⟨some ts,wordsOf (e.lookup what)⟩) {x : String} :
    x ∈ gather on part nothing rows ↔ ∃ z ∈ es.map get, z.targets.all P = true ∧ x ∈ z.items := by
  obtain ⟨to_,back⟩ := entry_either f d neat
  obtain ⟨s1,_⟩ := small_keys small
  rw [mem_gather]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    obtain ⟨⟨k,w⟩,mk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨n1,n2,gk,ws,t,mw⟩ := l.found h
    obtain ⟨rfl,de,z,mz,hz⟩ := to_ sec items e n1 m i
    obtain ⟨ts,r1,_,_,_,_,k'⟩ := old_entry hz
    obtain rfl := g2 _ (k' _ _ mk) gk
    refine ⟨_,List.mem_map_of_mem mz,?_⟩
    rw [got e z ts hz r1]
    exact ⟨by rw [same e _ r1 fun v m => s1 _ (by decide) (k' _ _ m)] at o; exact o,(mem_words de).mpr ⟨w,ws,mk,t,mw⟩⟩
  · rintro ⟨z1,mz1,o,i⟩
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mz1
    obtain ⟨items,e,m,i',de,hz⟩ := back z mz
    obtain ⟨ts,r1,_,_,_,_,k'⟩ := old_entry hz
    rw [got e z ts hz r1] at o i
    obtain ⟨v',ws,mv,t,mw⟩ := (mem_words de).mp i
    exact ⟨_,items,e,m,i',by rw [same e _ r1 fun v m => s1 _ (by decide) (k' _ _ m)]; exact o,List.mem_flatMap.mpr ⟨_,mv,l.all (by decide) (by decide) g1 t mw⟩⟩

theorem umbrella_old {v : Nat} {rows : List (String × Node)} {st : Read.Stub} {p ps ts xs es} (f : Old v rows st p ps ts xs es) (d : Distinct rows) {on : Option (List String) → Bool} {w : Read.Slice → Bool} :
    gather on umbrella_ covers rows = pick w st.umbrella := by
  unfold gather
  rw [one_key (k := "parent-umbrella") (distinct_reversed.mpr d),look_reverse d]
  · rcases f.umbrella with ⟨u,e | e⟩ | ⟨x,n,u,e⟩ <;> rw [e,u]
    · rfl
    · simp [ofRow,pick]
    · simp [ofRow,covers,n,pick]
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

/-- The same library for a document of versions 1 to 3. -/
theorem choose_old {want a} (fit : Fitting want a) {s : State} {t : Tree} (h : Says a s t) (dt : t.Distinct) (d : Distinct t.rows) (small : s.version = 1 ∨ s.version = 2 ∨ s.version = 3)
    {st : Read.Stub} (run : readOld s.version (.table t.rows.reverse) = .ok st) (path : String) :
    (s.here a = some true ↔ (st.choose path want s.implicit).isSome = true) ∧ ∀ l, st.choose path want s.implicit = some l → Agrees a s l := by
  obtain ⟨p,ps,ts,xs,es,f⟩ := old_is run
  have f := f.turn d
  have neat := dt.neat
  obtain ⟨s1,s2,s3,s4,s5,s6,s7⟩ := small_keys small
  have named : s.name = some st.installName := by
    have := h.name_.symm.trans f.name_
    cases x : s.name with
    | none => rw [x] at this; cases this
    | some w => rw [x] at this; cases this; rfl
  have platform : s.platform = some p := by
    have := h.platform.symm.trans f.platform.1
    cases x : s.platform with
    | none => rw [x] at this; cases this
    | some w => rw [x] at this; cases this; rfl
  obtain ⟨v,l,no,ts_⟩ := archs_is f.archs
  have targets : s.targets = some ((texts v).getD []) := by
    have aimed := h.targets
    unfold Aimed at aimed
    cases x : s.targets with
    | none => rw [x] at aimed; rw [aimed.2] at l; cases l
    | some ws =>
      rw [x] at aimed
      obtain ⟨v',tx,⟨_,l'⟩ | ⟨l',_⟩⟩ := aimed
      · rw [l'] at l; cases l
      · rw [l'] at l; cases l; rw [tx]; rfl
  have here_ : (s.here a = some true) = (ts.any (st.runs want s.implicit) = true) := by rw [ts_]; exact here_old fit named platform f.platform.2 targets no
  have mine : (st.targets.filter fun t => st.runs want s.implicit t.1).isEmpty = !ts.any (st.runs want s.implicit) := by rw [f.targets]; exact filter_empty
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
  have on_ : ∀ e ts, readArchs ps (.table e) = .ok ts → (∀ v, ("targets",v) ∉ e) → s.on a (aims e) = ts.any (st.runs want s.implicit) := fun e ts r n => on_old fit named platform f.platform.2 targets no here r n
  have any1 : ∀ e ts, readArchs ps (.table e) = .ok ts → (∀ v, ("targets",v) ∉ e) → anyone (aims e) = !ts.isEmpty := fun e ts r n => anyone_old f.platform.2 r n
  have clients_ {x} : x ∈ gather anyone Stub.clients_ nothing t.rows ↔ x ∈ Read.distinct ((st.clients.filter fun x => x.targets.all (!·.isEmpty)).flatMap (·.items)) := by
    rw [entries_old small f d neat (P := (!·.isEmpty)) any1 listed_clients (what := clientKey s.version) (get := (·.2.2)) s5 s4 (fun e z ts hz r => by
      obtain ⟨ts',r1,_,_,_,r5,_⟩ := old_entry hz; cases r1.symm.trans r; exact r5),mem_distinct,List.mem_flatMap,f.clients]
    constructor
    · rintro ⟨z,m,o,i⟩; exact ⟨z,List.mem_filter.mpr ⟨m,o⟩,i⟩
    · rintro ⟨z,m,i⟩; exact ⟨z,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,i⟩
  refine ⟨named,given f.current h.current,given f.compatibility h.compatibility,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,fun r x => ?_,fun l => ?_,fun r => ?_⟩
  · rw [h.exports,List.mem_filter,symbols_old small f d neat on_ (Q := fun y => y.name = x) fun e xs sec de n o eh n1 n2 => (entry_names de s7 n o eh n1 n2).1 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.weak,symbols_old small f d neat on_ (Q := fun y => y.name = x ∧ y.weak = true) fun e xs sec de n o eh n1 n2 => (entry_names de s7 n o eh n1 n2).2.1 x]
    simp only [mem_distinct]
  · rw [h.threads,List.mem_filter,symbols_old small f d neat on_ (Q := fun y => y.name = x ∧ y.threadLocal = true) fun e xs sec de n o eh n1 n2 => (entry_names de s7 n o eh n1 n2).2.2 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.reexports,entries_old small f d neat (P := (·.any (st.runs want s.implicit))) on_ listed_libraries (what := "re-exports") (get := (·.2.1)) (by decide) s3 (fun e z ts hz r => by
      obtain ⟨ts',r1,_,_,r4,_,_⟩ := old_entry hz; cases r1.symm.trans r; exact r4)]
    simp only [List.mem_mergeSort,mem_distinct,mem_pick,f.reexports]
  · rw [h.clients,r]; exact clients_
  · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ l
    exact limited_of h (clients_.mpr m)
  · rw [h.umbrella,r,umbrella_old f d]; rfl

end MachoLink.Bald.Stub
