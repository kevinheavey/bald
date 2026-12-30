import MachoLinkBaldStubTree

/-! What Bald's reader of text stubs has found is what the tree of the same lines says. -/
namespace MachoLink.Bald.Stub
open CoreLink Read Yaml
set_option linter.unusedSimpArgs false

/-! What entries say -/

/-- What a key of an entry adds to something. -/
abbrev Part := (sec key : String) → Node → List String

/-- The targets of an entry. -/
def aims (e : List (String × Node)) : Option (List String) := e.findSome? fun (k,v) => if k = "targets" ∨ k = "archs" then some ((texts v).getD []) else none

/-- What an entry says if `on` holds for its targets. -/
def ofEntry (on : Option (List String) → Bool) (f : Part) (sec : String) : Node → List String
  | .table e => if on (aims e) then e.flatMap fun (k,v) => f sec k v else []
  | _ => []

/-- What a key of a library says: something in entries, or a text of its own. -/
def ofRow (on : Option (List String) → Bool) (f : Part) (g : String → String → List String) : String × Node → List String
  | (sec,.list items) => items.flatMap (ofEntry on f sec)
  | (sec,.text w) => if w = "" then [] else g sec w
  | _ => []

/-- What a library says. The rows are backwards. -/
def gather (on : Option (List String) → Bool) (f : Part) (g : String → String → List String) (rows : List (String × Node)) : List String :=
  rows.reverse.flatMap (ofRow on f g)

theorem gather_cons {on f g r rows} : gather on f g (r::rows) = gather on f g rows++ofRow on f g r := by simp [gather]

theorem aims_append {e : List (String × Node)} {k v} (no : ¬ (k = "targets" ∨ k = "archs")) : aims (e++[(k,v)]) = aims e := by
  simp [aims,List.findSome?_append,no]

/-- Whether an entry for these targets is for the link. -/
def State.on (a : Aim) (s : State) (ws : Option (List String)) : Bool :=
  s.here a = some true && match ws with
    | none => true
    | some ws => s.applies a ws = some true

/-- Whether an entry has targets at all, for this link or not. -/
def anyone (ws : Option (List String)) : Bool := match ws with | none => true | some ws => !ws.isEmpty

def isAim (k : String) : Bool := k = "targets" ∨ k = "archs"
def isClients (k : String) : Bool := k = "clients" ∨ k = "allowable-clients" ∨ k = "allowed-clients"
def isLibraries (k : String) : Bool := k = "libraries" ∨ k = "re-exports"

/-- Symbols of some kinds, with what the text calls them replaced by `names`. -/
def symbols_ (version : Nat) (names : Kind → String → List String) : Part := fun sec k v =>
  if sec ∈ ignored ∨ sec = "parent-umbrella" ∨ isAim k ∨ isLibraries k ∨ isClients k then []
  else match kindOf version k, texts v with
    | some kind, some ws => ws.flatMap (names kind)
    | _, _ => []

def libraries_ : Part := fun sec k v =>
  if sec ∈ ignored ∨ sec = "parent-umbrella" ∨ isAim k ∨ !isLibraries k then [] else (texts v).getD []

def clients_ : Part := fun sec k v =>
  if sec ∈ ignored ∨ sec = "parent-umbrella" ∨ isAim k ∨ isLibraries k ∨ !isClients k then [] else (texts v).getD []

/-- Something for every list of clients. -/
def limits_ : Part := fun sec k _ =>
  if sec ∈ ignored ∨ sec = "parent-umbrella" ∨ isAim k ∨ isLibraries k ∨ !isClients k then [] else [""]

def umbrella_ : Part := fun sec k v =>
  if sec ≠ "parent-umbrella" ∨ isAim k then [] else match v with | .text w => [w] | _ => []

def only (kind : Kind) (k : Kind) (w : String) : List String := if k = kind then [w] else []
def nothing : String → String → List String := fun _ _ => []
def covers (sec w : String) : List String := if sec = "parent-umbrella" then [w] else []

/-- These sections add nothing. -/
def Idle (f : Part) : Prop := ∀ sec ∈ ignored, ∀ k v, f sec k v = []

/-- No entry decides what a row says. -/
def Flat (r : String × Node) : Prop := ∀ on on' f g, Idle f → ofRow on f g r = ofRow on' f g r

theorem flat_text {k w} : Flat (k,.text w) := fun _ _ _ _ _ => rfl

theorem entries_texts {on f sec} : ∀ {xs : List Node} {ws}, texts (.list xs) = some ws → xs.flatMap (ofEntry on f sec) = [] := by
  intro xs
  unfold texts
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro ws h
    simp only [List.mapM_cons] at h
    obtain ⟨w,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ws',e',h⟩ := Option.bind_eq_some_iff.mp h
    cases x <;> simp at e
    simp only [List.flatMap_cons]
    rw [ih e']; rfl

theorem flat_texts {k v ws} (h : texts v = some ws) : ∀ on f g, ofRow on f g (k,v) = [] := by
  intro on f g
  cases v with
  | list xs => exact entries_texts h
  | text => cases h
  | table => cases h

theorem flat_idle {k v} (h : k ∈ ignored) : ∀ on f, Idle f → ofRow on f nothing (k,v) = [] := by
  intro on f idle
  cases v with
  | list xs =>
    simp only [ofRow]
    rw [List.flatMap_eq_nil_iff]
    intro x _
    cases x with
    | table e => simp only [ofEntry]; split <;> simp [idle k h]
    | _ => rfl
  | text => simp [ofRow,nothing]
  | table => rfl

/-! One event -/

/-- How the targets of an entry change what it is for. -/
def Moves (a : Aim) (s : State) (k : String) (v : Node) (s' : State) : Prop :=
  if isAim k then s.first = true ∧ ∃ ws, texts v = some ws ∧ s'.counts = !ws.isEmpty ∧ (s.live = true → s.applies a ws = some s'.live) ∧ (s.live = false → s'.live = false)
  else s'.live = s.live ∧ s'.counts = s.counts

/-- What a key of an entry changes. -/
structure Adds (a : Aim) (s : State) (sec k : String) (v : Node) (s' : State) : Prop where
  same : s'.version = s.version ∧ s'.root = s.root ∧ s'.implicit = s.implicit ∧ s'.targets = s.targets ∧ s'.platform = s.platform ∧ s'.name = s.name ∧
    s'.current = s.current ∧ s'.compatibility = s.compatibility ∧ s'.fixed = s.fixed ∧ s'.first = false
  exports : s'.exports = s.exports++(if s.live then symbols_ s.version (·.names s.version) sec k v else []).filter a.asked
  weak : s'.weak = s.weak++if s.live then symbols_ s.version (only .weak) sec k v else []
  threads : s'.threads = s.threads++(if s.live then symbols_ s.version (only .thread) sec k v else []).filter a.asked
  reexports : s'.reexports = s.reexports++if s.live then libraries_ sec k v else []
  clients : s'.clients = s.clients++if s.root && s.counts then clients_ sec k v else []
  limited : s'.limited = (s.limited || (s.counts && !(limits_ sec k v).isEmpty))
  umbrella : s'.umbrella = if s.root && s.umbrella.isNone then (if s.live then umbrella_ sec k v else []).head? else s.umbrella
  live : sec ∉ ignored → Moves a s k v s'

theorem flat_only (kind : Kind) (h : kind ≠ x) (ws : List String) : ws.flatMap (only x kind) = [] := by
  rw [List.flatMap_eq_nil_iff]; intro w _; simp [only,h]
theorem all_only (ws : List String) : ws.flatMap (only x x) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [List.flatMap_cons,ih]; simp [only]

set_option maxHeartbeats 1000000 in
theorem adds {a : Aim} {s s' : State} {sec k : String} {v : Node} (known : sec ∈ sections) (h : s.field a sec k v = some s') : Adds a s sec k v s' := by
  unfold State.field at h
  simp only at h
  have keep_ : s.umbrella = if (s.root && s.umbrella.isNone) = true then none else s.umbrella := by
    cases s.root <;> cases s.umbrella <;> simp
  -- Nothing changes but `first`, `live` and `counts`.
  have still {s1 : State} (e : s1 = { s with first := false, live := s1.live, counts := s1.counts })
      (n1 : ∀ names, symbols_ s.version names sec k v = []) (n2 : libraries_ sec k v = []) (n3 : clients_ sec k v = []) (n4 : limits_ sec k v = []) (n5 : umbrella_ sec k v = [])
      (l : sec ∉ ignored → Moves a s k v s1) : Adds a s sec k v s1 := by
    rw [e]
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_,?_,?_,?_,l⟩
    all_goals simp [n1,n2,n3,n4,n5]
  split at h
  · rename_i idle
    cases h
    have idle : sec ∈ ignored := by rcases idle with h | h <;> rw [h] <;> decide
    refine still rfl ?_ ?_ ?_ ?_ ?_ (fun no => ?_)
    · intro n; unfold symbols_; rw [ite_eq_left (by simp [idle])]
    · unfold libraries_; rw [ite_eq_left (by simp [idle])]
    · unfold clients_; rw [ite_eq_left (by simp [idle])]
    · unfold limits_; rw [ite_eq_left (by simp [idle])]
    · unfold umbrella_; rw [ite_eq_left (.inl fun e => absurd (e ▸ idle) (by decide))]
    · exact absurd idle (by simpa using no)
  rename_i idle
  have idle : sec ∉ ignored := by
    intro m
    simp only [ignored,sections,List.mem_cons,List.not_mem_nil,or_false] at m known
    rcases m with h | h | h | h | h | h <;> simp [h] at idle known
  split at h
  · rename_i aim_
    have aim' : isAim k = true := by simpa [isAim] using aim_
    split at h
    · cases h
    rename_i f1
    obtain ⟨ws,tx,h⟩ := Option.bind_eq_some_iff.mp h
    have h : (if s.live = true then s.applies a ws else some false).bind (fun live => some { s with first := false, counts := !ws.isEmpty, live }) = some s' := by
      cases l : s.live <;> rw [l] at h <;> exact h
    obtain ⟨live,hl,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    refine still rfl ?_ ?_ ?_ ?_ ?_ (fun _ => ?_)
    · intro n; unfold symbols_; rw [ite_eq_left (by simp [aim'])]
    · unfold libraries_; rw [ite_eq_left (by simp [aim'])]
    · unfold clients_; rw [ite_eq_left (by simp [aim'])]
    · unfold limits_; rw [ite_eq_left (by simp [aim'])]
    · unfold umbrella_; rw [ite_eq_left (by simp [aim'])]
    · unfold Moves; rw [ite_eq_left aim']
      refine ⟨by simpa using f1,ws,tx,rfl,fun l => ?_,fun l => ?_⟩
      · rw [ite_eq_left l] at hl; exact hl
      · rw [ite_eq_right (by simp [l])] at hl; exact (Option.some.inj hl).symm
  rename_i aim_
  have aim' : isAim k = false := by simpa [isAim] using aim_
  have live_ {s1 : State} (e1 : s1.live = s.live) (e2 : s1.counts = s.counts) : sec ∉ ignored → Moves a s k v s1 := by
    intro _; unfold Moves; rw [aim']; exact ⟨e1,e2⟩
  split at h
  · rename_i um
    have um' := um
    have n1 : ∀ names, symbols_ s.version names sec k v = [] := by intro n; unfold symbols_; rw [ite_eq_left (by simp [um])]
    have n2 : libraries_ sec k v = [] := by unfold libraries_; rw [ite_eq_left (by simp [um])]
    have n3 : clients_ sec k v = [] := by unfold clients_; rw [ite_eq_left (by simp [um])]
    have n4 : limits_ sec k v = [] := by unfold limits_; rw [ite_eq_left (by simp [um])]
    split at h
    · rename_i w
      have n5 : umbrella_ sec k (.text w) = [w] := by unfold umbrella_; rw [ite_eq_right (by simp [um,aim'])]
      have h := Option.some.inj h
      subst h
      cases l : s.live <;> cases r : s.root <;> cases u : s.umbrella
      all_goals
        refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,live_ (by simp [l,r,u]) (by simp)⟩
        all_goals simp [n1,n2,n3,n4,n5,l,r,u]
    · cases h
  rename_i um
  obtain ⟨ws,tx,h⟩ := Option.bind_eq_some_iff.mp h
  have n5 : umbrella_ sec k v = [] := by unfold umbrella_; rw [ite_eq_left (by simp [um])]
  split at h
  · rename_i lib
    have lib' : isLibraries k = true := by simpa [isLibraries] using lib
    have n1 : ∀ names, symbols_ s.version names sec k v = [] := by intro n; unfold symbols_; rw [ite_eq_left (by simp [lib'])]
    have n2 : libraries_ sec k v = ws := by unfold libraries_; rw [ite_eq_right (by simpa [um,aim',lib'] using idle),tx]; rfl
    have n3 : clients_ sec k v = [] := by unfold clients_; rw [ite_eq_left (by simp [lib'])]
    have n4 : limits_ sec k v = [] := by unfold limits_; rw [ite_eq_left (by simp [lib'])]
    have h := Option.some.inj h
    subst h
    cases l : s.live
    all_goals
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,live_ (by simp [l]) (by simp)⟩
      all_goals simp [n1,n2,n3,n4,n5,l]
      all_goals simpa using keep_
  rename_i lib
  have lib' : isLibraries k = false := by simpa [isLibraries] using lib
  split at h
  · rename_i cl
    have cl' : isClients k = true := by simpa [isClients] using cl
    have n1 : ∀ names, symbols_ s.version names sec k v = [] := by intro n; unfold symbols_; rw [ite_eq_left (by simp [cl'])]
    have n2 : libraries_ sec k v = [] := by unfold libraries_; rw [ite_eq_left (by simp [lib'])]
    have n3 : clients_ sec k v = ws := by unfold clients_; rw [ite_eq_right (by simpa [um,aim',lib',cl'] using idle),tx]; rfl
    have n4 : limits_ sec k v = [""] := by unfold limits_; rw [ite_eq_right (by simpa [um,aim',lib',cl'] using idle)]
    have h := Option.some.inj h
    subst h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,live_ (by simp) (by simp)⟩
    all_goals simp [n1,n2,n3,n4,n5]
    · split <;> simp
  rename_i cl
  have cl' : isClients k = false := by simpa [isClients] using cl
  obtain ⟨kind,hk,h⟩ := Option.bind_eq_some_iff.mp h
  have n1 : ∀ names, symbols_ s.version names sec k v = ws.flatMap (names kind) := by
    intro n; unfold symbols_; rw [ite_eq_right (by simpa [um,aim',lib',cl'] using idle),hk,tx]
  have n2 : libraries_ sec k v = [] := by unfold libraries_; rw [ite_eq_left (by simp [lib'])]
  have n3 : clients_ sec k v = [] := by unfold clients_; rw [ite_eq_left (by simp [cl'])]
  have n4 : limits_ sec k v = [] := by unfold limits_; rw [ite_eq_left (by simp [cl'])]
  split at h
  · rename_i l
    have l : s.live = false := by simpa using l
    have h := Option.some.inj h
    subst h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,live_ (by simp [l]) (by simp)⟩
    all_goals simp [n1,n2,n3,n4,n5,l]
  · rename_i l
    have l : s.live = true := by simpa using l
    have h := Option.some.inj h
    subst h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,live_ (by simp [l]) (by simp)⟩
    all_goals simp only [n1,n2,n3,n4,n5,l,ite_true]
    · simp
    · by_cases w : kind = .weak
      · rw [w,all_only]; simp
      · rw [flat_only kind w]; simp [w]
    · by_cases w : kind = .thread
      · rw [w,all_only]; simp
      · rw [flat_only kind w]; simp [w]
    · simp
    · simp
    · simp
    · simp

/-! All of them -/

/-- The targets that the rows of a library name. -/
def Aimed (targets : Option (List String)) (rows : List (String × Node)) : Prop :=
  match targets with
  | none => rows.lookup "targets" = none ∧ rows.lookup "archs" = none
  | some ws => ∃ v, texts v = some ws ∧ (rows.lookup "targets" = some v ∧ rows.lookup "archs" = none ∨ rows.lookup "archs" = some v ∧ rows.lookup "targets" = none)

/-- What the reader has found so far is what the rows say. -/
structure Says (a : Aim) (s : State) (t : Tree) : Prop where
  fits : Fits s t
  inside : ∀ k, s.section_ = some k → k ∈ sections ∧ s.fixed = true
  late : s.opened = true → s.first = false
  early : s.fixed = false → ∀ r ∈ t.rows, ∀ on on' f g, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → ofRow on f g r = ofRow on' f g r
  name_ : t.rows.lookup "install-name" = s.name.map .text
  platform : t.rows.lookup "platform" = s.platform.map .text
  current : t.rows.lookup "current-version" = s.current.map .text
  compatibility : t.rows.lookup "compatibility-version" = s.compatibility.map .text
  targets : Aimed s.targets t.rows
  exports : s.exports = (gather (s.on a) (symbols_ s.version (·.names s.version)) nothing t.rows).filter a.asked
  weak : s.weak = gather (s.on a) (symbols_ s.version (only .weak)) nothing t.rows
  threads : s.threads = (gather (s.on a) (symbols_ s.version (only .thread)) nothing t.rows).filter a.asked
  reexports : s.reexports = gather (s.on a) libraries_ nothing t.rows
  clients : s.clients = if s.root then gather anyone clients_ nothing t.rows else []
  limited : s.limited = !(gather anyone limits_ nothing t.rows).isEmpty
  umbrella : s.umbrella = if s.root then (gather (s.on a) umbrella_ covers t.rows).head? else none
  live : ∀ k items e, t.last = some (k,items,some e) → k ∉ ignored → s.live = s.on a (aims e.reverse) ∧ s.counts = anyone (aims e.reverse)

theorem says_new (a : Aim) (v r i) : Says a (.new v r i) {} := by
  refine ⟨⟨rfl,rfl⟩,?_,?_,?_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,?_,rfl,?_,?_⟩
  all_goals simp [State.new,Tree.rows,gather]

theorem look_same {k : String} {v : Node} {rows} : List.lookup k ((k,v)::rows) = some v := by simp
theorem look_other {k k' : String} {v : Node} {rows} (h : k ≠ k') : List.lookup k' ((k,v)::rows) = rows.lookup k' := by
  rw [List.lookup_cons]
  cases e : (k' == k) with
  | true => exact absurd (by simpa using e) (Ne.symm h)
  | false => rfl

theorem gather_on {on on' f g} {rows : List (String × Node)} (h : ∀ r ∈ rows, ofRow on f g r = ofRow on' f g r) : gather on f g rows = gather on' f g rows := by
  unfold gather
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left fun r m => h r (by simpa using m)]

theorem symbols_idle {v names} : ∀ sec ∈ ignored, ∀ k x, symbols_ v names sec k x = [] := by
  intro sec m k x; unfold symbols_; rw [ite_eq_left (by simp [m])]
theorem libraries_idle : ∀ sec ∈ ignored, ∀ k x, libraries_ sec k x = [] := by
  intro sec m k x; unfold libraries_; rw [ite_eq_left (by simp [m])]
theorem clients_idle : ∀ sec ∈ ignored, ∀ k x, clients_ sec k x = [] := by
  intro sec m k x; unfold clients_; rw [ite_eq_left (by simp [m])]
theorem limits_idle : ∀ sec ∈ ignored, ∀ k x, limits_ sec k x = [] := by
  intro sec m k x; unfold limits_; rw [ite_eq_left (by simp [m])]
theorem umbrella_idle : ∀ sec ∈ ignored, ∀ k x, umbrella_ sec k x = [] := by
  intro sec m k x; unfold umbrella_; rw [ite_eq_left (.inl fun e => absurd (e ▸ m) (by decide))]

/-- A key of the library, which leaves what entries say alone. -/
theorem row_says' {a : Aim} {s s' : State} {t : Tree} {k : String} {v : Node} (h : Says a s t)
    (same : s'.version = s.version ∧ s'.root = s.root ∧ s'.implicit = s.implicit ∧ s'.fixed = s.fixed ∧ s'.section_ = none ∧ s'.opened = false ∧
      s'.exports = s.exports ∧ s'.weak = s.weak ∧ s'.threads = s.threads ∧ s'.reexports = s.reexports ∧ s'.clients = s.clients ∧ s'.limited = s.limited)
    (on_ : s.fixed = false ∨ ∀ ws, s'.on a ws = s.on a ws)
    (flat : ∀ on on' f g, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → ofRow on f g (k,v) = ofRow on' f g (k,v))
    (quiet : ∀ on f, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → ofRow on f nothing (k,v) = [])
    (name_ : ((k,v)::t.rows).lookup "install-name" = s'.name.map .text) (platform : ((k,v)::t.rows).lookup "platform" = s'.platform.map .text)
    (current : ((k,v)::t.rows).lookup "current-version" = s'.current.map .text)
    (compatibility : ((k,v)::t.rows).lookup "compatibility-version" = s'.compatibility.map .text)
    (targets : Aimed s'.targets ((k,v)::t.rows))
    (umbrella : ∀ on, s'.umbrella = if s.root then s.umbrella.or (ofRow on umbrella_ covers (k,v)).head? else none) : Says a s' (t.grow (.row k v)) := by
  obtain ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12⟩ := same
  have rows_ : (t.grow (.row k v)).rows = (k,v)::t.rows := rfl
  have more {f g} (i : ∀ sec ∈ ignored, ∀ k v, f sec k v = []) : gather (s'.on a) f g ((k,v)::t.rows) = gather (s.on a) f g t.rows++ofRow (s'.on a) f g (k,v) := by
    rw [gather_cons]; congr 1
    rcases on_ with e | e
    · exact gather_on fun r m => h.early e r m _ _ _ _ i
    · rw [show s'.on a = s.on a from funext e]
  refine ⟨⟨m5,m6⟩,by rw [m5]; simp,by rw [m6]; simp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro e r m
    rw [rows_] at m
    rcases List.mem_cons.mp m with rfl | m
    · exact flat
    · exact h.early (m4 ▸ e) r m
  all_goals first | (rw [rows_]; first | assumption | skip) | (intro k items e x; cases x)
  · rw [more symbols_idle,quiet _ _ symbols_idle,List.append_nil,m7,m1,h.exports]
  · rw [more symbols_idle,quiet _ _ symbols_idle,List.append_nil,m8,m1,h.weak]
  · rw [more symbols_idle,quiet _ _ symbols_idle,List.append_nil,m9,m1,h.threads]
  · rw [more libraries_idle,quiet _ _ libraries_idle,List.append_nil,m10,h.reexports]
  · rw [gather_cons,quiet _ _ clients_idle,List.append_nil,m11,m2,h.clients]
  · rw [gather_cons,quiet _ _ limits_idle,List.append_nil,m12,h.limited]
  · rw [more umbrella_idle,umbrella (s'.on a),m2,h.umbrella]
    cases s.root <;> simp [List.head?_append]

/-- What a key of a library changes. -/
theorem row_says {a : Aim} {s s' : State} {t : Tree} {k : String} {v : Node} (h : Says a s t) (e : s.row k v = some s') : Says a s' (t.grow (.row k v)) := by
  have um : s.umbrella = if s.root then s.umbrella.or none else none := by
    rw [h.umbrella]; cases s.root <;> simp
  have look {k' : String} (n : k ≠ k') : List.lookup k' ((k,v)::t.rows) = t.rows.lookup k' := look_other n
  have aimed_ (n1 : k ≠ "targets") (n2 : k ≠ "archs") : Aimed s.targets ((k,v)::t.rows) := by
    have := h.targets
    unfold Aimed at this ⊢
    rw [look n1,look n2]; exact this
  unfold State.row at e
  simp only at e
  split at e
  · rename_i k1
    split at e
    · cases e
    rename_i free
    obtain ⟨ws,tx,e⟩ := Option.map_eq_some_iff.mp e
    subst e
    have free : s.fixed = false ∧ s.targets = none := by simpa using free
    have none_ := h.targets
    rw [free.2] at none_
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inl free.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro on on' f g _; rw [flat_texts tx,flat_texts tx]
    · intro on f _; exact flat_texts tx _ _ _
    · rw [look (by rcases k1 with h | h <;> rw [h] <;> decide)]; exact h.name_
    · rw [look (by rcases k1 with h | h <;> rw [h] <;> decide)]; exact h.platform
    · rw [look (by rcases k1 with h | h <;> rw [h] <;> decide)]; exact h.current
    · rw [look (by rcases k1 with h | h <;> rw [h] <;> decide)]; exact h.compatibility
    · refine ⟨v,tx,?_⟩
      rcases k1 with rfl | rfl
      · exact .inl ⟨look_same,by rw [look (by decide)]; exact none_.2⟩
      · exact .inr ⟨look_same,by rw [look (by decide)]; exact none_.1⟩
    · intro on; rw [flat_texts tx]; exact um
  rename_i k1
  have k1 : k ≠ "targets" ∧ k ≠ "archs" := by simpa using k1
  split at e
  · rename_i k2
    cases e
    have other (w) (m : w ∉ ignored) : k ≠ w := fun e => m (e ▸ k2)
    have nil_ {on f g} (i : ∀ sec ∈ ignored, ∀ k v, f sec k v = []) (j : ∀ w, g k w = []) : ofRow on f g (k,v) = [] := by
      cases v with
      | list xs =>
        simp only [ofRow]
        rw [List.flatMap_eq_nil_iff]
        intro x _
        cases x with
        | table e => simp only [ofEntry]; split <;> simp [i k k2]
        | _ => rfl
      | text => simp [ofRow,j]
      | table => rfl
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inr fun _ => rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro on on' f g i
      cases v with
      | text => rfl
      | table => rfl
      | list => exact (nil_ (on := on) (g := nothing) i fun _ => rfl).trans (nil_ (on := on') (g := nothing) i fun _ => rfl).symm
    · intro on f i; exact nil_ i fun _ => rfl
    · rw [look (other _ (by decide))]; exact h.name_
    · rw [look (other _ (by decide))]; exact h.platform
    · rw [look (other _ (by decide))]; exact h.current
    · rw [look (other _ (by decide))]; exact h.compatibility
    · exact aimed_ k1.1 k1.2
    · intro on; rw [nil_ umbrella_idle (fun w => by unfold covers; rw [ite_eq_right (other _ (by decide))])]; exact um
  rename_i k2
  split at e
  rotate_left
  · cases e
  rename_i w
  have flat : ∀ on on' f g, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → ofRow on f g (k,.text w) = ofRow on' f g (k,.text w) := fun _ _ _ _ _ => rfl
  have quiet : ∀ on f, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → ofRow on f nothing (k,.text w) = [] := by intros; simp [ofRow,nothing]
  have uncovered (n : k ≠ "parent-umbrella") : ∀ on, s.umbrella = if s.root then s.umbrella.or (ofRow on umbrella_ covers (k,.text w)).head? else none := by
    intro on; simp only [ofRow,covers,n,ite_false,ite_self,List.head?_nil]; exact um
  split at e
  · rename_i kk
    subst kk
    split at e
    rotate_left
    · cases e
    cases e
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inr fun _ => rfl) flat quiet ?_ ?_ ?_ ?_ ?_ (uncovered (by decide))
    · rw [look (by decide)]; exact h.name_
    · rw [look (by decide)]; exact h.platform
    · rw [look (by decide)]; exact h.current
    · rw [look (by decide)]; exact h.compatibility
    · exact aimed_ k1.1 k1.2
  split at e
  · rename_i kk
    subst kk
    split at e
    · cases e
    rename_i free
    cases e
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inl (by simpa using free)) flat quiet ?_ look_same ?_ ?_ ?_ (uncovered (by decide))
    · rw [look (by decide)]; exact h.name_
    · rw [look (by decide)]; exact h.current
    · rw [look (by decide)]; exact h.compatibility
    · exact aimed_ k1.1 k1.2
  split at e
  · rename_i kk
    subst kk
    split at e
    · cases e
    rename_i free
    cases e
    have free : s.fixed = false ∧ s.name = none := by simpa using free
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inl free.1) flat quiet look_same ?_ ?_ ?_ ?_ (uncovered (by decide))
    · rw [look (by decide)]; exact h.platform
    · rw [look (by decide)]; exact h.current
    · rw [look (by decide)]; exact h.compatibility
    · exact aimed_ k1.1 k1.2
  split at e
  · rename_i kk
    subst kk
    cases e
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inr fun _ => rfl) flat quiet ?_ ?_ look_same ?_ ?_ (uncovered (by decide))
    · rw [look (by decide)]; exact h.name_
    · rw [look (by decide)]; exact h.platform
    · rw [look (by decide)]; exact h.compatibility
    · exact aimed_ k1.1 k1.2
  split at e
  · rename_i kk
    subst kk
    cases e
    refine row_says' h ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (.inr fun _ => rfl) flat quiet ?_ ?_ ?_ look_same ?_ (uncovered (by decide))
    · rw [look (by decide)]; exact h.name_
    · rw [look (by decide)]; exact h.platform
    · rw [look (by decide)]; exact h.current
    · exact aimed_ k1.1 k1.2
  split at e
  rotate_left
  · cases e
  rename_i kk
  subst kk
  split at e
  · cases e
  rename_i w0
  have e := Option.some.inj e
  have on_ : ∀ ws, s'.on a ws = s.on a ws := by rw [← e]; unfold State.cover; split <;> intro ws <;> rfl
  have co : ∀ on, ofRow on umbrella_ covers ("parent-umbrella",.text w) = [w] := by intro on; simp [ofRow,covers,w0]
  have same_ : s'.version = s.version ∧ s'.root = s.root ∧ s'.implicit = s.implicit ∧ s'.fixed = s.fixed ∧ s'.section_ = none ∧ s'.opened = false ∧
      s'.exports = s.exports ∧ s'.weak = s.weak ∧ s'.threads = s.threads ∧ s'.reexports = s.reexports ∧ s'.clients = s.clients ∧ s'.limited = s.limited := by
    rw [← e]; unfold State.cover; split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have rest : s'.name = s.name ∧ s'.platform = s.platform ∧ s'.current = s.current ∧ s'.compatibility = s.compatibility ∧ s'.targets = s.targets := by
    rw [← e]; unfold State.cover; split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  refine row_says' h same_ (.inr on_) flat quiet ?_ ?_ ?_ ?_ ?_ ?_
  · rw [look (by decide),rest.1]; exact h.name_
  · rw [look (by decide),rest.2.1]; exact h.platform
  · rw [look (by decide),rest.2.2.1]; exact h.current
  · rw [look (by decide),rest.2.2.2.1]; exact h.compatibility
  · rw [rest.2.2.2.2]; exact aimed_ k1.1 k1.2
  · intro on
    rw [co,← e]
    unfold State.cover
    cases r : s.root <;> cases u : s.umbrella <;> simp [r,u] at um ⊢

theorem mem_ne {k w : String} (m : k ∈ sections) (n : w ∉ sections) : k ≠ w := fun e => n (e ▸ m)

theorem start_says {a : Aim} {s s' : State} {t : Tree} {k : String} (h : Says a s t) (e : s.step a (.start k) = some s') : Says a s' (t.grow (.start k)) := by
  unfold State.step at e
  dsimp only at e
  split at e
  rotate_left
  · cases e
  rename_i m
  cases e
  have look {w : String} (n : w ∉ sections) : List.lookup w ((k,Node.text "")::t.rows) = t.rows.lookup w := look_other (mem_ne m n)
  have more {on f g} : gather on f g ((k,.text "")::t.rows) = gather on f g t.rows := by rw [gather_cons]; simp [ofRow]
  have rows_ : (t.grow (.start k)).rows = (k,.text "")::t.rows := rfl
  refine ⟨⟨rfl,rfl⟩,fun _ x => by cases x; exact ⟨m,rfl⟩,by simp,by simp,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rw [rows_] | (intro k items e x; cases x)
  · rw [look (by decide)]; exact h.name_
  · rw [look (by decide)]; exact h.platform
  · rw [look (by decide)]; exact h.current
  · rw [look (by decide)]; exact h.compatibility
  · unfold Aimed; rw [look (by decide),look (by decide)]; exact h.targets
  all_goals rw [more]
  · exact h.exports
  · exact h.weak
  · exact h.threads
  · exact h.reexports
  · exact h.clients
  · exact h.limited
  · exact h.umbrella

/-- What a key of an entry says. `E` is what the entry had before it. -/
theorem entry_says {a : Aim} {s s1 s' : State} {t t' : Tree} {sec k : String} {v : Node} {E : List (String × Node)} {items e'} (h : Says a s t) (known : sec ∈ sections) (f' : s.fixed = true)
    (same : s1 = { s with live := s1.live, counts := s1.counts, first := s1.first, dash := s1.dash, opened := s1.opened, column := s1.column })
    (live : sec ∉ ignored → s1.live = s.on a (aims E) ∧ s1.counts = anyone (aims E)) (first : s1.first = true → E = [])
    (ad : Adds a s1 sec k v s') (section_ : s'.section_ = some sec) (fits : Fits s' t')
    (look : ∀ w, w ∉ sections → t'.rows.lookup w = t.rows.lookup w) (last : t'.last = some (sec,items,some e')) (e_ : e'.reverse = E++[(k,v)])
    (more : ∀ on f g, (∀ sec ∈ ignored, ∀ k v, f sec k v = []) → (isAim k → f sec k v = []) → (sec ∉ ignored → isAim k → E = []) →
      gather on f g t'.rows = gather on f g t.rows++if on (aims E) then f sec k v else []) : Says a s' t' := by
  have ⟨n1,n2,n3,n4,n5,n6,n7,n8,n9,n10⟩ := ad.same
  have p {α} (g : State → α) (q : ∀ l c x d o i, g { s with live := l, counts := c, first := x, dash := d, opened := o, column := i } = g s) : g s1 = g s := by rw [same]; exact q ..
  rw [p (·.version) (by intros; rfl)] at n1
  rw [p (·.root) (by intros; rfl)] at n2
  rw [p (·.implicit) (by intros; rfl)] at n3
  rw [p (·.targets) (by intros; rfl)] at n4
  rw [p (·.platform) (by intros; rfl)] at n5
  rw [p (·.name) (by intros; rfl)] at n6
  rw [p (·.current) (by intros; rfl)] at n7
  rw [p (·.compatibility) (by intros; rfl)] at n8
  rw [p (·.fixed) (by intros; rfl)] at n9
  have on_ : s'.on a = s.on a := by
    funext ws; unfold State.on State.here State.applies; rw [n3,n4,n5,n6]
  have l1 {f : Part} (i : ∀ sec ∈ ignored, ∀ k v, f sec k v = []) : (if s1.live then f sec k v else []) = if s.on a (aims E) then f sec k v else [] := by
    by_cases idle_ : sec ∈ ignored
    · rw [i _ idle_]; simp
    · rw [(live idle_).1]
  have l2 {f : Part} (i : ∀ sec ∈ ignored, ∀ k v, f sec k v = []) : (if s1.counts then f sec k v else []) = if anyone (aims E) then f sec k v else [] := by
    by_cases idle_ : sec ∈ ignored
    · rw [i _ idle_]; simp
    · rw [(live idle_).2]
  have E0 : sec ∉ ignored → isAim k → E = [] := by
    intro i x
    have mv := ad.live i
    unfold Moves at mv
    rw [ite_eq_left x] at mv
    exact first mv.1
  refine ⟨fits,fun _ x => Option.some.inj (section_.symm.trans x) ▸ ⟨known,n9.trans f'⟩,fun _ => n10,fun x => absurd (x.symm.trans (n9.trans f')) (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [look _ (by decide),n6]; exact h.name_
  · rw [look _ (by decide),n5]; exact h.platform
  · rw [look _ (by decide),n7]; exact h.current
  · rw [look _ (by decide),n8]; exact h.compatibility
  · unfold Aimed; rw [look _ (by decide),look _ (by decide),n4]; exact h.targets
  · rw [on_,n1,more _ _ _ symbols_idle (fun x => by unfold symbols_; rw [ite_eq_left (by simp [x])]) E0,ad.exports,l1 symbols_idle,p (·.exports) (by intros; rfl),p (·.version) (by intros; rfl),List.filter_append,h.exports]
  · rw [on_,n1,more _ _ _ symbols_idle (fun x => by unfold symbols_; rw [ite_eq_left (by simp [x])]) E0,ad.weak,l1 symbols_idle,p (·.weak) (by intros; rfl),p (·.version) (by intros; rfl),h.weak]
  · rw [on_,n1,more _ _ _ symbols_idle (fun x => by unfold symbols_; rw [ite_eq_left (by simp [x])]) E0,ad.threads,l1 symbols_idle,p (·.threads) (by intros; rfl),p (·.version) (by intros; rfl),List.filter_append,h.threads]
  · rw [on_,more _ _ _ libraries_idle (fun x => by unfold libraries_; rw [ite_eq_left (by simp [x])]) E0,ad.reexports,l1 libraries_idle,p (·.reexports) (by intros; rfl),h.reexports]
  · rw [n2,more _ _ _ clients_idle (fun x => by unfold clients_; rw [ite_eq_left (by simp [x])]) E0,ad.clients,← l2 clients_idle,p (·.clients) (by intros; rfl),p (·.root) (by intros; rfl),h.clients]
    cases s.root <;> simp
  · rw [more _ _ _ limits_idle (fun x => by unfold limits_; rw [ite_eq_left (by simp [x])]) E0,ad.limited,← l2 limits_idle,p (·.limited) (by intros; rfl),h.limited]
    cases gather anyone limits_ nothing t.rows <;> cases s1.counts <;> simp
  · rw [on_,n2,more _ _ _ umbrella_idle (fun x => by unfold umbrella_; rw [ite_eq_left (by simp [x])]) E0,ad.umbrella,l1 umbrella_idle,p (·.umbrella) (by intros; rfl),p (·.root) (by intros; rfl),h.umbrella]
    cases s.root
    · simp
    · cases gather (s.on a) umbrella_ covers t.rows <;> simp
  · intro k0 items0 e0 x idle_
    rw [last] at x
    cases x
    obtain ⟨l1,l2⟩ := live idle_
    have mv := ad.live idle_
    unfold Moves at mv
    rw [e_,on_]
    cases x : isAim k with
    | false =>
      rw [x] at mv
      rw [aims_append (by simpa [isAim] using x)]
      exact ⟨mv.1.trans l1,mv.2.trans l2⟩
    | true =>
      rw [x] at mv
      obtain ⟨_,ws,tx,c,m1,m2⟩ := mv
      obtain rfl := E0 idle_ x
      have : aims ([]++[(k,v)]) = some ws := by simp only [aims,List.nil_append,List.findSome?_cons,show (k = "targets" ∨ k = "archs") = True by simpa [isAim] using x,ite_true,tx,Option.getD_some]
      rw [this]
      refine ⟨?_,c⟩
      have ap : s1.applies a ws = s.applies a ws := p (·.applies a ws) (by intros; rfl)
      rw [ap] at m1
      unfold State.on at l1 ⊢
      simp only [aims,List.findSome?_nil,Bool.and_true] at l1
      cases y : s1.live with
      | false => rw [m2 y,← l1,y]; rfl
      | true =>
        rw [← l1,y]
        show s'.live = (true && decide (s.applies a ws = some true))
        rw [m1 y]
        cases s'.live <;> simp

theorem entry_one {on f sec k v} (i : isAim k → f sec k v = []) : ofEntry on f sec (.table [(k,v)]) = if on (aims []) then f sec k v else [] := by
  cases x : isAim k with
  | true => simp only [ofEntry,List.flatMap_cons,List.flatMap_nil,i x,List.append_nil,ite_self]
  | false =>
    have := aims_append (e := []) (v := v) (show ¬ (k = "targets" ∨ k = "archs") by simpa [isAim] using x)
    simp only [ofEntry,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [show aims [(k,v)] = aims [] from this]

theorem item_says {a : Aim} {s s' : State} {t : Tree} {d c : Nat} {k : String} {v : Node} (h : Says a s t) (fine : d < c) (e : s.step a (.item d c k v) = some s') : Says a s' (t.grow (.item d c k v)) := by
  obtain ⟨sec,e1,step⟩ := Option.bind_eq_some_iff.mp e
  split at step
  · cases step
  obtain ⟨here,e2,step⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨g1,g2,g3,g4⟩ := field_keeps step
  simp only at g1 g2 g3 g4
  obtain ⟨known,fixed_⟩ := h.inside _ e1
  have fits := h.fits
  have on_ : s.on a (aims []) = here := by simp [State.on,aims,e2]
  have ad := adds known step
  obtain ⟨done,last⟩ := t
  cases last with
  | none => rw [fits.1] at e1; cases e1
  | some x =>
  obtain ⟨k0,items,e⟩ := x
  have k0_ : k0 = sec := by
    cases e with
    | none => have := fits.1; rw [e1] at this; exact (Option.some.inj this).symm
    | some e => have := fits.1; rw [e1] at this; exact (Option.some.inj this).symm
  subst k0_
  cases e with
  | none =>
    refine entry_says (E := []) (e' := [(k,v)]) (items := []) h known fixed_ rfl (fun _ => ⟨on_.symm,rfl⟩) (fun _ => rfl) ad (g1.trans e1) ⟨g1.trans e1,g2,by rw [g3,g4]; exact fine,by simp⟩ ?_ rfl rfl ?_
    · intro w n
      show List.lookup w ((k0,_)::done) = List.lookup w ((k0,_)::done)
      rw [look_other (mem_ne known n),look_other (mem_ne known n)]
    · intro on f g i j _
      show gather on f g ((k0,.list [.table [(k,v)]])::done) = gather on f g ((k0,.text "")::done)++_
      rw [gather_cons,gather_cons]
      simp only [ofRow,List.flatMap_cons,List.flatMap_nil,List.append_nil,ite_true,entry_one j]
  | some e =>
    refine entry_says (E := []) (e' := [(k,v)]) (items := .table e.reverse::items) h known fixed_ rfl (fun _ => ⟨on_.symm,rfl⟩) (fun _ => rfl) ad (g1.trans e1) ⟨g1.trans e1,g2,by rw [g3,g4]; exact fine,by simp⟩ ?_ rfl rfl ?_
    · intro w n
      show List.lookup w ((k0,_)::done) = List.lookup w ((k0,_)::done)
      rw [look_other (mem_ne known n),look_other (mem_ne known n)]
    · intro on f g i j _
      show gather on f g ((k0,.list (Node.table [(k,v)]::.table e.reverse::items).reverse)::done) = gather on f g ((k0,.list (.table e.reverse::items).reverse)::done)++_
      rw [gather_cons,gather_cons]
      simp only [ofRow]
      rw [List.reverse_cons (a := Node.table [(k,v)]),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,entry_one j,List.append_assoc]

theorem field_says {a : Aim} {s s' : State} {t : Tree} {c : Nat} {k : String} {v : Node} (h : Says a s t) (e : s.step a (.field c k v) = some s') : Says a s' (t.grow (.field c k v)) := by
  obtain ⟨sec,e1,step⟩ := Option.bind_eq_some_iff.mp e
  split at step
  · cases step
  rename_i open_
  have open_ : s.opened = true ∧ c = s.column := by simpa using open_
  obtain ⟨g1,g2,g3,g4⟩ := field_keeps step
  obtain ⟨known,fixed_⟩ := h.inside _ e1
  have fits := h.fits
  have late := h.late open_.1
  have ad := adds known step
  have live := h.live
  obtain ⟨done,last⟩ := t
  cases last with
  | none => rw [fits.1] at e1; cases e1
  | some x =>
  obtain ⟨k0,items,e⟩ := x
  cases e with
  | none => have := fits.2; rw [open_.1] at this; cases this
  | some e =>
  have k0_ : k0 = sec := by have := fits.1; rw [e1] at this; exact (Option.some.inj this).symm
  subst k0_
  obtain ⟨_,_,deep,_⟩ := fits
  refine entry_says (E := e.reverse) (e' := (k,v)::e) (items := items) h known fixed_ rfl (fun n => live _ _ _ rfl n) (fun x => by rw [late] at x; cases x) ad (g1.trans e1)
    ⟨g1.trans e1,g2.trans open_.1,by rw [g3,g4]; exact deep,by simp⟩ ?_ rfl (List.reverse_cons) ?_
  · intro w n
    show List.lookup w ((k0,_)::done) = List.lookup w ((k0,_)::done)
    rw [look_other (mem_ne known n),look_other (mem_ne known n)]
  · intro on f g i j E0
    show gather on f g ((k0,.list (Node.table ((k,v)::e).reverse::items).reverse)::done) = gather on f g ((k0,.list (.table e.reverse::items).reverse)::done)++_
    rw [gather_cons,gather_cons]
    simp only [ofRow]
    simp only [List.reverse_cons (as := items),List.flatMap_append,List.append_assoc]
    congr 2
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,ofEntry,List.reverse_cons,List.flatMap_append]
    by_cases idle_ : k0 ∈ ignored
    · have nil_ : ∀ l : List (String × Node), l.flatMap (fun _ => ([] : List String)) = [] := fun l => by induction l <;> simp_all
      simp [i _ idle_,nil_]
    cases x : isAim k with
    | true => rw [j x,E0 idle_ x]; simp
    | false =>
      rw [aims_append (by simpa [isAim] using x)]
      split <;> simp

theorem run_says {a : Aim} : ∀ (es : List Event) (s s' : State) (t : Tree), Says a s t → (∀ e ∈ es, e.fine) → s.run a es = some s' → Says a s' (es.foldl Tree.grow t) := by
  intro es
  induction es with
  | nil => intro s s' t h _ e; cases e; exact h
  | cons e es ih =>
    intro s s' t h fine run
    obtain ⟨s1,step,run⟩ := Option.bind_eq_some_iff.mp run
    refine ih s1 s' (t.grow e) ?_ (fun x m => fine x (List.mem_cons_of_mem _ m)) run
    cases e with
    | row => exact row_says h step
    | start => exact start_says h step
    | item => exact item_says h (fine _ List.mem_cons_self) step
    | field => exact field_says h step

end MachoLink.Bald.Stub
