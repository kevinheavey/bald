import GroupNames

/-! What `GroupPasses` holds is what `GroupTrack.Notes` says, and each of its methods makes the notes of one symbol. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_group_passes
open bald_resolve_extract_pipeline.bald_resolve_group_growing
open LinkResolve (Due)
namespace GroupNotes
open GroupTrack (Flag Notes pass)
open bald_resolve_extract_pipeline.bald_resolve_scan_order (Visit)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Changed := std.collections.hash.set.HashSet (Std.U32 × Std.U32)
/-- A visit as a time, in units of one shelf: its rank and its pass. -/
def time (v : Visit) : Due := ⟨v.rank.val, v.pass.val, 0, 0⟩
def one : Nat → Nat := fun _ => 1
abbrev Kind := bald_resolve_group_growing.Event
abbrev Act := GroupTrack.Event

/-- The flags of the names and the passes that grew the list are those of the notes. `num` numbers the names. -/
structure Shows (num : List Std.U8 → Nat) (m : Flags) (c : Changed) (s : Notes) : Prop where
  flags : ∀ n, Fits (look m n) (s.flag (num n)) = true
  grew : ∀ r p : Std.U32, (r, p) ∈ c.keys ↔ s.grew r.val p.val

/-- The notes that one symbol can lead to. A common symbol and a definition can be passed over. -/
def Leads : Kind → Nat → List (Nat × Act) → Prop
  | .StrongReference, k, es => es = [(k, .strong)]
  | .WeakReference, k, es => es = [(k, .ask)]
  | .Common, k, es => es = [(k, .strong)] ∨ es = []
  | .StrongDefinition, k, es => es = [(k, .define)] ∨ es = []
  | .WeakDefinition, k, es => es = [(k, .define)] ∨ es = []

def noted (s : Notes) (v : Visit) (es : List (Nat × Act)) : Notes := es.foldl (Notes.event one (time v)) s

/-- What `Event::note` does. -/
def result (f : Std.U8) : Kind → Bool × Std.U8
  | .StrongReference => refer f .Strong
  | .WeakReference => refer f .Weak
  | .Common => refer f .Common
  | .StrongDefinition => (false, defineAs f false)
  | .WeakDefinition => (false, defineAs f true)

theorem note_result (e : Kind) (f : Std.U8) : e.note f = ok (result f e) := by
  cases e <;> simp [bald_resolve_group_growing.Event.note, refers, defines, result]

theorem pair_eq (y x : Std.U32 × Std.U32) : (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32).partialEqInst.eq y x = ok (decide (y = x)) := by
  obtain ⟨a, b⟩ := y
  obtain ⟨c, d⟩ := x
  refine (Straight.pass (x := decide (a = c)) rfl _).trans ?_
  by_cases h : a = c
  · simp only [h, decide_true, ite_true]
    exact (show _ = ok (decide (b = d)) from rfl).trans (by simp)
  · simp [h]

theorem insert_exact (c : Changed) (v : Visit) : ∃ b c', std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) c (v.rank, v.pass) = ok (b, c') ∧
    ∀ x, x ∈ c'.keys ↔ x ∈ c.keys ∨ x = (v.rank, v.pass) := by
  refine ⟨_, _, std.collections.hash.set.HashSet.insert.spec _ c _ (pair_eq · _), fun x => ?_⟩
  split
  · exact ⟨.inl, fun h => h.elim id fun e => e ▸ by assumption⟩
  · simp [or_comm]

/-- The flags of one name change, and its symbol leads to these notes. -/
theorem write_shows {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) {m m' : Flags} {c c' : Changed} {s : Notes} (h : Shows num m c s) {n : List Std.U8} {e : Kind} {v : Visit}
    (wrote : ∀ k, look m' k = if k = n then (result (look m n) e).2 else look m k)
    (grew : ∀ x, x ∈ c'.keys ↔ x ∈ c.keys ∨ ((result (look m n) e).1 = true ∧ x = (v.rank, v.pass))) :
    ∃ es, Leads e (num n) es ∧ Shows num m' c' (noted s v es) := by
  have fits := h.flags n
  -- The notes of the other names stay.
  have make (es : List (Nat × Act)) (lead : Leads e (num n) es) (own : Fits (result (look m n) e).2 ((noted s v es).flag (num n)) = true)
      (rest : ∀ k, k ≠ num n → (noted s v es).flag k = s.flag k)
      (more : ∀ r p, (noted s v es).grew r p ↔ s.grew r p ∨ ((result (look m n) e).1 = true ∧ r = v.rank.val ∧ p = v.pass.val)) :
      ∃ es, Leads e (num n) es ∧ Shows num m' c' (noted s v es) := by
    refine ⟨es, lead, fun k => ?_, fun r p => ?_⟩
    · rw [wrote]
      split
      · rename_i e; rw [e]; exact own
      · rename_i ne; rw [rest _ fun h => ne (inj _ _ h)]; exact h.flags k
    · rw [grew, h.grew, more]
      simp only [Prod.mk.injEq, UScalar.eq_equiv]
  have p1 : pass one (time v) = v.pass.val := by simp [GroupTrack.pass, one, time]
  have strong (g : (result (look m n) e).1 = (s.flag (num n)).strong.2) (f : Fits (result (look m n) e).2 (s.flag (num n)).strong.1 = true) (lead : Leads e (num n) [(num n, .strong)]) :=
    make [(num n, .strong)] lead (by simpa [noted, Notes.event, Notes.strong, Notes.set] using f) (fun k ne => by simp [noted, Notes.event, Notes.strong, Notes.set, ne])
      (fun r p => by simp only [noted, List.foldl_cons, List.foldl_nil, Notes.event, Notes.strong, p1, g]; rfl)
  have none_ (g : (result (look m n) e).1 = false) (f : Fits (result (look m n) e).2 (s.flag (num n)) = true) (lead : Leads e (num n) []) :=
    make [] lead (by simpa [noted] using f) (fun k _ => by simp [noted]) (fun r p => by simp [noted, g])
  have other (a : Act) (na : a ≠ .strong) (g : (result (look m n) e).1 = false) (lead : Leads e (num n) [(num n, a)])
      (f : Fits (result (look m n) e).2 ((noted s v [(num n, a)]).flag (num n)) = true) :=
    make [(num n, a)] lead f (fun k ne => by cases a <;> simp_all [noted, Notes.event, Notes.set]) (fun r p => by cases a <;> simp_all [noted, Notes.event, Notes.set])
  cases e with
  | StrongReference => obtain ⟨a, b⟩ := strong_fits _ _ fits; exact strong a b rfl
  | WeakReference => obtain ⟨a, b⟩ := weak_fits _ _ fits; exact other .ask (by simp) a rfl (by simpa [noted, Notes.event, Notes.set, result] using b)
  | Common => rcases common_fits _ _ fits with ⟨a, b⟩ | ⟨a, b⟩ <;> [exact strong a b (.inl rfl); exact none_ a b (.inr rfl)]
  | StrongDefinition => rcases define_fits _ false _ fits with b | b <;> [exact other .define (by simp) rfl (.inl rfl) (by simpa [noted, Notes.event, Notes.set, result] using b); exact none_ rfl b (.inr rfl)]
  | WeakDefinition => rcases define_fits _ true _ fits with b | b <;> [exact other .define (by simp) rfl (.inl rfl) (by simpa [noted, Notes.event, Notes.set, result] using b); exact none_ rfl b (.inr rfl)]
#print axioms write_shows

/-- `g` holds these notes. -/
def Holds (num : List Std.U8 → Nat) (g : GroupPasses) (s : Notes) : Prop := Shows num g.flags g.changed s
/-- Only the flags and the passes differ. -/
def Same (g g' : GroupPasses) : Prop := g'.eager = g.eager ∧ g'.read = g.read ∧ g'.deferred = g.deferred

/-- What is left to do once the flags of the name were read. -/
theorem finish {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) {g : GroupPasses} {s : Notes} (h : Holds num g s) (n : Slice Std.U8) (e : Kind) (v : Visit)
    {put : Std.U8 → std.collections.hash.map.Entry Key Std.U8} (wrote : ∀ w k, look ⟨(put w).entries⟩ k = if k = n.val then w else look g.flags k) :
    ∃ g', (if (result (look g.flags n.val) e).1 then do
        let (_, hs) ← std.collections.hash.set.HashSet.insert (Pair.Insts.CoreCmpEq core.cmp.EqU32 core.cmp.EqU32) g.changed (v.rank, v.pass)
        ok ({ g with flags := ⟨(put (result (look g.flags n.val) e).2).entries⟩, changed := hs } : GroupPasses)
      else ok { g with flags := ⟨(put (result (look g.flags n.val) e).2).entries⟩ }) = ok g' ∧ Same g g' ∧ ∃ es, Leads e (num n.val) es ∧ Holds num g' (noted s v es) := by
  obtain ⟨b, c, run, keys_⟩ := insert_exact g.changed v
  cases grows : (result (look g.flags n.val) e).1 with
  | true =>
    refine ⟨_, (Straight.pass run _).trans rfl, ⟨rfl, rfl, rfl⟩, write_shows inj h (n := n.val) (wrote _) fun x => ?_⟩
    rw [keys_, grows]; simp
  | false =>
    refine ⟨_, rfl, ⟨rfl, rfl, rfl⟩, write_shows inj h (n := n.val) (wrote _) fun x => ?_⟩
    rw [grows]; simp

/-- **`note` makes the notes of one symbol.** -/
theorem note_exact {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) {g : GroupPasses} {s : Notes} (h : Holds num g s) (n : Slice Std.U8) (e : Kind) (v : Visit) :
    ∃ g', g.note v n e = ok g' ∧ Same g g' ∧ ∃ es, Leads e (num n.val) es ∧ Holds num g' (noted s v es) := by
  obtain ⟨x, put, h1, h2, wrote⟩ := entry_exact (σ := σ) g.flags n
  obtain ⟨g', run, rest⟩ := finish inj h n e v wrote
  refine ⟨g', ?_, rest⟩
  rw [← run]
  unfold GroupPasses.note
  refine (Straight.pass h1 _).trans ?_
  refine (Straight.pass h2 _).trans ?_
  refine (Straight.pass (note_result e _) _).trans ?_
  generalize result (look g.flags n.val) e = r
  obtain ⟨_ | _, w⟩ := r
  · rfl
  · exact (Straight.pass (x := (v.rank, v.pass)) rfl _).trans rfl

/-- The notes that a deferred symbol can lead to. -/
def Replays : deferred.Replayed → Nat → List (Nat × Act) → Prop
  | .Eager e, k, es => Leads e k es
  | .DefinedReference, k, es => es = [(k, .strong)] ∨ es = []

/-- **`replay_event` makes the notes of one symbol, too.** -/
theorem replay_exact {num : List Std.U8 → Nat} (inj : ∀ a b, num a = num b → a = b) {g : GroupPasses} {s : Notes} (h : Holds num g s) (n : Slice Std.U8) (r : deferred.Replayed) (v : Visit) :
    ∃ g', deferred.GroupPasses.replay_event g v n r = ok g' ∧ Same g g' ∧ ∃ es, Replays r (num n.val) es ∧ Holds num g' (noted s v es) := by
  obtain ⟨x, put, h1, h2, wrote⟩ := entry_exact (σ := σ) g.flags n
  have go (r : deferred.Replayed) (e : Kind) (inner : (match r with
      | .Eager event => do
        let (grows, flags) ← event.note (look g.flags n.val)
        ok (flags, grows)
      | .DefinedReference => do
        let i ← lift (look g.flags n.val &&& WEAK_ONLY)
        if i != 0#u8 then
          let (grows, flags) ← note_reference (look g.flags n.val) .Strong
          ok (flags, grows)
        else ok (look g.flags n.val, false)) = ok ((result (look g.flags n.val) e).2, (result (look g.flags n.val) e).1)) :
      ∃ g', deferred.GroupPasses.replay_event g v n r = ok g' ∧ Same g g' ∧ ∃ es, Leads e (num n.val) es ∧ Holds num g' (noted s v es) := by
    obtain ⟨g', run, rest⟩ := finish inj h n e v wrote
    refine ⟨g', ?_, rest⟩
    rw [← run]
    unfold deferred.GroupPasses.replay_event
    refine (Straight.pass h1 _).trans ?_
    refine (Straight.pass h2 _).trans ?_
    refine (Straight.pass inner _).trans ?_
    generalize result (look g.flags n.val) e = r
    obtain ⟨_ | _, w⟩ := r
    · rfl
    · exact (Straight.pass (x := (v.rank, v.pass)) rfl _).trans rfl
  cases r with
  | Eager e => exact go _ e ((Straight.pass (note_result e _) _).trans rfl)
  | DefinedReference =>
    by_cases weak : (look g.flags n.val &&& WEAK_ONLY != 0#u8) = true
    · obtain ⟨g', run, same, es, lead, holds⟩ := go .DefinedReference .StrongReference
        ((Straight.pass rfl _).trans ((ite_eq_left weak).trans ((Straight.pass (refers _ _) _).trans rfl)))
      exact ⟨g', run, same, es, .inl lead, holds⟩
    · refine ⟨{ g with flags := ⟨(put (look g.flags n.val)).entries⟩ }, ?_, ⟨rfl, rfl, rfl⟩, [], .inr rfl, fun k => ?_, h.grew⟩
      · unfold deferred.GroupPasses.replay_event
        refine (Straight.pass h1 _).trans ?_
        refine (Straight.pass h2 _).trans ?_
        refine (Straight.pass (x := (look g.flags n.val, false)) ?_ _).trans rfl
        exact (Straight.pass rfl _).trans (ite_eq_right weak)
      · show Fits (look ⟨(put (look g.flags n.val)).entries⟩ k) _ = true
        rw [wrote]
        split
        · rename_i e; rw [e]; exact h.flags _
        · exact h.flags k
#print axioms note_exact
#print axioms replay_exact
end GroupNotes
