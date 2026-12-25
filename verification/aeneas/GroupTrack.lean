import ScanStart

/-! Why the scan's `GroupPasses` skips no pass that it needs. GNU ld reads a group again only if the last pass added a name to the
list of undefined names, and Bald notes those passes. Here the notes are functions on numbered names. If an open reference is the
first that waits and its turn is in a later pass, then the pass before is noted. -/
open LinkResolve
namespace GroupTrack

/-- What is noted of a name: GNU ld has it in its list, so far only for weak references, and a file that was read defines it. -/
structure Flag where
  seen : Bool := false
  weak : Bool := false
  defined : Bool := false
  deriving DecidableEq

/-- A strong reference is noted, and the list grows. -/
def Flag.strong (f : Flag) : Flag × Bool :=
  if f.defined then (f, false) else if !f.seen || f.weak then ({ f with seen := true, weak := false }, true) else (f, false)
def Flag.ask (f : Flag) : Flag := if f.defined || f.seen then f else { f with seen := true, weak := true }
def Flag.define (f : Flag) : Flag := { f with defined := true }
/-- The name has had a strong reference. -/
def Flag.Asked (f : Flag) : Prop := f.seen = true ∧ f.weak = false

/-- The pass of a look, in the unit. -/
def pass (size : Nat → Nat) (t : Due) : Nat := t.visit / size t.unit

/-- The flags of the names, and the passes that added a name to the list. -/
structure Notes where
  flag : Nat → Flag
  grew : Nat → Nat → Prop

def Notes.set (s : Notes) (k : Nat) (f : Flag) : Notes := { s with flag := fun n => if n = k then f else s.flag n }
/-- A strong reference to `k`, which was read at `t`. -/
def Notes.strong (size : Nat → Nat) (s : Notes) (k : Nat) (t : Due) : Notes :=
  ⟨(s.set k (s.flag k).strong.1).flag, fun u n => s.grew u n ∨ ((s.flag k).strong.2 = true ∧ u = t.unit ∧ n = pass size t)⟩

/-- GNU ld makes this look: it is in the first pass, or the pass before is noted. -/
def Notes.Made (size : Nat → Nat) (s : Notes) (t : Due) : Prop := pass size t = 0 ∨ s.grew t.unit (pass size t - 1)

/-- A reference that waits. `read` says that its file was read, so that it is noted. -/
structure Wait where
  key : Nat
  due : Due
  read : Prop

/-- No later look from `t` on reaches a member with the name before `d`. -/
def First (size : Nat → Nat) (gives : Nat → Place → Prop) (k : Nat) (t d : Due) : Prop :=
  ∀ x u, gives k x → t.Lt u → u.At (size x.unit) x → ¬u.Lt d

variable {size : Nat → Nat} {gives : Nat → Place → Prop} {served : Nat → Prop} {now : Due} {ws : Wait → Prop} {s : Notes}

/-- What holds of the notes after the files up to `now` were read. An open name with a strong reference has one that waits, for the
first look that can serve the name since then, unless GNU ld has passed every member with it for good. -/
structure Inv (size : Nat → Nat) (gives : Nat → Place → Prop) (served : Nat → Prop) (now : Due) (ws : Wait → Prop) (s : Notes) : Prop where
  sound : ∀ k, (s.flag k).defined = true → served k
  asked : ∀ k, (s.flag k).Asked → ¬served k → (∃ x, gives k x ∧ now.unit ≤ x.unit) →
    ∃ y, ws y ∧ y.key = k ∧ s.Made size y.due ∧ ∃ t : Due, ¬now.Lt t ∧ First size gives k t y.due
  each : ∀ p, ws p → p.read → served p.key ∨ ∃ y, ws y ∧ y.key = p.key ∧ s.Made size y.due ∧ ¬p.due.Lt y.due

/-- **The pass of the first reference that waits is made**, unless its name has a definition. -/
theorem Inv.made (h : Inv size gives served now ws s) {x : Wait} (mx : ws x) (read : x.read) (first : ∀ y, ws y → ¬y.due.Lt x.due) (open_ : ¬served x.key) :
    s.Made size x.due := by
  obtain ⟨y, my, _, made, late⟩ := (h.each x mx read).resolve_left open_
  have : y.due = x.due := by
    rcases Due.lt_total (a := y.due) (b := x.due) with e | e | e
    · exact (first y my e).elim
    · exact e
    · exact (late e).elim
  rw [← this]; exact made

/-- More names have a definition, time goes on, and references to those names are dropped. -/
theorem Inv.on (h : Inv size gives served now ws s) {served' : Nat → Prop} {now' : Due} {ws' : Wait → Prop} (more : ∀ k, served k → served' k) (later : ¬now'.Lt now)
    (keep : ∀ p, ws p → served' p.key ∨ ws' p) (old : ∀ p, ws' p → p.read → ws p) : Inv size gives served' now' ws' s where
  sound k d := more k (h.sound k d)
  asked k a o e := by
    obtain ⟨y, my, ey, made, t, before, first⟩ := h.asked k a (fun g => o (more k g)) (e.imp fun _ g => ⟨g.1, Nat.le_trans (by unfold Due.Lt at later; omega) g.2⟩)
    refine ⟨y, (keep y my).resolve_left (by rw [ey]; exact o), ey, made, t, fun lt => ?_, first⟩
    rcases Due.lt_total (a := now) (b := t) with e | e | e
    · exact before e
    · exact later (e ▸ lt)
    · exact later (Due.lt_trans lt e)
  each p mp r := by
    by_cases o : served' p.key
    · exact .inl o
    obtain ⟨y, my, ey, made, late⟩ := (h.each p (old p mp r) r).resolve_left fun g => o (more _ g)
    exact .inr ⟨y, (keep y my).resolve_left (by rw [ey]; exact o), ey, made, late⟩

/-- A definition is noted. -/
theorem Inv.define (h : Inv size gives served now ws s) {k : Nat} (def_ : served k) : Inv size gives served now ws (s.set k (s.flag k).define) where
  sound n d := by
    by_cases e : n = k
    · rw [e]; exact def_
    · exact h.sound n (by simpa [Notes.set, e] using d)
  asked n a o e := h.asked n (by
    by_cases e : n = k
    · rw [e] at o; exact (o def_).elim
    · simpa [Notes.set, e] using a) o e
  each := h.each

/-- A weak reference is noted. -/
theorem Inv.ask (h : Inv size gives served now ws s) (k : Nat) : Inv size gives served now ws (s.set k (s.flag k).ask) where
  sound n d := h.sound n (by
    by_cases e : n = k
    · subst e
      simp only [Notes.set, ite_true, Flag.ask] at d
      split at d <;> exact d
    · simpa [Notes.set, e] using d)
  asked n a o e := h.asked n (by
    by_cases e : n = k
    · subst e
      simp only [Notes.set, ite_true, Flag.ask] at a
      split at a
      · exact a
      · exact absurd a.2 (by simp)
    · simpa [Notes.set, e] using a) o e
  each := h.each

/-- The next look from `t` is in the first pass of its unit, or in the pass of `t` or the one after. -/
theorem next_pass {t : Due} {x : Place} (inside : x.shelf < size x.unit) :
    pass size (t.next (size x.unit) x) = 0 ∨ ((t.next (size x.unit) x).unit = t.unit ∧
      (pass size (t.next (size x.unit) x) = pass size t ∨ pass size (t.next (size x.unit) x) = pass size t + 1)) := by
  unfold Due.next pass
  split
  · rename_i u
    split
    · exact .inr ⟨u, .inl (by rw [u])⟩
    · refine .inr ⟨u, ?_⟩
      dsimp only
      rw [u] at inside ⊢
      have pos : 0 < size t.unit := by omega
      generalize size t.unit = n at inside pos ⊢
      have a : (x.shelf + n - t.visit % n) % n < n := Nat.mod_lt _ pos
      generalize (x.shelf + n - t.visit % n) % n = d at a ⊢
      have lo : t.visit / n ≤ (t.visit + d) / n := Nat.div_le_div_right (by omega)
      have hi : (t.visit + d) / n ≤ t.visit / n + 1 := by
        rw [← Nat.add_div_right _ pos]; exact Nat.div_le_div_right (by omega)
      omega
  · exact .inl (Nat.div_eq_of_lt inside)

/-- A strong reference is noted. The file was read at `now`, in a pass that was made, and the reference waits for the next look at `x`, which is
the first that can serve it. -/
theorem Inv.strong (h : Inv size gives served now ws s) (k : Nat) (made : s.Made size now)
    (waits : ¬served k → (∃ x, gives k x ∧ now.unit ≤ x.unit) → ∃ y x, ws y ∧ y.key = k ∧ y.due = now.next (size x.unit) x ∧ x.shelf < size x.unit ∧ First size gives k now y.due) :
    Inv size gives served now ws (s.strong size k now) := by
  have up {t : Due} (g : s.Made size t) : (s.strong size k now).Made size t := g.imp_right .inl
  have pick (o : ¬served k) (e : ∃ x, gives k x ∧ now.unit ≤ x.unit) (grew : (s.flag k).strong.2 = true) :
      ∃ y, ws y ∧ y.key = k ∧ (s.strong size k now).Made size y.due ∧ ∃ t : Due, ¬now.Lt t ∧ First size gives k t y.due := by
    obtain ⟨y, x, my, ey, due_, inside, first⟩ := waits o e
    refine ⟨y, my, ey, ?_, now, Due.lt_irrefl _, first⟩
    rw [due_]
    rcases next_pass (size := size) (t := now) inside with z | ⟨u, z | z⟩
    · exact .inl z
    · rcases made with m | m
      · exact .inl (z.trans m)
      · exact .inr (.inl (by rw [u, z]; exact m))
    · exact .inr (.inr ⟨grew, u, by rw [z]; exact Nat.add_sub_cancel _ _⟩)
  refine ⟨fun n d => h.sound n ?_, fun n a o e => ?_, fun p mp r => ?_⟩
  · by_cases e : n = k
    · subst e
      simp only [Notes.strong, Notes.set, ite_true, Flag.strong] at d
      split at d
      · exact d
      · split at d <;> exact d
    · simpa [Notes.strong, Notes.set, e] using d
  · by_cases ek : n = k
    · subst ek
      cases g : (s.flag n).strong.2 with
      | true => exact pick o e g
      | false =>
        have same : (s.flag n).strong.1 = s.flag n := by
          revert g; unfold Flag.strong
          split
          · exact fun _ => rfl
          · split
            · exact fun g => by cases g
            · exact fun _ => rfl
        obtain ⟨y, my, ey, m, rest⟩ := h.asked n (by simpa [Notes.strong, Notes.set, same] using a) o e
        exact ⟨y, my, ey, up m, rest⟩
    · obtain ⟨y, my, ey, m, rest⟩ := h.asked n (by simpa [Notes.strong, Notes.set, ek] using a) o e
      exact ⟨y, my, ey, up m, rest⟩
  · refine (h.each p mp r).imp_right fun ⟨y, my, ey, m, late⟩ => ⟨y, my, ey, up m, late⟩

/-- After a strong reference is noted, its name has had one, or has a definition. -/
theorem Inv.noted (h : Inv size gives served now ws s) (k : Nat) (t : Due) : served k ∨ ((s.strong size k t).flag k).Asked := by
  simp only [Notes.strong, Notes.set, ite_true, Flag.strong]
  split
  · exact .inl (h.sound k (by assumption))
  · split
    · exact .inr ⟨rfl, rfl⟩
    · rename_i a
      refine .inr ?_
      unfold Flag.Asked
      revert a
      cases (s.flag k).seen <;> cases (s.flag k).weak <;> simp

/-- References are counted as read once their names are noted. Each waits for a look at a member with its name, after `now`. One that
waits for the first pass of a unit needs no note. -/
theorem Inv.read (h : Inv size gives served now ws s) {ws' : Wait → Prop} (keep : ∀ p, ws p → ∃ q, ws' q ∧ q.key = p.key ∧ q.due = p.due)
    (new : ∀ p, ws' p → p.read → (∃ q, ws q ∧ q.read ∧ q.key = p.key ∧ q.due = p.due) ∨
      ((served p.key ∨ (s.flag p.key).Asked) ∧ ∃ x, gives p.key x ∧ p.due.At (size x.unit) x ∧ now.Lt p.due) ∨ pass size p.due = 0) :
    Inv size gives served now ws' s where
  sound := h.sound
  asked k a o e := by
    obtain ⟨y, my, ey, made, rest⟩ := h.asked k a o e
    obtain ⟨q, mq, kq, dq⟩ := keep y my
    exact ⟨q, mq, kq.trans ey, by rw [dq]; exact made, by rw [dq]; exact rest⟩
  each p mp r := by
    by_cases o : served p.key
    · exact .inl o
    refine .inr ?_
    rcases new p mp r with ⟨q, mq, rq, kq, dq⟩ | ⟨a, x, gx, at_, later⟩ | early
    rotate_left 2
    · exact ⟨p, mp, rfl, .inl early, Due.lt_irrefl _⟩
    · obtain ⟨y, my, ey, made, late⟩ := (h.each q mq rq).resolve_left (by rw [kq]; exact o)
      obtain ⟨z, mz, kz, dz⟩ := keep y my
      exact ⟨z, mz, kz.trans (ey.trans kq), by rw [dz]; exact made, by rw [dz, ← dq]; exact late⟩
    · obtain ⟨y, my, ey, made, t, before, first⟩ := h.asked _ (a.resolve_left o) o ⟨x, gx, by have := at_.1; unfold Due.Lt at later; omega⟩
      obtain ⟨z, mz, kz, dz⟩ := keep y my
      refine ⟨z, mz, kz.trans ey, by rw [dz]; exact made, ?_⟩
      rw [dz]
      refine first x _ gx ?_ at_
      rcases Due.lt_total (a := now) (b := t) with e | e | e
      · exact (before e).elim
      · rw [← e]; exact later
      · exact Due.lt_trans e later
#print axioms Inv.made
#print axioms Inv.strong
/-- What a file does to the notes of a name. -/
inductive Event where
  | ask | strong | define

def Notes.event (size : Nat → Nat) (t : Due) (s : Notes) (e : Nat × Event) : Notes := match e.2 with
  | .ask => s.set e.1 (s.flag e.1).ask
  | .strong => s.strong size e.1 t
  | .define => s.set e.1 (s.flag e.1).define

theorem Notes.stays {t : Due} (s : Notes) (e : Nat × Event) {k : Nat} (a : (s.flag k).Asked) : ((s.event size t e).flag k).Asked := by
  obtain ⟨n, e⟩ := e
  by_cases h : k = n
  · subst h
    cases e <;> simp only [Notes.event, Notes.set, Notes.strong, ite_true, Flag.ask, Flag.strong, Flag.define]
    · rw [ite_eq_left (by simp [a.1])]; exact a
    · split
      · exact a
      · split
        · exact ⟨rfl, rfl⟩
        · exact a
    · exact a
  · cases e <;> simpa [Notes.event, Notes.set, Notes.strong, h] using a

theorem Notes.grows {t u : Due} (s : Notes) (e : Nat × Event) (m : s.Made size u) : (s.event size t e).Made size u := by
  obtain ⟨n, e⟩ := e
  cases e
  · exact m
  · exact m.imp_right .inl
  · exact m

/-- **The notes stay right when a file is read**, in whatever order they are made. Each strong reference that is noted is served or waits. -/
theorem Inv.file (es : List (Nat × Event)) : ∀ {s : Notes}, Inv size gives served now ws s → s.Made size now → (∀ k, (k, Event.define) ∈ es → served k) →
    (∀ k, (k, Event.strong) ∈ es → ¬served k → (∃ x, gives k x ∧ now.unit ≤ x.unit) →
      ∃ y x, ws y ∧ y.key = k ∧ y.due = now.next (size x.unit) x ∧ x.shelf < size x.unit ∧ First size gives k now y.due) →
    Inv size gives served now ws (es.foldl (Notes.event size now) s) ∧ (es.foldl (Notes.event size now) s).Made size now ∧
      (∀ k, (s.flag k).Asked → ((es.foldl (Notes.event size now) s).flag k).Asked) ∧
      ∀ k, (k, Event.strong) ∈ es → served k ∨ ((es.foldl (Notes.event size now) s).flag k).Asked := by
  induction es with
  | nil => exact fun h m _ _ => ⟨h, m, fun _ a => a, by simp⟩
  | cons e es ih =>
    intro s h m defs waits
    obtain ⟨k, e⟩ := e
    have step : Inv size gives served now ws (s.event size now (k, e)) := by
      cases e
      · exact h.ask k
      · exact h.strong k m (waits k (by simp))
      · exact h.define (defs k (by simp))
    obtain ⟨a, b, c, d⟩ := ih step (s.grows _ m) (fun n mn => defs n (by simp [mn])) (fun n mn => waits n (by simp [mn]))
    refine ⟨a, b, fun n an => c n (s.stays _ an), fun n mn => ?_⟩
    rcases List.mem_cons.mp mn with same | mn
    · cases same
      exact (h.noted _ now).imp_right (c _)
    · exact d n mn
#print axioms Inv.file
end GroupTrack
