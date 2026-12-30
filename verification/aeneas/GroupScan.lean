import GroupTime

/-! The notes about group passes during the replay of GNU ld's scan. They stay right when a named file is read and when a member is
loaded, so the pass of the first open reference is always made. -/
open LinkResolve
open DrainRun (hard)
namespace GroupScan
open GroupTrack
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A loaded file has the name. -/
def Gone (live : List Object) (k : Nat) : Prop := ∃ y ∈ live, Provides k y
/-- Members with the name lie here. -/
def Gives (t : Table) (k : Nat) (x : Place) : Prop := ∃ y, Lazy t.units y ∧ Provides k y ∧ x = t.place y

/-- The table is that of the command, whatever is loaded. -/
structure Whole (t : Table) : Prop where
  right : ∀ ys, (∀ y ∈ ys, Lazy t.units y) → t.Ordered ys
  small : ∀ o, (o ∈ t.reg ∧ o ∉ t.start) ∨ Lazy t.units o → (t.place o).shelf < t.size (t.place o).unit
  plain : ∀ o, o ∈ t.reg ∨ Lazy t.units o → ∀ d ∈ hard o, d.upgrade = false
  /-- No open reference comes from before the command. -/
  quiet : ∀ p ∈ t.start, ∀ d ∈ hard p, ¬LinkResolve.Early t d → ∀ x, ¬Gives t d.ref.key x
  apart : ∀ o, Lazy t.units o → o ∉ t.reg

theorem served {live : List Object} {d : Demand} (plain : d.upgrade = false) : Served live d ↔ Gone live d.ref.key :=
  ⟨fun ⟨y, my, x, mx, a⟩ => ⟨y, my, x, mx, a.1⟩, fun ⟨y, my, x, mx, e⟩ => ⟨y, my, x, mx, e, .inl plain⟩⟩
theorem offers {o : Object} {d : Demand} (plain : d.upgrade = false) : Offers .gnu d o ↔ Provides d.ref.key o := by
  constructor
  · intro h; obtain ⟨x, mx, a⟩ := h.answers; exact ⟨x, mx, a.1⟩
  · exact fun ⟨x, mx, e⟩ => ⟨.inl (by decide), x, mx, ⟨e, .inl plain⟩, .inl plain⟩

variable {t : Table}

/-- A loaded member has the name. -/
def Got (t : Table) (live : List Object) (k : Nat) : Prop := ∃ y ∈ live, y ∉ t.reg ∧ Provides k y

/-- A named file that is read by then has it. -/
def Named (t : Table) (now : Due) (k : Nat) : Prop := ∃ g ∈ t.reg, LinkResolve.Here t now g ∧ Provides k g

/-- The name is defined whenever the scan looks at a member that offers it from now on. A named file may still have to be read before that. -/
def Sure (t : Table) (now : Due) (live : List Object) (k : Nat) : Prop :=
  Got t live k ∨ ∀ y, Lazy t.units y → Provides k y → ∀ u : Due, u.At (t.size (t.place y).unit) (t.place y) → ¬u.Lt now → Named t u k

theorem Named.mono {now later : Due} {k : Nat} (h : Named t now k) (up : ¬later.Lt now) : Named t later k :=
  h.imp fun _ h => ⟨h.1, h.2.1.mono (LinkResolve.Due.up up), h.2.2⟩

theorem named_iff {now : Due} {d : Demand} (plain : d.upgrade = false) : LinkResolve.Met t now t.reg d ↔ Named t now d.ref.key :=
  ⟨fun ⟨y, my, h, x, mx, a⟩ => ⟨y, my, h my, x, mx, a.1⟩, fun ⟨y, my, h, x, mx, e⟩ => ⟨y, my, fun _ => h, x, mx, e, .inl plain⟩⟩

theorem met_or {now : Due} {live : List Object} {d : Demand} (h : LinkResolve.Met t now live d) : Got t live d.ref.key ∨ Named t now d.ref.key := by
  obtain ⟨y, my, here, x, mx, a⟩ := h
  by_cases r : y ∈ t.reg
  · exact .inr ⟨y, r, here r, x, mx, a.1⟩
  · exact .inl ⟨y, my, r, x, mx, a.1⟩

theorem Got.more {live more : List Object} {k : Nat} (h : Got t live k) (sub : ∀ o ∈ live, o ∈ more) : Got t more k := h.imp fun _ h => ⟨sub _ h.1, h.2⟩

theorem Sure.on {now later : Due} {live more : List Object} {k : Nat} (h : Sure t now live k) (sub : ∀ o ∈ live, o ∈ more) (up : ¬later.Lt now) : Sure t later more k :=
  h.imp (·.more sub) fun h y ly py u at_ since => h y ly py u at_ fun lt => since (by
    rcases Due.lt_total (a := now) (b := later) with e | e | e
    · exact Due.lt_trans lt e
    · exact e ▸ lt
    · exact (up e).elim)

theorem Named.sure {now : Due} {live : List Object} {k : Nat} (h : Named t now k) : Sure t now live k := .inr fun _ _ _ _ _ since => h.mono since

theorem early_sure (w : Whole t) {now : Due} {live : List Object} {d : Demand} (plain : d.upgrade = false) (h : LinkResolve.Early t d) : Sure t now live d.ref.key :=
  .inr fun _ ly py _ at_ _ => (named_iff plain).mp (h.met (w.right [] (by simp)) ly ((offers plain).mpr py) at_)

/-- Every member with the name of an open reference is the chosen one or comes behind it. -/
theorem sooner (w : Whole t) {p : Object} (mp : (p ∈ t.reg ∧ p ∉ t.start) ∨ Lazy t.units p) {d : Demand} (hd : d ∈ hard p) (late : ¬LinkResolve.Early t d) {y : Object}
    (ly : Lazy t.units y) (py : Provides d.ref.key y) : Lazy t.units (t.pick p d) ∧ Provides d.ref.key (t.pick p d) ∧
      (y = t.pick p d ∨ Ahead (some (t.place p)) (t.place (t.pick p d)) (t.place y)) := by
  have out : p ∉ t.start := by
    rcases mp with h | h
    · exact h.2
    · exact fun s => (w.right [] (by simp)).distinct.2 p s (by
        obtain ⟨u, mu, b, mb, _, mo⟩ := h
        exact List.mem_flatMap.mpr ⟨b, List.mem_flatten.mpr ⟨u, mu, mb⟩, mo⟩)
  have flat := w.plain p (mp.imp_left (·.1)) d hd
  obtain ⟨hd1, hd2⟩ := List.mem_filter.mp hd
  have weak : d.ref.weak = false := by simpa using hd2
  obtain ⟨ys, all, mem⟩ : ∃ ys, (∀ y ∈ ys, Lazy t.units y) ∧ p ∈ t.reg ++ ys := by
    rcases mp with h | h
    · exact ⟨[], by simp, by simp [h.1]⟩
    · exact ⟨[p], by simpa using h, by simp⟩
  obtain ⟨a, b, c⟩ := (w.right ys all).sooner p mem d hd1 weak late y ly ((offers flat).mpr py)
  exact ⟨a, (offers flat).mp b, c.imp_right fun h => (h.resolve_left fun h => out h.1).2⟩

/-- The provider that Bald and GNU ld choose for an open reference is the first that the scan reaches. -/
theorem picked (w : Whole t) {p : Object} (mp : (p ∈ t.reg ∧ p ∉ t.start) ∨ Lazy t.units p) {d : Demand} (hd : d ∈ hard p) (late : ¬LinkResolve.Early t d) {now : Due}
    (at_ : now.At (t.size (t.place p).unit) (t.place p)) {x : Place} (gx : Gives t d.ref.key x) (near : now.unit ≤ x.unit) :
    Lazy t.units (t.pick p d) ∧ Provides d.ref.key (t.pick p d) ∧ (t.place p).unit ≤ (t.place (t.pick p d)).unit ∧
      First t.size (Gives t) d.ref.key now (now.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d))) := by
  obtain ⟨y, ly, py, rfl⟩ := gx
  obtain ⟨a, b, c⟩ := sooner w mp hd late ly py
  refine ⟨a, b, ?_, first_next at_ (fun z ⟨y, ly, _, e⟩ => e ▸ w.small y (.inr ly)) ⟨_, a, b, rfl⟩ fun z ⟨y, ly, py, e⟩ => ?_⟩
  · rcases c with c | c
    · rw [← c, ← at_.1]; exact near
    · have u := at_.1
      simp only [Ahead, Sooner, Place.group, Place.Lt, Place.Turn] at c
      split at c
      · omega
      · split at c <;> split at c <;> (try split at c) <;> (try split at c) <;> omega
  · subst e
    exact (sooner w mp hd late ly py).2.2.imp_left fun h => by rw [h]

/-- What a file that is read at `now` adds to the notes: a strong reference for each that is open and doesn't have its first turn in a first pass,
and a definition only for a name that it has. -/
structure Notes_ (t : Table) (now : Due) (live : List Object) (p : Object) (es : List (Nat × Event)) : Prop where
  defines : ∀ k, (k, Event.define) ∈ es → Provides k p
  asks : ∀ d ∈ hard p, (∃ y, Provides d.ref.key y) → (d.ref.key, Event.strong) ∈ es ∨ Sure t now live d.ref.key ∨
    pass t.size (now.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d))) = 0
  strong : ∀ k, (k, Event.strong) ∈ es → (∃ d ∈ hard p, d.ref.key = k) ∨ Provides k p

/-- The references that wait. Those of a named file count as read once the file is. -/
def Waits (t : Table) (read : Object → Prop) (its : List Item) (w : GroupTrack.Wait) : Prop :=
  ∃ e ∈ its, w.key = e.wait.demand.ref.key ∧ w.due = e.due ∧ (w.read ↔ (e.wait.user ∈ t.reg → read e.wait.user))

/-- The notes are right for these loaded files, of which the named ones that `read` names were read, up to `now`. -/
structure Good (t : Table) (read : Object → Prop) (now : Due) (live : List Object) (its : List Item) (s : Notes) : Prop where
  inv : Inv t.size (Gives t) (Sure t now live) now (Waits t read its) s
  kept : ∀ o ∈ t.reg, o ∈ live
  begun : ∀ o ∈ t.start, read o
  late : ∀ p ∈ t.reg, ¬read p → ¬(t.place p).time.Lt now ∧ ∀ d ∈ hard p, ¬Got t live d.ref.key → ¬LinkResolve.Early t d →
    ¬LinkResolve.Met t (t.seed p d) t.reg d → (∃ x, Gives t d.ref.key x) →
    (t.place p).unit ≤ (t.place (t.pick p d)).unit → ⟨⟨p, d, t.pick p d⟩, t.seed p d⟩ ∈ its
  after : ∀ e ∈ its, ¬e.due.Lt now
  named : ∀ e ∈ its, e.wait.user ∈ t.reg → e.wait.user ∉ t.start → e.wait.demand ∈ hard e.wait.user ∧ e.due = t.seed e.wait.user e.wait.demand ∧
    Lazy t.units (t.pick e.wait.user e.wait.demand) ∧ Provides e.wait.demand.ref.key (t.pick e.wait.user e.wait.demand) ∧ (t.place e.wait.user).unit ≤ (t.place (t.pick e.wait.user e.wait.demand)).unit

variable {read : Object → Prop} {now : Due} {live : List Object} {its : List Item} {s : Notes}

/-- **The pass of the first reference is made**, if its file was read and no loaded file has its name. -/
theorem Good.made (g : Good t read now live its s) {e : Item} (me : e ∈ its) (first : ∀ f ∈ its, ¬f.due.Lt e.due) (seen : e.wait.user ∈ t.reg → read e.wait.user)
    (open_ : ¬Sure t now live e.wait.demand.ref.key) : s.Made t.size e.due :=
  g.inv.made (x := ⟨e.wait.demand.ref.key, e.due, True⟩) ⟨e, me, rfl, rfl, by simp only [true_iff]; exact seen⟩ trivial
    (fun _ ⟨f, mf, _, h, _⟩ => by rw [h]; exact first f mf) open_

theorem Good.same (g : Good t read now live its s) {read' : Object → Prop} (e : ∀ o, o ∈ t.reg ∨ o ∈ t.start → (read o ↔ read' o)) : Good t read' now live its s where
  inv := g.inv.read (fun y ⟨f, mf, a, b, _⟩ => ⟨⟨y.key, y.due, f.wait.user ∈ t.reg → read' f.wait.user⟩, ⟨f, mf, a, b, .rfl⟩, rfl, rfl⟩)
    fun y ⟨f, mf, a, b, c⟩ r => .inl ⟨⟨y.key, y.due, f.wait.user ∈ t.reg → read f.wait.user⟩, ⟨f, mf, a, b, .rfl⟩, fun u => (e _ (.inl u)).mpr (c.mp r u), rfl, rfl⟩
  kept := g.kept
  begun o h := (e o (.inr h)).mp (g.begun o h)
  late p mp r := g.late p mp fun h => r ((e p (.inl mp)).mp h)
  after := g.after
  named := g.named

/-- Time goes on, and references are dropped whose name a loaded member has. -/
theorem Good.fewer (g : Good t read now live its s) {now' : Due} {its' : List Item} (sub : ∀ e ∈ its', e ∈ its) (lost : ∀ e ∈ its, e ∈ its' ∨ Got t live e.wait.demand.ref.key)
    (later : ¬now'.Lt now) (late : ∀ p ∈ t.reg, ¬read p → ¬(t.place p).time.Lt now') (after : ∀ e ∈ its', ¬e.due.Lt now') : Good t read now' live its' s where
  inv := g.inv.on (fun _ h => h.on (fun _ h => h) later) later (fun w ⟨e, me, a, b, c⟩ => (lost e me).symm.imp (fun h => by rw [a]; exact .inl h) fun m => ⟨e, m, a, b, c⟩)
    fun w ⟨e, me, rest⟩ _ => ⟨e, sub e me, rest⟩
  kept := g.kept
  begun := g.begun
  late p mp r := ⟨late p mp r, fun d hd o l n x u => (lost _ ((g.late p mp r).2 d hd o l n x u)).resolve_right o⟩
  after := after
  named e me := g.named e (sub e me)

theorem time_at (w : Whole t) {p : Object} (mp : p ∈ t.reg) (out : p ∉ t.start) : (t.place p).time.At (t.size (t.place p).unit) (t.place p) ∧ pass t.size (t.place p).time = 0 := by
  have small := w.small p (.inl ⟨mp, out⟩)
  exact ⟨⟨rfl, Nat.mod_eq_of_lt small, rfl⟩, Nat.div_eq_of_lt small⟩

/-- A named file is read. -/
theorem Good.file (w : Whole t) (g : Good t read now live its s) {p : Object} (mp : p ∈ t.reg) (unread : ¬read p) {es : List (Nat × Event)} (notes : Notes_ t (t.place p).time live p es)
    (order : ∀ q ∈ t.reg, ¬read q → ¬(t.place q).time.Lt (t.place p).time) (after : ∀ e ∈ its, ¬e.due.Lt (t.place p).time) :
    Good t (fun o => read o ∨ o = p) (t.place p).time live its (es.foldl (Notes.event t.size (t.place p).time) s) := by
  have out : p ∉ t.start := fun h => unread (g.begun p h)
  obtain ⟨at_, zero⟩ := time_at w mp out
  have up := (g.late p mp unread).1
  -- No later look at a member comes before the file is read.
  have here {y} (ly : Lazy t.units y) {u : Due} (look : u.At (t.size (t.place y).unit) (t.place y)) (since : ¬u.Lt (t.place p).time) : LinkResolve.Here t u p := by
    have differ := LinkResolve.apart (w.right [] (by simp)) mp out ly
    obtain ⟨h1, h2, _⟩ := look
    have low := Nat.mod_le u.visit (t.size (t.place y).unit)
    by_cases same : (t.place p).unit = (t.place y).unit
    · have := differ same
      have mine := at_.2.1
      refine .inr (.inr ⟨by omega, ?_⟩)
      unfold Due.Lt Place.time at since
      dsimp only at since
      by_cases e : u.visit = (t.place p).shelf
      · rw [e, ← same] at h2
        exact absurd (mine.symm.trans h2) this
      · omega
    · unfold Due.Lt Place.time at since
      dsimp only at since
      exact .inr (.inl (by omega))
  have own {k} (h : Provides k p) : Sure t (t.place p).time live k := .inr fun y ly _ u look since => ⟨p, mp, here ly look since, h⟩
  have seed d : t.seed p d = (t.place p).time.next (t.size (t.place (t.pick p d)).unit) (t.place (t.pick p d)) := by unfold Table.seed; exact ite_eq_right out
  have moved : Inv t.size (Gives t) (Sure t (t.place p).time live) (t.place p).time (Waits t read its) s := g.inv.on (fun _ h => h.on (fun _ h => h) up) up (fun _ h => .inr h) fun _ h _ => h
  obtain ⟨i, _, _, noted⟩ := moved.file es (.inl zero) (fun k m => own (notes.defines k m)) fun k m o ⟨x, gx, near⟩ => by
    rcases notes.strong k m with ⟨d, hd, rfl⟩ | h
    swap
    · exact (o (own h)).elim
    have flat := w.plain p (.inl mp) d hd
    have late : ¬LinkResolve.Early t d := fun h => o (early_sure w flat h)
    obtain ⟨a, b, c, first⟩ := picked w (.inl ⟨mp, out⟩) hd late at_ gx near
    have unnamed : ¬LinkResolve.Met t (t.seed p d) t.reg d := fun h => o (.inr fun y ly py u look since => ((named_iff flat).mp h).mono (by
      rw [seed]
      refine first _ u ⟨y, ly, py, rfl⟩ ?_ look
      rcases Due.lt_total (a := u) (b := (t.place p).time) with e | e | e
      · exact (since e).elim
      · have := LinkResolve.apart (w.right [] (by simp)) mp out ly
        rw [e] at look
        exact (this look.1 (by rw [← look.2.1, ← look.1]; exact at_.2.1.symm)).elim
      · exact e))
    exact ⟨⟨d.ref.key, t.seed p d, _⟩, t.place (t.pick p d), ⟨_, (g.late p mp unread).2 d hd (fun h => o (.inl h)) late unnamed ⟨x, gx⟩ c, rfl, rfl, .rfl⟩, rfl, seed d, w.small _ (.inr a), by rw [seed]; exact first⟩
  refine ⟨?_, g.kept, fun o h => .inl (g.begun o h), fun q mq r => ⟨order q mq fun h => r (.inl h), (g.late q mq fun h => r (.inl h)).2⟩, after, g.named⟩
  refine i.read (fun y ⟨e, me, a, b, _⟩ => ⟨⟨y.key, y.due, e.wait.user ∈ t.reg → read e.wait.user ∨ e.wait.user = p⟩, ⟨e, me, a, b, .rfl⟩, rfl, rfl⟩) fun y ⟨e, me, a, b, c⟩ r => ?_
  by_cases old : e.wait.user ∈ t.reg → read e.wait.user
  · exact .inl ⟨⟨y.key, y.due, e.wait.user ∈ t.reg → read e.wait.user⟩, ⟨e, me, a, b, .rfl⟩, old, rfl, rfl⟩
  · have mine : e.wait.user ∈ t.reg ∧ ¬read e.wait.user := Classical.not_imp.mp old
    have same : e.wait.user = p := ((c.mp r) mine.1).resolve_left mine.2
    obtain ⟨hd, due_, lazy_, gives_, up⟩ := g.named e me mine.1 (by rw [same]; exact out)
    rw [same] at hd due_ lazy_ gives_ up
    have inside := w.small _ (.inr lazy_)
    have later : (t.place p).time.unit ≤ (t.place (t.pick p e.wait.demand)).unit := up
    have rest : Gives t y.key (t.place (t.pick p e.wait.demand)) ∧ y.due.At (t.size (t.place (t.pick p e.wait.demand)).unit) (t.place (t.pick p e.wait.demand)) ∧
        (t.place p).time.Lt y.due :=
      ⟨⟨_, lazy_, by rw [a]; exact gives_, rfl⟩, by rw [b, due_, seed]; exact ⟨(Due.next_at inside later).1, next_later inside later⟩⟩
    rcases notes.asks _ hd ⟨_, gives_⟩ with m | m | m
    · exact .inr (.inl ⟨by rw [a]; exact noted _ m, _, rest⟩)
    · exact .inr (.inl ⟨by rw [a]; exact .inl m, _, rest⟩)
    · exact .inr (.inr (by rw [b, due_, seed]; exact m))

/-- Named files are read, in the order of the command. -/
def reads (t : Table) (s : Notes) (ps : List (Object × List (Nat × Event))) : Notes := ps.foldl (fun s p => p.2.foldl (Notes.event t.size (t.place p.1).time) s) s

theorem Good.files (w : Whole t) (ps : List (Object × List (Nat × Event))) : ∀ {read : Object → Prop} {now : Due} {s : Notes}, Good t read now live its s →
    (∀ p ∈ ps, p.1 ∈ t.reg ∧ Notes_ t (t.place p.1).time live p.1 p.2 ∧ ∀ e ∈ its, ¬e.due.Lt (t.place p.1).time) →
    ps.Pairwise (fun p q => p.1 ≠ q.1 ∧ ¬(t.place q.1).time.Lt (t.place p.1).time) → (∀ p ∈ ps, ¬read p.1) →
    (∀ p ∈ ps, ∀ q ∈ t.reg, ¬read q → (∀ p' ∈ ps, p'.1 ≠ q) → ¬(t.place q).time.Lt (t.place p.1).time) →
    ∃ now', Good t (fun o => read o ∨ ∃ p ∈ ps, p.1 = o) now' live its (reads t s ps) ∧ (now' = now ∨ ∃ p ∈ ps, now' = (t.place p.1).time) := by
  induction ps with
  | nil => intro read now s g _ _ _ _; exact ⟨now, by simpa [reads] using g, .inl rfl⟩
  | cons p ps ih =>
    intro read now s g all order new last
    obtain ⟨ap, aps⟩ := List.forall_mem_cons.mp all
    obtain ⟨op, ops⟩ := List.pairwise_cons.mp order
    have one := g.file w ap.1 (new p (by simp)) ap.2.1 (fun q mq r => by
      by_cases there : ∃ p' ∈ p :: ps, p'.1 = q
      · obtain ⟨p', mp', rfl⟩ := there
        rcases List.mem_cons.mp mp' with rfl | mp'
        · exact Due.lt_irrefl _
        · exact (op p' mp').2
      · exact last p (by simp) q mq r fun p' mp' e => there ⟨p', mp', e⟩) ap.2.2
    obtain ⟨now', g', which⟩ := ih one aps ops (fun q mq h => h.elim (new q (by simp [mq])) fun e => (op q mq).1 e.symm) fun q mq o mo r far =>
      last q (by simp [mq]) o mo (fun h => r (.inl h)) fun p' mp' => (List.mem_cons.mp mp').elim (fun e h => r (.inr (by rw [← h, e]))) (far p')
    refine ⟨now', ?_, .inr ?_⟩
    · have same : (fun o => (read o ∨ o = p.1) ∨ ∃ q ∈ ps, q.1 = o) = fun o => read o ∨ ∃ q ∈ p :: ps, q.1 = o := by
        funext o; simp only [List.mem_cons, exists_eq_or_imp, or_assoc, eq_comm (a := o)]
      rw [← same]; exact g'
    · rcases which with h | ⟨q, mq, h⟩
      · exact ⟨p, by simp, h⟩
      · exact ⟨q, by simp [mq], h⟩

/-- What a member adds to the queue when it is loaded at `now`. -/
theorem then_queued {live : List Object} {o : Object} : ∀ {ds : List Demand} {more : List Item}, ThenAll t live now o ds more →
    (∀ e ∈ more, e.wait.user = o ∧ e.wait.demand ∈ ds ∧ ¬LinkResolve.Early t e.wait.demand ∧ (∃ y, Lazy t.units y ∧ Offers .gnu e.wait.demand y) ∧
      (t.place o).unit ≤ (t.place (t.pick o e.wait.demand)).unit ∧ e.due = now.next (t.size (t.place (t.pick o e.wait.demand)).unit) (t.place (t.pick o e.wait.demand))) ∧
      ∀ d ∈ ds, ¬LinkResolve.Met t now live d → ¬LinkResolve.Early t d →
        ¬LinkResolve.Met t (now.next (t.size (t.place (t.pick o d)).unit) (t.place (t.pick o d))) t.reg d → (∃ y, Lazy t.units y ∧ Offers .gnu d y) →
        (t.place o).unit ≤ (t.place (t.pick o d)).unit → ⟨⟨o, d, t.pick o d⟩, now.next (t.size (t.place (t.pick o d)).unit) (t.place (t.pick o d))⟩ ∈ more := by
  intro ds more h
  induction h with
  | nil => simp
  | @cons d ds ws more one _ ih =>
    refine ⟨fun e me => ?_, fun d' md open_ late unnamed some_ up => ?_⟩
    · rcases List.mem_append.mp me with me | me
      · cases one with
        | absent _ | defined _ | early _ | passed _ | hidden _ _ => cases me
        | queued _ late b c => cases List.mem_singleton.mp me; exact ⟨rfl, by simp, late, b, c, rfl⟩
      · obtain ⟨a, b, c⟩ := ih.1 e me; exact ⟨a, List.mem_cons_of_mem _ b, c⟩
    · rcases List.mem_cons.mp md with rfl | md
      · refine List.mem_append_left _ ?_
        cases one with
        | absent h => obtain ⟨y, ly, off⟩ := some_; exact (h y ly off).elim
        | defined h => exact (open_ h).elim
        | early h => exact (late h).elim
        | passed h => omega
        | hidden _ h => exact (unnamed h).elim
        | queued _ _ _ _ => simp
      · exact List.mem_append_right _ (ih.2 d' md open_ late unnamed some_ up)

/-- **The notes stay right when member `o` is loaded** in a pass that is made, and its open references wait. -/
theorem Good.load (w : Whole t) (g : Good t read now live its s) {o : Object} (lazy_ : Lazy t.units o) (at_ : now.At (t.size (t.place o).unit) (t.place o)) (made : s.Made t.size now)
    {es : List (Nat × Event)} (notes : Notes_ t now (live ++ [o]) o es) {idle new more : List Item} (then_ : ThenAll t (live ++ [o]) now o (hard o) more) (perm : more.Perm (idle ++ new))
    (loaded : ∀ e ∈ idle, e.wait.provider ∈ live ++ [o]) :
    Good t read now (live ++ [o]) (new ++ its) (es.foldl (Notes.event t.size now) s) := by
  obtain ⟨mine, queued⟩ := then_queued then_
  have wide_ (y) (h : y ∈ live) : y ∈ live ++ [o] := List.mem_append_left _ h
  have here : o ∈ live ++ [o] := by simp
  have own_ {k} (h : Provides k o) : Got t (live ++ [o]) k := ⟨o, here, w.apart o lazy_, h⟩
  have own e (me : e ∈ new) := mine e (perm.symm.subset (List.mem_append_right _ me))
  have after e (me : e ∈ new) : ¬e.due.Lt now := by
    obtain ⟨_, hd, late, ⟨y0, ly, off⟩, up, due_⟩ := own e me
    have flat := w.plain o (.inr lazy_) _ hd
    obtain ⟨p1, _⟩ := sooner w (.inr lazy_) hd late ly ((offers flat).mp off)
    rw [due_]
    exact (Due.next_at (w.small _ (.inr p1)) (by rw [at_.1]; exact up)).2
  let ws : GroupTrack.Wait → Prop := fun w => Waits t read its w ∨ ∃ e ∈ new, w = ⟨e.wait.demand.ref.key, e.due, False⟩
  have moved : Inv t.size (Gives t) (Sure t now (live ++ [o])) now ws s := g.inv.on (fun _ h => h.on wide_ (Due.lt_irrefl _)) (Due.lt_irrefl _) (fun _ h => .inr (.inl h)) fun y h r => by
    rcases h with h | ⟨e, _, rfl⟩
    · exact h
    · exact r.elim
  obtain ⟨i, _, _, noted⟩ := moved.file es made (fun k m => .inl (own_ (notes.defines k m))) fun k m op ⟨x, gx, near⟩ => by
    rcases notes.strong k m with ⟨d, hd, rfl⟩ | h
    swap
    · exact (op (.inl (own_ h))).elim
    have flat := w.plain o (.inr lazy_) d hd
    have late : ¬LinkResolve.Early t d := fun h => op (early_sure w flat h)
    obtain ⟨a, b, c, first⟩ := picked w (.inr lazy_) hd late at_ gx near
    have unnamed : ¬LinkResolve.Met t (now.next (t.size (t.place (t.pick o d)).unit) (t.place (t.pick o d))) t.reg d := fun h => by
      have none_ : ¬Provides d.ref.key o := fun h => op (.inl (own_ h))
      refine op (.inr fun y ly py u look since => ((named_iff flat).mp h).mono (first _ u ⟨y, ly, py, rfl⟩ ?_ look))
      rcases Due.lt_total (a := u) (b := now) with e | e | e
      · exact (since e).elim
      · subst e
        have same : t.place y = t.place o := by
          obtain ⟨u1, u2, u3⟩ := look
          obtain ⟨v1, v2, v3⟩ := at_
          rw [← u1] at u2; rw [← v1] at v2
          have h1 := u1.symm.trans v1
          have h2 := u2.symm.trans v2
          have h3 := u3.symm.trans v3
          generalize t.place y = a at *
          generalize t.place o = b at *
          cases a; cases b; simp_all
        rw [LinkResolve.same_place (w.right [] (by simp)) ly lazy_ same] at py
        exact (none_ py).elim
      · exact e
    have there := queued d hd (fun h => op ((met_or h).elim .inl Named.sure)) late unnamed ⟨_, a, (offers flat).mpr b⟩ c
    rcases List.mem_append.mp (perm.subset there) with h | h
    · exact (op (.inl ⟨_, loaded _ h, w.apart _ a, b⟩)).elim
    · exact ⟨_, _, .inr ⟨_, h, rfl⟩, rfl, rfl, w.small _ (.inr a), first⟩
  refine ⟨?_, fun p mp => List.mem_append_left _ (g.kept p mp), g.begun, fun p mp r => ⟨(g.late p mp r).1, fun d hd op l n x u => List.mem_append_right _ ((g.late p mp r).2 d hd (fun h => op (h.more wide_)) l n x u)⟩,
    fun e me => (List.mem_append.mp me).elim (after e) (g.after e), fun e me u out => ?_⟩
  · refine i.read (fun y h => ?_) fun y ⟨e, me, a, b, c⟩ r => ?_
    · rcases h with ⟨e, me, a, b, c⟩ | ⟨e, me, rfl⟩
      · exact ⟨y, ⟨e, List.mem_append_right _ me, a, b, c⟩, rfl, rfl⟩
      · exact ⟨⟨_, _, _⟩, ⟨e, List.mem_append_left _ me, rfl, rfl, .rfl⟩, rfl, rfl⟩
    · rcases List.mem_append.mp me with me | me
      swap
      · exact .inl ⟨y, .inl ⟨e, me, a, b, c⟩, r, rfl, rfl⟩
      obtain ⟨_, hd, late, ⟨y0, ly, off⟩, up, due_⟩ := own e me
      have flat := w.plain o (.inr lazy_) _ hd
      obtain ⟨p1, p2, _⟩ := sooner w (.inr lazy_) hd late ly ((offers flat).mp off)
      have inside := w.small _ (.inr p1)
      rw [← at_.1] at up
      have rest : Gives t y.key (t.place (t.pick o e.wait.demand)) ∧ y.due.At (t.size (t.place (t.pick o e.wait.demand)).unit) (t.place (t.pick o e.wait.demand)) ∧ now.Lt y.due :=
        ⟨⟨_, p1, by rw [a]; exact p2, rfl⟩, by rw [b, due_]; exact ⟨(Due.next_at inside up).1, next_later inside up⟩⟩
      rcases notes.asks _ hd ⟨_, p2⟩ with m | m | m
      · exact .inr (.inl ⟨by rw [a]; exact noted _ m, _, rest⟩)
      · exact .inr (.inl ⟨by rw [a]; exact .inl m, _, rest⟩)
      · exact .inr (.inr (by rw [b, due_]; exact m))
  · rcases List.mem_append.mp me with me | me
    · rw [(own e me).1] at u; exact (w.apart o lazy_ u).elim
    · exact g.named e me u out
#print axioms Good.files
#print axioms Good.load
end GroupScan
