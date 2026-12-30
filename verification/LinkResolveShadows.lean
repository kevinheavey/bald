import LinkResolveReplay

/-! Shared definitions in the GNU scan, for ordinary non-local references.
The two consumers are different. The replay underlying GroupTells.tracked_loads
starts with all retained named files. LinkResolve.look starts with just those
already read. A definition in the former is insufficient to skip a probe in
the latter. We check the position of every offering archive, including twins.

This is a model of the Rust branches by inspection. Retention, correspondence
of interned keys and places, and the visit of each loaded source are inputs.
The corresponding Rust sites under crates/bald-resolve-extract-* are
seed-inputs/src/lib.rs (shared Weak versus shadows and codegen_shadows),
seeds/src/activation.rs (apply_input), shadows/src/lib.rs (activate,
grouped and read_first), members/src/lib.rs (clearing the resolved slot)
and symbols/src/lib.rs (the group_shadow check before from_member).

In the replay (LinkResolveReplay) a named file counts once it is read. The
scan proof in verification/aeneas follows it (ScanLate): the rows of a member
may lack references that a named file hides, and group_shadows may have
entries. That Bald leaves out just those is an assumption there. Cell.raise covers the ordinary positive-byte invariant
across a write. served_at dates that invariant for a single visit. look_eq
compares a filtered sweep with the unfiltered reference. hidden and grouped
say that the replay leaves out the rows that Bald omits. -/
namespace LinkResolve.Shadows

/-- A seed for one interned name. An ordinary early library writes the shared
byte. A late one goes straight into first. A conditional seed waits for
Activation.update, which publishes it at read or after the group. -/
inductive Publication where
  | byte
  | first
  | pending
  | retained
  | afterGroup (boundary : Nat)
  deriving DecidableEq

structure Seed where
  file : Object
  state : Publication

def seed (conditional : Bool) (input provider : Nat) : Publication :=
  if conditional then .pending else if input < provider then .byte else .first

def activate (input boundary : Nat) (atRead : Bool) (s : Seed) : Seed :=
  if s.file.fileSlot == some input && s.state == .pending then
    { s with state := if atRead then .first else .afterGroup boundary }
  else s

/-- DsoShadows.activate takes the minimum input, even if demand exposed
the libraries in reverse order. Input slots are assumed present. The regular-only map is separate. -/
def first (ss : List Seed) : Option Object :=
  ss.foldr (fun s old =>
    if s.state != .first then old else
      match old with
      | none => some s.file
      | some o => if s.file.fileSlot.getD 0 < o.fileSlot.getD 0 then some s.file else old) none

theorem first_spec {ss : List Seed} {g : Object} (h : first ss = some g) :
    (∃ s ∈ ss, s.state = .first ∧ s.file = g) ∧
    ∀ s ∈ ss, s.state = .first → g.fileSlot.getD 0 ≤ s.file.fileSlot.getD 0 := by
  have aux (l : List Seed) :
      match first l with
      | none => ∀ s ∈ l, s.state ≠ .first
      | some o => (∃ s ∈ l, s.state = .first ∧ s.file = o) ∧
        ∀ s ∈ l, s.state = .first → o.fileSlot.getD 0 ≤ s.file.fileSlot.getD 0 := by
    induction l with
    | nil => simp [first]
    | cons a l ih =>
      unfold first at *
      simp only [List.foldr_cons]
      cases e : List.foldr _ _ l <;> rw [e] at ih <;>
        by_cases ha : a.state = .first <;> simp [ha] at *
      · exact fun s m hs => (ih s m hs).elim
      · exact ih
      · rename_i o
        by_cases lt : a.file.fileSlot.getD 0 < o.fileSlot.getD 0 <;> simp only [lt, ↓reduceIte]
        · exact ⟨.inl trivial,Nat.le_refl _,fun s m hs => Nat.le_trans (Nat.le_of_lt lt) (ih.2 s m hs)⟩
        · exact ⟨.inr ih.1,Nat.le_of_not_lt lt,ih.2⟩
      · exact ih
  have result := aux ss
  rwa [h] at result

/-- Retained exports that are absent from the physical byte pair.
An after-group entry counts here only in the all-named-files view. -/
def side (s : Seed) : Bool :=
  match s.state with
  | .first | .retained | .afterGroup _ => true
  | _ => false

/-- Final retention is distinct from activation. In extract/src/engine.rs
an extraction can finish without another selection, so even a retained
DSO can still have only codegen_shadows in the last scan. Reconcile
those exports with the named files *after* modeling the scan's updates. -/
def retain (kept : Object → Bool) (s : Seed) : Seed :=
  if kept s.file && s.state == .pending then { s with state := .retained } else s

theorem retain_first (kept : Object → Bool) (ss : List Seed) :
    first (ss.map (retain kept)) = first ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    unfold first at *
    rw [List.map_cons,List.foldr_cons,List.foldr_cons,ih]
    by_cases h : kept s.file && s.state == .pending
    · obtain ⟨yes,st⟩ := Bool.and_eq_true_iff.mp h
      simp [retain,yes,beq_iff_eq.mp st]
    · simp [retain,h]

theorem retain_side (kept : Object → Bool) (s : Seed) :
    side (retain kept s) ↔ side s ∨ (kept s.file ∧ s.state = .pending) := by
  unfold retain
  split
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [side,h]
  · rename_i h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    simp [h]

#print axioms retain_first
#print axioms retain_side

theorem activation (ss : List Seed) (i b : Nat) (read : Bool) (g : Object) :
    (∃ s ∈ ss.map (activate i b read), side s ∧ s.file = g) ↔
    ∃ s ∈ ss, s.file = g ∧ (side s ∨ (s.file.fileSlot = some i ∧ s.state = .pending)) := by
  rw [show (∃ s ∈ ss.map (activate i b read), side s ∧ s.file = g) ↔
      ∃ s ∈ ss, side (activate i b read s) ∧ (activate i b read s).file = g by
    constructor
    · rintro ⟨s,m,h⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
      exact ⟨a,ha,h⟩
    · rintro ⟨a,m,h⟩
      exact ⟨_,List.mem_map_of_mem m,h⟩]
  apply exists_congr
  intro s
  apply and_congr_right
  intro _
  unfold activate
  split
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    cases read <;> simp [side,yes]
  · rename_i no
    simp only [Bool.and_eq_true,beq_iff_eq] at no
    simp [no,and_comm]

/-- The positivity part of SeedNeeds.Records needed for ordinary demands.
The physical pair accounts for the byte-backed files. The partition is
per key, so a DSO need not have the same representation for every export. -/
structure Cell (live : List Object) (k regular shared : Nat) (ss : List Seed) : Prop where
  hardware : 0 < max regular shared ↔
    ∃ o ∈ live, Provides k o ∧ ¬∃ s ∈ ss, side s ∧ s.file = o
  exports : ∀ s ∈ ss, side s → s.file ∈ live ∧ Provides k s.file

/-- Member loads only raise the regular byte. Keep the partition across
that write, including when it is the first physical definition of a
previously shadow-only name. The loaded member is not a library. -/
theorem Cell.raise {live : List Object} {k r b level : Nat} {ss : List Seed}
    (c : Cell live k r b ss) {o : Object} (fresh : o ∉ live)
    (writes : 0 < level ↔ Provides k o) :
    Cell (live ++ [o]) k (max r level) b ss := by
  constructor
  · constructor
    · intro pos
      by_cases old : 0 < max r b
      · obtain ⟨p,m,has,out⟩ := c.hardware.mp old
        exact ⟨p,List.mem_append_left _ m,has,out⟩
      refine ⟨o,by simp,writes.mp (by omega),?_⟩
      rintro ⟨s,m,yes,rfl⟩
      exact fresh (c.exports s m yes).1
    · rintro ⟨p,m,has,out⟩
      rcases List.mem_append.mp m with old | new
      · have := c.hardware.mpr ⟨p,old,has,out⟩
        omega
      cases List.mem_singleton.mp new
      have := writes.mpr has
      omega
  · intro s m yes
    obtain ⟨mem,has⟩ := c.exports s m yes
    exact ⟨List.mem_append_left _ mem,has⟩

#print axioms Cell.raise

theorem served {live : List Object} {d : Demand} {r b : Nat} {ss : List Seed}
    (c : Cell live d.ref.key r b ss) (plain : d.upgrade = false) :
    Served live d ↔ 0 < max r b ∨ ss.any side := by
  constructor
  · rintro ⟨o,m,x,row,key,_⟩
    by_cases h : ∃ s ∈ ss, side s ∧ s.file = o
    · obtain ⟨s,hs,yes,_⟩ := h
      exact .inr (List.any_eq_true.mpr ⟨s,hs,yes⟩)
    exact .inl (c.hardware.mpr ⟨o,m,⟨x,row,key⟩,h⟩)
  · rintro (pos | shadows)
    · obtain ⟨o,m,⟨x,row,key⟩,_⟩ := c.hardware.mp pos
      exact ⟨o,m,x,row,key,.inl plain⟩
    obtain ⟨s,hs,yes⟩ := List.any_eq_true.mp shadows
    obtain ⟨m,x,row,key⟩ := c.exports s hs yes
    exact ⟨_,m,x,row,key,.inl plain⟩

/-- DsoShadows::read_first in shelf coordinates. Distinct named files
and archives have distinct shelves within a unit. -/
def readFirst (g p y : Place) : Prop :=
  g.Lt p ∨ y.unit < p.unit ∨ Sooner (some p) g y

/-- Chosen::group_shadowed, in order, shared lane. A recorded group
definer ahead of the source has already been visited on a later pass.
The local lane must use a regular definition instead. -/
def groupShadow (g p : Place) (visit : Due) : Prop :=
  p.Lt g ∧ p.group g = 0 ∧ g.time.Lt visit

/-- A shelf visit. 'again' means at least one full pass has completed. -/
structure Cursor where
  unit : Nat
  shelf : Nat
  again : Bool

def Cursor.seen (v : Cursor) (g : Place) : Prop :=
  g.unit < v.unit ∨ (g.unit = v.unit ∧ (v.again ∨ g.shelf < v.shelf))

def Cursor.loaded (v : Cursor) (p : Place) : Prop :=
  p.unit < v.unit ∨ (p.unit = v.unit ∧ (v.again ∨ p.shelf ≤ v.shelf))

theorem read_before {v : Cursor} {p g y : Place}
    (source : v.loaded p) (unit : y.unit = v.unit) (shelf : y.shelf = v.shelf)
    (apart : g.unit = y.unit → g.shelf ≠ y.shelf) (h : readFirst g p y) :
    v.seen g := by
  unfold Cursor.loaded at source
  unfold Cursor.seen
  by_cases again : v.again = true <;> simp [again] at *
  all_goals simp only [readFirst,Sooner,Place.group,Place.Lt] at h
  all_goals split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

/-- A suppressed entry must have a retained export. A proposal in
DsoShadows.needed alone is insufficient. A group decision is dated at
the extraction of the source, before the current probe. -/
structure Cut (place : Object → Place) (seeds : Nat → List Seed)
    (v : Cursor) (drop : Demand → Bool) (pool : List Object) : Prop where
  reason : ∀ d, drop d → d.upgrade = false ∧ ∃ g, first (seeds d.ref.key) = some g ∧
    ∀ y ∈ pool, Offers .gnu d y →
      readFirst (place g) (place d.owner) (place y) ∨
      ∃ visit, groupShadow (place g) (place d.owner) visit ∧
        visit.unit = v.unit ∧ (v.again ∨ visit.visit ≤ v.shelf)
  distinct : ∀ k g, first (seeds k) = some g → (place g).unit = v.unit → (place g).shelf ≠ v.shelf

structure Visit (place : Object → Place) (seeds : Nat → List Seed)
    (v : Cursor) (live pool : List Object) : Prop where
  sources : ∀ p ∈ live, v.loaded (place p)
  here : ∀ y ∈ pool, (place y).unit = v.unit ∧ (place y).shelf = v.shelf
  named : ∀ k s, s ∈ seeds k → s.state = .first → Provides k s.file ∧ (v.seen (place s.file) → s.file ∈ live)

variable {place : Object → Place} {seeds : Nat → List Seed} {v : Cursor}
  {drop : Demand → Bool} {live pool : List Object}

/-- The reference has read only a prefix of the named files. As in
Read.open_ in LinkResolveReplay, all loaded members have been read.
Require Command.early's consequence only for byte-backed providers.
A shadow's visibility comes from the position of its retained file.
In particular, a library later than an archive must not close a demand
when that archive is reached for the first time. -/
structure Prefix (place : Object → Place) (v : Cursor) (allFiles seen : List Object)
    (k : Nat) (ss : List Seed) : Prop where
  sub : ∀ o ∈ seen, o ∈ allFiles
  physical : ∀ o ∈ allFiles, Provides k o → (¬∃ s ∈ ss, side s ∧ s.file = o) → o ∈ seen
  dated : ∀ s ∈ ss, side s → (s.file ∈ seen ↔ v.seen (place s.file))

theorem served_at {seen : List Object} {d : Demand} {r b : Nat} {ss : List Seed}
    (c : Cell live d.ref.key r b ss) (p : Prefix place v live seen d.ref.key ss)
    (plain : d.upgrade = false) :
    Served seen d ↔ 0 < max r b ∨ ∃ s ∈ ss, side s ∧ v.seen (place s.file) := by
  constructor
  · rintro ⟨o,m,x,row,key,_⟩
    by_cases h : ∃ s ∈ ss, side s ∧ s.file = o
    · obtain ⟨s,hs,yes,rfl⟩ := h
      exact .inr ⟨s,hs,yes,(p.dated s hs yes).mp m⟩
    exact .inl (c.hardware.mpr ⟨o,p.sub o m,⟨x,row,key⟩,h⟩)
  · rintro (pos | shadows)
    · obtain ⟨o,m,has,out⟩ := c.hardware.mp pos
      obtain ⟨x,row,key⟩ := has
      exact ⟨o,p.physical o m ⟨x,row,key⟩ out,x,row,key,.inl plain⟩
    obtain ⟨s,m,yes,before⟩ := shadows
    obtain ⟨x,row,key⟩ := (c.exports s m yes).2
    exact ⟨_,(p.dated s m yes).mpr before,x,row,key,.inl plain⟩

/-- A strong reference with both bytes zero can still pull an early
provider. No need to assert that every retained library precedes it.
The first conclusion uses the actual eligibility predicate of look.
The second is the single-row queue decision at this prefix, distinct
from the all-named-files state used by the old tracked_loads proof. -/
theorem early_queue {t : Table} {seen : List Object} {d : Demand} {ss : List Seed}
    (c : Cell live d.ref.key 0 0 ss) (p : Prefix t.place v live seen d.ref.key ss)
    (plain : d.upgrade = false) (hard : d.ref.weak = false)
    (later : ∀ s ∈ ss, side s → ¬v.seen (t.place s.file))
    (now : Due) (y : Object) (lazy : Lazy t.units y) (offer : Offers .gnu d y)
    (late : ¬Early t d) (picked : t.pick d.owner d = y) (forward : (t.place d.owner).unit ≤ (t.place y).unit) :
    Eligible .gnu seen (d,y) ∧ Then t seen now d.owner d
      [⟨⟨d.owner,d,y⟩,now.next (t.size (t.place y).unit) (t.place y)⟩] := by
  have open_ : ¬Served seen d := by
    intro served_
    rcases (served_at c p plain).mp served_ with pos | ⟨s,m,yes,h⟩
    · omega
    exact later s m yes h
  refine ⟨⟨hard,open_,offer⟩,?_⟩
  subst y
  exact .queued (fun ⟨o,m,_,has⟩ => open_ ⟨o,m,has⟩) late ⟨_,lazy,offer⟩ forward

#print axioms served_at
#print axioms early_queue

private theorem owner {d : Demand} (ask : d ∈ demands .gnu live) : d.owner ∈ live := by
  simp [demands] at ask
  obtain ⟨o,m,⟨r,_,rfl⟩ | ⟨x,_,e⟩⟩ := ask
  · exact m
  rw [← e.2]
  exact m

theorem kept (c : Cut place seeds v drop pool) (r : Visit place seeds v live pool)
    {d : Demand} {y : Object} (ask : d ∈ demands .gnu live) (m : y ∈ pool)
    (ok : Eligible .gnu live (d,y)) : drop d = false := by
  apply Bool.eq_false_iff.mpr
  intro skip
  obtain ⟨plain,g,h,why⟩ := c.reason d skip
  obtain ⟨s,hs,st,rfl⟩ := (first_spec h).1
  obtain ⟨⟨x,row,key⟩,read⟩ := r.named _ s hs st
  refine ok.2.1 ⟨_,read ?_,x,row,key,.inl plain⟩
  obtain ⟨u,j⟩ := r.here y m
  rcases why y m ok.2.2 with early | ⟨visit,⟨_,_,before⟩,unit,when_⟩
  · exact read_before (r.sources _ (owner ask)) u j (fun eq same => c.distinct _ _ h (eq.trans u) (same.trans j)) early
  simp only [Due.Lt,Place.time] at before
  have := c.distinct _ _ h
  unfold Cursor.seen
  by_cases again : v.again = true <;> simp [again] at *
  all_goals omega

/-- Filter the strong rows before testing them. Neither the byte pair
nor the observed loads enter the independent reference choice. -/
def pick (drop : Demand → Bool) (live pool : List Object) : Option Object :=
  (((probes .gnu live pool).filter fun q => !drop q.1).find? (eligible .gnu live)).map Prod.snd

private theorem find_same {α : Type} {xs : List α} {a b : α → Bool}
    (h : ∀ x ∈ xs, a x = b x) : xs.find? a = xs.find? b := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.find?_cons,List.find?_cons,h x (by simp),ih (fun y m => h y (by simp [m]))]

theorem pick_eq (c : Cut place seeds v drop pool) (r : Visit place seeds v live pool) :
    pick drop live pool = next .gnu live pool := by
  rw [pick,next,choose_eq,List.find?_filter]
  congr 1
  apply find_same
  intro q h
  obtain ⟨ask,m⟩ := probes_iff.mp h
  cases e : eligible .gnu live q with
  | false => simp
  | true => simp [kept c r ask m ((eligible_iff _ _ _).mp e)]

def scan (drop : Demand → Bool) : Nat → List Object → List Object → List Object
  | 0, xs, _ => xs
  | n+1, xs, ys => match pick drop xs ys with
    | none => xs
    | some o => scan drop n (xs ++ [o]) (remainder .gnu ys o)

/-- Includes newly exposed rows, wrap-around and duplicate providers. -/
theorem scan_eq (c : Cut place seeds v drop pool) (r : Visit place seeds v live pool) (n : Nat) :
    scan drop n live pool = drain .gnu n live pool := by
  induction n generalizing live pool with
  | zero => rfl
  | succ n ih =>
    rw [scan,drain,pick_eq c r]
    cases e : next .gnu live pool with
    | none => rfl
    | some o =>
      have m := ((next_iff _ _ _ _).mp e).member
      have sub : ∀ y ∈ remainder .gnu pool o, y ∈ pool :=
        fun y my => List.mem_of_mem_erase ((remainder_perm .gnu pool o).subset my)
      apply ih
      · refine ⟨?_,c.distinct⟩
        intro d hd
        obtain ⟨plain,g,h,why⟩ := c.reason d hd
        exact ⟨plain,g,h,fun y my => why y (sub y my)⟩
      · refine ⟨?_,fun y my => r.here y (sub y my),?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with old | new
          · exact r.sources p old
          cases List.mem_singleton.mp new
          obtain ⟨u,j⟩ := r.here _ m
          exact .inr ⟨u,.inr (Nat.le_of_eq j)⟩
        · intro k s hs st
          obtain ⟨has,read⟩ := r.named k s hs st
          exact ⟨has,fun h => List.mem_append_left _ (read h)⟩

open Classical in
theorem look_eq {b : Shelf} (archive : b.required = false) (pass : Bool)
    (c : Cut place seeds v drop b.rows) (r : Visit place seeds v live b.rows) :
    let rest := b.rows.filter (· ∉ live)
    scan drop rest.length live rest = look pass live b := by
  simp only [look,archive,Bool.false_eq_true,↓reduceIte,select]
  apply scan_eq (place := place) (seeds := seeds) (v := v)
  · refine ⟨?_,c.distinct⟩
    intro d hd
    obtain ⟨plain,g,h,why⟩ := c.reason d hd
    exact ⟨plain,g,h,fun y my => why y (List.mem_filter.mp my).1⟩
  exact ⟨r.sources,fun y my => r.here y (List.mem_filter.mp my).1,r.named⟩

/-- What `read_first` promises: the named file `g` is read before the turn of the provider `y`, for a member `p` that is loaded at `now`. -/
theorem readFirst_here {t : Table} {now : Due} {g p y : Object} (loaded : now.At (t.size (t.place p).unit) (t.place p))
    (small : (t.place y).shelf < t.size (t.place y).unit) (own : (t.place g).unit = (t.place y).unit → (t.place g).shelf < t.size (t.place y).unit)
    (up : (t.place p).unit ≤ (t.place y).unit)
    (apart : (t.place g).unit = (t.place y).unit → (t.place g).shelf ≠ (t.place y).shelf)
    (h : readFirst (t.place g) (t.place p) (t.place y)) : Here t (now.next (t.size (t.place y).unit) (t.place y)) g := by
  obtain ⟨u,v,_⟩ := loaded
  refine .inr ?_
  generalize t.place g = g at *
  generalize t.place p = p at *
  generalize t.place y = y at *
  have low := Nat.mod_le now.visit (t.size p.unit)
  by_cases same : y.unit = now.unit
  · rw [same,u] at small own
    have reach := (Due.next_at (x := y) (now := now) small (Nat.le_of_eq same.symm)).1
    have later : now.visit ≤ (now.next (t.size p.unit) y).visit := by
      unfold Due.next; rw [ite_eq_left same]; split <;> simp
    rw [show t.size y.unit = t.size p.unit by rw [same,u]]
    generalize now.next (t.size p.unit) y = due at *
    obtain ⟨r1,r2,_⟩ := reach
    have low' := Nat.mod_le due.visit (t.size p.unit)
    -- If the visits go around before they reach the provider, every file of the group is read.
    by_cases around : due.visit < t.size p.unit
    · rw [Nat.mod_eq_of_lt around] at r2
      simp only [readFirst,Sooner,Place.group,Place.Lt] at h
      split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
    · by_cases here : g.unit = y.unit
      · have := own (by omega)
        omega
      · simp only [readFirst,Sooner,Place.group,Place.Lt] at h
        split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega
  · have e : now.next (t.size y.unit) y = ⟨y.unit,y.shelf,0,y.row⟩ := by unfold Due.next; exact ite_eq_right same
    rw [e]
    dsimp only
    simp only [readFirst,Sooner,Place.group,Place.Lt] at h
    split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

/-- A reference that Bald leaves out for `read_first` is one that the replay leaves out. -/
theorem hidden {t : Table} {now : Due} {live : List Object} {g p : Object} {d : Demand} (loaded : now.At (t.size (t.place p).unit) (t.place p))
    (named : g ∈ t.reg) (has : ∃ x ∈ g.defs, Answers d x) (small : (t.place (t.pick p d)).shelf < t.size (t.place (t.pick p d)).unit)
    (own : (t.place g).unit = (t.place (t.pick p d)).unit → (t.place g).shelf < t.size (t.place (t.pick p d)).unit)
    (up : (t.place p).unit ≤ (t.place (t.pick p d)).unit)
    (apart : (t.place g).unit = (t.place (t.pick p d)).unit → (t.place g).shelf ≠ (t.place (t.pick p d)).shelf)
    (h : readFirst (t.place g) (t.place p) (t.place (t.pick p d))) : Then t live now p d [] :=
  .hidden up ⟨g,named,fun _ => readFirst_here loaded small own up apart h,has⟩

/-- The same for a file of the group that the scan has passed when it loads the member (`group_shadow`). -/
theorem grouped {t : Table} {now : Due} {live : List Object} {g p : Object} {d : Demand} (kept : ∀ o ∈ t.reg, o ∈ live)
    (named : g ∈ t.reg) (has : ∃ x ∈ g.defs, Answers d x)
    (h : groupShadow (t.place g) (t.place p) ⟨now.unit,now.visit,0,0⟩) : Then t live now p d [] := by
  refine .defined ⟨g,kept g named,fun _ => .inr ?_,has⟩
  obtain ⟨_,_,before⟩ := h
  unfold Due.Lt Place.time at before
  dsimp only at before
  omega

#print axioms hidden
#print axioms grouped
#print axioms activation
#print axioms first_spec
#print axioms served
#print axioms look_eq

/-- MemberResolver asks read_first about a single lazy.pick. Its class
and place must be minimal among offers, including other archives. The
backward case is safe only when every alternative is backward too. -/
theorem readFirst_of_pick {p g x y : Place} (h : readFirst g p x)
    (best : x = y ∨ Sooner (some p) x y) : readFirst g p y := by
  rcases best with rfl | best
  · exact h
  rcases h with before | back | soon
  · exact .inl before
  · right
    left
    simp only [Sooner,Place.group] at best
    split at best <;> split at best <;> (try split at best) <;> (try split at best) <;> omega
  · right
    right
    simp only [Sooner,Place.Lt] at soon best ⊢
    omega

/-- Two ways an ordinary row disappears. The group lookup is for
the non-local lane of Chosen.group_shadows, populated from first by
extract::engine. The visit bound prevents borrowing a future pass. -/
inductive Suppressed (v : Cursor) (g p x : Place) : Prop
  | member : readFirst g p x → Suppressed v g p x
  | group (visit : Due) : groupShadow g p visit → visit.unit = v.unit →
      (v.again ∨ visit.visit ≤ v.shelf) → Suppressed v g p x

theorem of_picks (target : Demand → Object)
    (missing : ∀ d, drop d → d.upgrade = false ∧ ∃ g, first (seeds d.ref.key) = some g ∧
      Suppressed v (place g) (place d.owner) (place (target d)))
    (best : ∀ d, drop d → ∀ y ∈ pool, Offers .gnu d y →
      place (target d) = place y ∨ Sooner (some (place d.owner)) (place (target d)) (place y))
    (apart : ∀ k g, first (seeds k) = some g → (place g).unit = v.unit → (place g).shelf ≠ v.shelf) :
    Cut place seeds v drop pool := by
  refine ⟨?_,apart⟩
  intro d hd
  obtain ⟨plain,g,h,why⟩ := missing d hd
  refine ⟨plain,g,h,?_⟩
  intro y m offer
  cases why with
  | member early => exact .inl (readFirst_of_pick early (best d hd y m offer))
  | group visit shadow u j => exact .inr ⟨visit,shadow,u,j⟩

#print axioms of_picks

/-- If `read_first` and `group_shadow` say nothing of the named file `g`, it is not read before the turn of the provider. -/
theorem unread {t : Table} {now : Due} {g p y : Object} (loaded : now.At (t.size (t.place p).unit) (t.place p)) (out : g ∉ t.start)
    (small : (t.place y).shelf < t.size (t.place y).unit) (own : (t.place g).unit = (t.place p).unit → (t.place g).shelf < t.size (t.place p).unit)
    (up : (t.place p).unit ≤ (t.place y).unit) (other : (t.place g).unit = (t.place p).unit → (t.place g).shelf ≠ (t.place p).shelf)
    (apart : (t.place g).unit = (t.place y).unit → (t.place g).shelf ≠ (t.place y).shelf)
    (no : ¬readFirst (t.place g) (t.place p) (t.place y)) (quiet : ¬groupShadow (t.place g) (t.place p) ⟨now.unit,now.visit,0,0⟩) :
    ¬Here t (now.next (t.size (t.place y).unit) (t.place y)) g := by
  rintro (h | h)
  · exact out h
  obtain ⟨u,v,_⟩ := loaded
  generalize t.place g = g at *
  generalize t.place p = p at *
  generalize t.place y = y at *
  simp only [readFirst,groupShadow,Sooner,Place.group,Place.Lt,Due.Lt,Place.time] at no quiet
  have low := Nat.mod_le now.visit (t.size p.unit)
  by_cases same : y.unit = now.unit
  · rw [same,u] at small
    by_cases first : now.visit < t.size p.unit
    · rw [Nat.mod_eq_of_lt first] at v
      have e : (now.next (t.size y.unit) y).unit = y.unit ∧ ((now.next (t.size y.unit) y).visit = y.shelf ∨ y.shelf < p.shelf) := by
        unfold Due.next
        rw [ite_eq_left same,show t.size y.unit = t.size p.unit by rw [same,u],Nat.mod_eq_of_lt first]
        split
        · exact ⟨rfl,.inl (by dsimp only; omega)⟩
        · by_cases lt : y.shelf < p.shelf
          · exact ⟨rfl,.inr lt⟩
          · refine ⟨rfl,.inl ?_⟩
            dsimp only
            rw [show y.shelf + t.size p.unit - now.visit = (y.shelf - now.visit) + t.size p.unit by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
            omega
      generalize now.next (t.size y.unit) y = due at h e
      split at no <;> split at no <;> (try split at no) <;> (try split at no) <;> (try split at quiet) <;> (try split at quiet) <;> omega
    · have e : (now.next (t.size y.unit) y).unit = y.unit := by unfold Due.next; rw [ite_eq_left same]; split <;> rfl
      generalize now.next (t.size y.unit) y = due at h e
      split at no <;> split at no <;> (try split at no) <;> (try split at no) <;> (try split at quiet) <;> (try split at quiet) <;> omega
  · have e : now.next (t.size y.unit) y = ⟨y.unit,y.shelf,0,y.row⟩ := by unfold Due.next; exact ite_eq_right same
    rw [e] at h
    dsimp only at h
    split at no <;> split at no <;> (try split at no) <;> (try split at no) <;> (try split at quiet) <;> (try split at quiet) <;> omega

/-- Bald looks at the first late file with the name only. If a later one is read before the turn, so is the first. -/
theorem first_enough {g g' p y : Place} {visit : Due} (before : g.Lt g') (other : g.unit = p.unit → g.shelf ≠ p.shelf)
    (h : readFirst g' p y ∨ groupShadow g' p visit) : readFirst g p y ∨ groupShadow g p visit := by
  simp only [readFirst,groupShadow,Sooner,Place.group,Place.Lt,Due.Lt,Place.time] at *
  rcases h with (h | h | h) | ⟨h1,h2,h3⟩
  · exact .inl (.inl (by omega))
  · exact .inl (.inr (.inl h))
  · by_cases lt : g.unit < p.unit ∨ g.unit = p.unit ∧ (g.shelf < p.shelf ∨ g.shelf = p.shelf ∧ g.row < p.row)
    · exact .inl (.inl lt)
    · refine .inl (.inr (.inr ?_))
      split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> split <;> split <;> (try split) <;> (try split) <;> omega
  · by_cases lt : g.unit < p.unit ∨ g.unit = p.unit ∧ (g.shelf < p.shelf ∨ g.shelf = p.shelf ∧ g.row < p.row)
    · exact .inl (.inl lt)
    · refine .inr ⟨by omega,?_,by omega⟩
      split at h2 <;> split <;> (try split at h2) <;> (try split) <;> omega
#print axioms unread
#print axioms first_enough

end LinkResolve.Shadows
