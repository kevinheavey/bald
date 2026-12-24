import DynRestartSource
import DynArchiveQueue

/-! Conflict observation, early termination, replay and state restoration
in select_live_inputs. -/
namespace Relr.Dynamic.Restart

inductive Mode where
  | speculative | watched | depth | scan
  deriving DecidableEq, Repr

def choice (lld direct compact : Bool) :=
  if !lld && direct then Mode.scan
  else if Source.depth lld compact then .depth
  else if lld then .watched else .speculative

def initial (lld groups loads reads named externs providers forced split large globs host report conditional : Bool) :=
  let small := Source.small (Source.compact globs host lld report) split forced conditional loads
  choice lld (Source.direct lld groups loads reads named externs providers forced split large) small

theorem initialGnu (groups loads reads named externs providers forced split large globs host report conditional : Bool) :
    initial false groups loads reads named externs providers forced split large globs host report conditional =
    if groups || loads || reads || named || externs || providers || forced || split && large
    then .scan else .speculative := by
  simp [initial,choice,Source.direct,Source.depth]

theorem initialLld (groups loads reads named externs providers forced split large globs host report conditional : Bool) :
    initial true groups loads reads named externs providers forced split large globs host report conditional =
    if globs || host || report || split || forced || conditional || loads then .depth else .watched := by
  simp [initial,choice,Source.direct,Source.depth,Source.small,Source.compact]

def permitted (m : Mode) (compact : Bool) :=
  (m != .scan && Source.permission compact (m == .depth)) || m == .watched

def stop (m : Mode) (compact conflict contest : Bool) :=
  Source.early (permitted m compact) (m == .watched) conflict contest

def replay (m : Mode) (conflict contest sorted : Bool) :=
  let lld := m == .depth || m == .watched
  if Source.lldReplay lld conflict then some Mode.depth
  else if Source.gnuReplay lld (m == .scan) contest sorted then some Mode.scan
  else none

theorem owner (m : Mode) (compact conflict contest sorted : Bool)
    (h : stop m compact conflict contest) :
    replay m conflict contest sorted = some (if m == .watched then .depth else .scan) ∧
    ∀ released, Source.finish (stop m compact conflict contest) released := by
  refine ⟨?_,by simp [h,Source.finish]⟩
  cases m <;> simp [stop,Source.early,permitted,Source.permission] at h
  · simp [replay,Source.lldReplay,Source.gnuReplay,h.2]
  · simp [replay,Source.lldReplay,h]

theorem keep (m : Mode) (conflict contest sorted : Bool) :
    replay m conflict contest sorted = none ↔
      match m with
      | .watched | .depth => ¬conflict
      | .speculative => ¬contest ∧ sorted
      | .scan => True := by
  cases m <;> cases conflict <;> cases contest <;> cases sorted <;>
    simp [replay,Source.lldReplay,Source.gnuReplay]

theorem noSecond (m k : Mode) (compact conflict contest sorted : Bool)
    (h : replay m conflict contest sorted = some k) :
    ¬stop k compact false contest ∧ replay k false contest sorted = none := by
  dsimp only [replay] at h
  split at h
  · cases h; simp [stop,permitted,Source.early,Source.permission,keep]
  · split at h
    · cases h; simp [stop,permitted,Source.early,Source.permission,keep]
    · contradiction

structure Watch where
  last : Option Nat := none
  picks : Nat → Option Nat := fun _ => none
  conflict : Bool := false

structure Pick where
  key : Nat
  member : Nat
  late : Bool
  upgrade : Bool
  shadow : Bool
  multi : Bool
  defined : Bool

inductive Event where
  | pick (e : Pick)
  | symbol (key member : Nat) (definition multi : Bool)

def signal (s : Watch) : Event → Bool
  | .pick e =>
    let back := s.last.any (fun i => e.member < i)
    let other := (s.picks e.key).any (· != e.member)
    Source.reverseLoad e.late back || (!e.upgrade &&
      (e.shadow || (e.multi && Source.provider other e.defined)))
  | .symbol k m defn multi =>
    defn && multi && (s.picks k).any (· != m)

def apply (s : Watch) (x : Event) : Watch :=
  let result := {s with conflict := s.conflict || signal s x}
  match x with
  | .symbol .. => result
  | .pick e =>
    let picks := fun k =>
      if !e.upgrade && e.multi && e.key == k then (s.picks k).orElse (fun _ => some e.member)
      else s.picks k
    {result with last := some e.member, picks := picks}

theorem earlier (s : Watch) (e : Pick) :
    signal s (.pick e) ↔ e.late ∨ (∃ i, s.last = some i ∧ e.member < i) ∨
      ¬e.upgrade ∧ (e.shadow ∨ e.multi ∧
        ((∃ p, s.picks e.key = some p ∧ p ≠ e.member) ∨ e.defined)) := by
  unfold signal Source.reverseLoad Source.provider
  dsimp only
  cases s.last <;> cases s.picks e.key <;> simp [or_assoc]

theorem different (s : Watch) (k m : Nat) (d multi : Bool) :
    signal s (.symbol k m d multi) ↔
      d ∧ multi ∧ ∃ p, s.picks k = some p ∧ p ≠ m := by
  rw [signal]
  cases s.picks k <;> simp [and_assoc]

theorem sticky (s : Watch) (x : Event) :
    (apply s x).conflict = (s.conflict || signal s x) := by cases x <;> rfl

theorem firstPick (s : Watch) (k m : Nat) (xs : List Event) (known : s.picks k = some m) :
    (xs.foldl apply s).picks k = some m := by
  induction xs generalizing s with
  | nil => exact known
  | cons x _ ih =>
    apply ih
    cases x <;> simp [apply,known,Option.orElse]

theorem detected (s : Watch) (xs : List Event) :
    (xs.foldl apply s).conflict ↔ s.conflict ∨
      ∃ pre x post, xs = pre ++ x :: post ∧ signal (pre.foldl apply s) x := by
  induction xs generalizing s with
  | nil =>
    simp only [List.foldl_nil]
    constructor
    · exact .inl
    · rintro (h|⟨pre,x,_,eq,_⟩)
      · exact h
      · cases pre <;> contradiction
  | cons a xs ih =>
    rw [List.foldl_cons,ih,sticky,Bool.or_eq_true]
    constructor
    · rintro ((h|h)|⟨pre,x,post,eq,h⟩)
      · exact .inl h
      · exact .inr ⟨[],a,xs,rfl,h⟩
      · exact .inr ⟨a::pre,x,post,congrArg (List.cons a) eq,h⟩
    · rintro (h|⟨pre,x,post,eq,h⟩)
      · exact .inl (.inl h)
      · cases pre with
        | nil => cases eq; exact .inl (.inr h)
        | cons b bs =>
          obtain ⟨rfl,tailEq⟩ := List.cons.inj eq
          exact .inr ⟨bs,x,post,tailEq,h⟩

theorem replayWatch (xs : List Event) (contest sorted : Bool) :
    let s := xs.foldl apply {}
    replay .watched s.conflict contest sorted = some .depth ↔
      ∃ pre x post, xs = pre ++ x :: post ∧ signal (pre.foldl apply {}) x := by
  have h := detected {} xs
  simp only [Bool.false_eq_true,false_or] at h
  rw [← h]
  dsimp only
  cases (xs.foldl apply {}).conflict <;> simp [replay,Source.lldReplay,Source.gnuReplay]

end Relr.Dynamic.Restart
