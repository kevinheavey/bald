import DriverRouteEvidence

/-! Route evidence indexed by the reference opening. The selected options
may have changed since opening. Only their machine is used here. -/
namespace LinkReference.Equivalence.DriverReachedRoute
open CoreLink (Files Snapshot bind_ok)
open SystemLink (Options Request supplied)
open SystemLink.Meaning (Selection Covers)
open LinkRoutes LinkSchedule DriverRouteEvidence

/-- Keep the actual opening even for a selected program. A missing use
is also an ask and must retain the cleanliness obligation. -/
inductive Reached (inv : Invocation) (fs : Files) (xs : List String)
    (j : Command.Job) (o : Options) : Prop
  | selected {src inputs p} : HandsFor inv fs xs j →
      (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) →
      (System.program j : Snapshot Selection).run fs = .ok p →
      Covers p.options = true → System.beyond inputs p = none → Reached inv fs xs j o
  | twice {src inputs c} : HandsFor inv fs xs j →
      (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) →
      Covers o = true → o.lazy = false → o.multiple = false →
      Request.choose {SystemLink.request o with multiple := true} (supplied o inputs) = .ok c →
      c.Clash false → Reached inv fs xs j o
  | lazyTwice {src inputs} : HandsFor inv fs xs j →
      (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) →
      Covers o = true → o.lazy = true → o.multiple = false →
      SystemLink.Lazy.Twice (SystemLink.request o) (supplied o inputs) → Reached inv fs xs j o

variable {inv : Invocation} {fs : Files} {xs : List String} {j : Command.Job} {o : Options}

theorem ofAsk {p} (a : AsksSystemFor inv fs xs p) : ∃ j o, Reached inv fs xs j o := by
  obtain ⟨hand,op,run,cover,within⟩ := a
  exact ⟨_,_,.selected hand op run cover within⟩

theorem ofClash (h : ClashesFor inv fs xs) : ∃ j o, Reached inv fs xs j o := by
  cases h with
  | twice hand op cover eager strict chosen bad =>
    exact ⟨_,_,.twice hand op cover eager strict chosen bad⟩
  | lazyTwice hand op cover lazy_ strict bad =>
    exact ⟨_,_,.lazyTwice hand op cover lazy_ strict bad⟩
  | missing ask _ _ _ _ => exact ofAsk ask

theorem reached (h : MeantFor inv fs xs) : ∃ j o, Reached inv fs xs j o := by
  rcases h with ⟨_,a⟩ | clash
  · exact ofAsk a
  · exact ofClash clash

theorem Reached.opening (h : Reached inv fs xs j o) :
    HandsFor inv fs xs j ∧ ∃ src inputs,
      (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) := by
  cases h with
  | selected hand op | twice hand op | lazyTwice hand op => exact ⟨hand,_,_,op⟩

/-- Compare with any independent observation of the reference parser and
reader, even one obtained before selection or duplicate detection. -/
theorem Reached.unique (h : Reached inv fs xs j o) {k q src inputs}
    (hand : HandsFor inv fs xs k)
    (opened : (System.opened k : Snapshot _).run fs = .ok (src,q,inputs)) :
    j = k ∧ o = q := by
  obtain ⟨⟨_,_,one,_,_,_,_⟩,_,_,op⟩ := h.opening
  obtain ⟨_,_,two,_,_,_,_⟩ := hand
  cases one.symm.trans two
  cases op.symm.trans opened
  exact ⟨rfl,rfl⟩

theorem reached_iff (hand : HandsFor inv fs xs j) {src inputs}
    (opened : (System.opened j : Snapshot _).run fs = .ok (src,o,inputs)) :
    Reached inv fs xs j o ↔ MeantFor inv fs xs := by
  constructor
  · intro h
    cases h with
    | selected a b c d e => exact .inl ⟨_,.intro a b c d e⟩
    | twice a b c d e f g => exact .inr (.twice a b c d e f g)
    | lazyTwice a b c d e f => exact .inr (.lazyTwice a b c d e f)
  · intro meant
    obtain ⟨_,_,h⟩ := reached meant
    obtain ⟨rfl,rfl⟩ := h.unique hand opened
    exact h

/-- Follow the repeated opening, informed options, name resolution and
trimming. In particular the cover test on a selection constrains the
machine *before* selection as well. -/
theorem machine {src inputs p}
    (op : (System.opened j : Snapshot _).run fs = .ok (src,o,inputs))
    (run : (System.program j : Snapshot Selection).run fs = .ok p) :
    p.options.machine = o.machine := by
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,again,run⟩ := System.snap_ok.mp run
  cases op.symm.trans again
  obtain ⟨own,info,run⟩ := bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨fate,index⟩,ok,run⟩ := bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trim,run⟩ := bind_ok.mp run
  cases run
  obtain ⟨_,_,trimmed⟩ := SystemLink.trim_exact trim
  change last.options.machine = _
  rw [trimmed.options,(SystemLink.settled_options ok).1]
  unfold System.informed at info
  dsimp only at info
  split at info <;> obtain ⟨_,_,info⟩ := bind_ok.mp info <;> cases info <;> rfl

theorem Reached.covered (h : Reached inv fs xs j o) :
    ∃ q : Options, Covers q = true ∧ o.machine = q.machine := by
  cases h with
  | selected _ op run cover => exact ⟨_,cover,(machine op run).symm⟩
  | twice _ _ cover | lazyTwice _ _ cover => exact ⟨_,cover,rfl⟩

theorem Reached.x86 (h : Reached inv fs xs j o) : o.machine = .x86 := by
  obtain ⟨_,cover,eq⟩ := h.covered
  simp only [Covers,Bool.and_eq_true,beq_iff_eq] at cover
  exact eq.trans cover.1

theorem settle (h : Reached inv fs xs j o) {l : Layout}
    (same : l.machine = o.machine) (ordinary : Ordinary j l) : next l = .settled := by
  obtain ⟨q,cover,eq⟩ := h.covered
  exact settled (inv := inv) (files := fs) (args := xs)
    ⟨h.opening.1,q,cover,same.trans eq⟩ ordinary

variable {i : Between} {c : Calls i.types} {mix : Nat → List Stores → ByteArray}
  {on_ : Files → List String → Prop} {bald : Linker}

/-- Remaining implementation observations. The word table here still
depends on the guard outcome. Replay checks failures as well as returns. -/
def Observed (c : Calls i.types) (inv : Invocation) (mix : Nat → List Stores → ByteArray)
    (bald : Linker) (fs : Files) (xs : List String) (l : Layout) : Prop :=
  ∃ other r calls s, Accounts (∃ p, AsksSystemFor inv fs xs p) other ∧
    Returns (route other (next l)) .link r calls ∧
    replay c mix fs xs calls (start c) = some s ∧
    bald fs xs = if r then s.out else none

theorem drivesFor
    (observe : ∀ fs xs, on_ fs xs → ∀ j o, Reached inv fs xs j o →
      ∃ l : Layout, l.machine = o.machine ∧ Ordinary j l ∧ Observed c inv mix bald fs xs l) :
    DrivesFor c inv mix on_ bald := by
  intro fs xs here meant
  obtain ⟨j,o,h⟩ := reached meant
  obtain ⟨l,same,ordinary,other,r,calls,s,accounts,⟨n,run⟩,played,out⟩ := observe fs xs here j o h
  rw [settle h same ordinary] at run
  obtain ⟨valid,clean⟩ := lift (accounts_route accounts) run
  exact ⟨r,calls,s,⟨n,valid⟩,replay_sound played,clean,out⟩

#print axioms ofAsk
#print axioms ofClash
#print axioms reached_iff
#print axioms Reached.unique
#print axioms machine
#print axioms Reached.x86
#print axioms settle
#print axioms drivesFor
end LinkReference.Equivalence.DriverReachedRoute
