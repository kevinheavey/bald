/-! Stream 122. The inputs here are hits, not a second glob matcher. A hit includes the
corresponding C++ spelling, if any. For plain names the two "later" bits compare
the ranks of the last matching owners, separately for specific globs and stars. -/
namespace VersionDecisions

/-- Which owner to use. Only a miss on a plain name consults the policy. -/
inductive Choice where
  | literal | specific | star | hide | base | fallback
  deriving DecidableEq, Repr

/-- The literal winner minimizes (LLD and named, index, local). LLD checks
anonymous locals first. A version with no node can still match a full literal. -/
def exact (lld anonymousLocal : Bool) (winnerLocal : Option Bool) (hasAt : Bool) : Choice :=
  if lld && anonymousLocal || winnerLocal == some true then .hide
  else if winnerLocal.isSome then .literal
  else if hasAt then .base else .fallback

/-- A specific match of either scope preempts both stars. Within a class GNU
prefers any global, LLD only a global at least as late as the last local. -/
def patterns (lld g l later sg sl laterStar : Bool) : Choice :=
  if g || l then
    if g && !(lld && later) then .specific else .hide
  else if sg || sl then
    if sg && !(lld && laterStar) then .star else .hide
  else .fallback

def classifyWith (lld anonymousLocal : Bool) (winnerLocal : Option Bool)
    (hasAt g l later sg sl laterStar : Bool) : Choice :=
  match exact lld anonymousLocal winnerLocal hasAt with
  | .fallback => patterns lld g l later sg sl laterStar
  | c => c

/-- For a known node. The version stays the one in the spelling. Only the
LLD default case can see a local exact match outside that node. -/
def exports (lld isDefault anyLocal eg el g l sg sl : Bool) : Bool :=
  if lld && isDefault then !anyLocal
  else if eg || el then eg
  else if g || (!lld && sg) then true
  else if l then false
  else sg || !sl

/-- Outer none is a missing node. Inner none terminates classification. -/
def classifyVersioned (node : Option Nat) (lld isDefault anyLocal eg el g l sg sl : Bool) :=
  node.map fun i => if exports lld isDefault anyLocal eg el g l sg sl then some i else none

inductive Export where
  | node (index : Nat)
  | base
  deriving DecidableEq

def owner (literal specific star : Nat) (fallback : Export) (explicitOnly : Bool) : Choice → Option Export
  | .literal => some (.node literal)
  | .specific => some (.node specific)
  | .star => some (.node star)
  | .hide => none
  | .base => some .base
  | .fallback => if explicitOnly then none else some fallback

/-- Default/explicit policy affects a complete miss only. Full spelling
suppresses the version probe and uses the same plain-name path. -/
theorem policy (a b c : Nat) (fallback : Export) (x : Choice) :
    owner a b c fallback true x = if x = .fallback then none else owner a b c fallback false x := by
  cases x <;> rfl

theorem known (i : Nat) (lld d a eg el g l sg sl : Bool) (otherwise : Option Nat) :
    (classifyVersioned (some i) lld d a eg el g l sg sl).getD otherwise =
      if exports lld d a eg el g l sg sl then some i else none := rfl

theorem missing (lld d a eg el g l sg sl : Bool) (otherwise : Option Nat) :
    (classifyVersioned none lld d a eg el g l sg sl).getD otherwise = otherwise := rfl

theorem unknown_base (lld g l later sg sl laterStar : Bool) :
    classifyWith lld false none true g l later sg sl laterStar = .base := by cases lld <;> rfl

theorem exact_first (lld localHit g l later sg sl laterStar : Bool) :
    classifyWith lld false (some localHit) false g l later sg sl laterStar =
      if localHit then .hide else .literal := by cases lld <;> cases localHit <;> rfl

theorem default_lld (a eg el g l sg sl : Bool) :
    exports true true a eg el g l sg sl = !a := rfl

theorem other_nodes_irrelevant (lld d a b eg el g l sg sl : Bool) (ordinary : (lld && d) = false) :
    exports lld d a eg el g l sg sl = exports lld d b eg el g l sg sl := by
  simp [exports,ordinary]

end VersionDecisions
