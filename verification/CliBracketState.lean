/-! Archive delimiters after option grouping. A group and a lazy library
can have different lifetimes. GNU counts explicit groups and diagnoses
bad library delimiters separately. LLD records the first violation of
either kind and continues assigning attributes to subsequent inputs. -/
namespace CliArchive

inductive Edge where
  | startGroup | endGroup | startLib | endLib
  deriving DecidableEq, Repr

def Edge.opens : Edge → Bool
  | .startGroup | .startLib => true
  | _ => false

def Edge.library : Edge → Bool
  | .startLib | .endLib => true
  | _ => false

inductive Problem where
  | nestedGroup | strayGroup | nestedLib | libInGroup | strayLib
  deriving DecidableEq, Repr

def Problem.message : Problem → String
  | .nestedGroup => "nested --start-group"
  | .strayGroup => "stray --end-group"
  | .nestedLib => "nested --start-lib"
  | .libInGroup => "may not nest --start-lib in --start-group"
  | .strayLib => "stray --end-lib"

structure Region where
  grouped : Bool := false
  library : Bool := false
  deriving Repr

def move (r : Region) (e : Edge) : Region :=
  ⟨e.opens, if e.library then e.opens else r.library⟩

def violation (lld : Bool) (r : Region) : Edge → Option Problem
  | .startGroup => if lld && r.grouped then some .nestedGroup else none
  | .endGroup => if lld && !r.grouped then some .strayGroup else none
  | .startLib =>
    if r.library then some .nestedLib
    else if lld && r.grouped then some .libInGroup else none
  | .endLib => if r.library then none else some .strayLib

/-- Independent specification listing every diagnostic in argument order. -/
def problems (lld : Bool) (r : Region) : List Edge → List Problem
  | [] => []
  | e :: es => (violation lld r e).toList ++ problems lld (move r e) es

structure Scan where
  region : Region := {}
  both : Option Problem := none
  libraries : Option Problem := none
  deriving Repr

def Scan.step (s : Scan) (e : Edge) : Scan :=
  ⟨move s.region e, s.both.or (violation true s.region e),
   s.libraries.or (violation false s.region e)⟩

def Scan.problem (s : Scan) (lld : Bool) := if lld then s.both else s.libraries

theorem first (lld : Bool) (s : Scan) (es : List Edge) :
    (es.foldl Scan.step s).problem lld = (s.problem lld).or (problems lld s.region es).head? := by
  induction es generalizing s with
  | nil => simp [problems]
  | cons e es ih =>
    rw [List.foldl_cons, ih, problems]
    have step : (s.step e).problem lld = (s.problem lld).or (violation lld s.region e) := by
      cases lld <;> rfl
    rw [step]
    cases s.problem lld <;> cases violation lld s.region e <;> rfl

inductive Failure where
  | tooMany | tooDeep | beforeStart
  deriving DecidableEq, Repr

def Failure.message : Failure → String
  | .tooMany => "too many archive groups"
  | .tooDeep => "archive groups nested too deeply"
  | .beforeStart => "group ended before it began"

structure State where
  /-- Only GNU keeps a nesting depth. -/
  depth : Option Nat
  ordinal : Nat := 0
  scan : Scan := {}
  coff : Option Bool := none
  deriving Repr

def initial (lld : Bool) : State := { depth := if lld then none else some 0 }

def State.grouped (s : State) : Bool :=
  match s.depth with
  | none => s.scan.region.grouped
  | some d => d != 0

def State.lazyInput (s : State) : Bool := s.coff.getD s.scan.region.library

def State.operand (s : State) : Nat :=
  if s.grouped || (s.depth.isSome && s.lazyInput) then s.ordinal else 0

def limit : Nat := 2 ^ 32 - 1

def advance (s : State) (e : Edge) : Except Failure State :=
  let allocate := e.opens && !s.grouped
  let next := { s with ordinal := if allocate then s.ordinal + 1 else s.ordinal,
                       scan := s.scan.step e, coff := if e.library then none else s.coff }
  if allocate && s.ordinal == limit then .error .tooMany
  else match s.depth, e with
  | some d, .startGroup =>
    if d == limit then .error .tooDeep else .ok { next with depth := some (d + 1) }
  | some 0, .endGroup => .error .beforeStart
  | some (d+1), .endGroup => .ok { next with depth := some d }
  | _, _ => .ok next

/-- No successful transition can assign an ordinal to a nested start. -/
theorem numbering (s t : State) (e : Edge) (h : advance s e = .ok t) :
    t.ordinal = s.ordinal + (if e.opens && !s.grouped then 1 else 0) ∧
    t.scan = s.scan.step e := by
  unfold advance at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try split at h
  all_goals cases h <;> simp_all <;> split <;> simp_all

end CliArchive
