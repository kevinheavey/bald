import LinkRoutesMir

/-! Projection of bald-elf-finish/src/lib.rs (gc_prepass and the
ResolutionRequest) and bald-elf-finish-resolution/src/resolution.rs
(resolve_mid and the match on gc_work). In rustc 1.100.0 dev MIR,
finish_link_expanded::{closure#4} bb0/1 returns Disabled for a false
LayoutArgs.1. The closure and GcOptions.enabled read the same args
(_112). The prepass Result flows through Try before request field 22.
In resolution::run bb46 tests GcOptions.enabled (field 2), bb54
sets overlap_gc false. In run::{closure#9}, bb7/9 skip the lookup count,
bb14 calls resolve_mid, bb15/17 select WithoutGc on Disabled. The words below are the existing
DriverPaths table, including discarded fork results and foreign failures. -/
namespace LinkReference.Equivalence.DriverProductionGuards
open LinkRoutes LinkSchedule

/-- Predicates after the gc.enabled test, in source order. The record
flag is an argument to marking, never a test for choosing its arm. -/
structure Tests where
  defsymsEmpty : Bool
  aliasesEmpty : Bool
  justSymbolsEmpty : Bool
  wrapEmpty : Bool
  lld : Bool
  versionsBindNoSections : Bool
  assignedClear : Bool
  definesNoBounds : Bool
  dsosEmpty : Bool
  sawCommon : Bool

def overlapGC (enabled : Bool) (t : Tests) :=
  enabled && t.defsymsEmpty && t.aliasesEmpty && t.justSymbolsEmpty && (t.wrapEmpty || !t.lld)

def earlyArm (enabled : Bool) (t : Tests) :=
  overlapGC enabled t && t.versionsBindNoSections && t.assignedClear &&
    (t.lld || t.definesNoBounds) && (t.lld || t.dsosEmpty || !t.sawCommon)

/-- Outer none propagates a failed indexed input or precompute. Inner
none is the successful Disabled variant, before any such call. -/
def prepass {α : Type} (gc : Bool) (compute : Unit → Option α) : Option (Option α) :=
  if gc then (compute ()).map some else some none

def arm {α : Type} (enabled : Bool) (work : Option α) (t : Tests) : Marking :=
  match work with
  | none => .off
  | some _ => if earlyArm enabled t then .early else .after

/-- Both uses of gc_sections in finish read the same post-policy args.
def_sections additionally tests the Ready discriminant and lookup count. -/
theorem disabled_arm {α : Type} {gc : Bool} (off : gc = false)
    (compute : Unit → Option α) (t : Tests) (many : α → Bool) :
    prepass gc compute = some none ∧ overlapGC gc t = false ∧
    earlyArm gc t = false ∧
    (∀ work, prepass gc compute = some work →
      (overlapGC gc t && work.any many) = false ∧ arm gc work t = .off) := by
  subst gc
  refine ⟨rfl,rfl,rfl,?_⟩
  intro work h
  cases Option.some.inj h
  exact ⟨rfl,rfl⟩

/-- Restrict attention to the resolution join and its transitive callees.
The entrance to bind, classify, binEarly and undefined can still fail. -/
private def localFn : Fn → Bool
  | .edges .off | .resolve .off | .run .off _ | .classify _ | .bind => true
  | _ => false

def ordinary : Call → Bool
  | .winners | .bind | .classify | .binEarly | .keepAll | .undefined => true
  | _ => false

private def allowed : Step → Bool
  | .call c _ => ordinary c
  | .enter f _ => localFn f
  | .fork f _ g _ => localFn f && localFn g
  | .foreign => true
  | .loop .. => false

private theorem checked {f : Fn} (here : localFn f) :
    ∀ w ∈ table f, w.events.all allowed = true := by
  cases f <;> simp only [localFn] at here <;> try contradiction
  case run m r => cases m <;> cases r <;> first | contradiction | decide
  all_goals first | decide | (rename_i m; cases m <;> first | contradiction | decide)

def Ordinary (xs : List (Atom Call)) : Prop :=
  ∀ c b, .call c b ∈ xs → ordinary c = true

private theorem append {xs ys} (a : Ordinary xs) (b : Ordinary ys) : Ordinary (xs ++ ys) :=
  fun c r h => (List.mem_append.mp h).elim (a c r) (b c r)

private theorem expand {R : Fn → Bool → List (Atom Call) → Prop}
    (sub : ∀ {f r xs}, localFn f → R f r xs → Ordinary xs)
    {es xs} (run : Runs R es xs) (ok : es.all allowed = true) : Ordinary xs := by
  induction run with
  | nil => simp [Ordinary]
  | call _ _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    intro c b mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; exact one
    · exact ih rest c b later
  | enter _ inner _ ih =>
    obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact append (sub one inner) (ih rest)
  | fork _ _ left right mix _ ih =>
    obtain ⟨both,rest⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp both
    refine append ?_ (ih rest)
    exact fun c b mem => ((interleave_mem mix _).mp mem).elim (sub l left c b) (sub r right c b)
  | loop => contradiction
  | foreign _ ih =>
    intro c b mem
    exact ih (Bool.and_eq_true_iff.mp ok).2 c b ((List.mem_cons.mp mem).resolve_left (by simp))

private theorem nested {n f r xs} (here : localFn f) (h : Within table n f r xs) :
    Ordinary xs := by
  induction n generalizing f r xs with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨w,mem,_,run⟩ := h
    exact expand (fun hf h => ih hf h) run (checked here _ mem)

/-- No success assumption or choice of interleaving. In particular this
excludes markEarly, drain, finishMarks, collect and the edges call. -/
theorem reached {α : Type} {gc : Bool} (off : gc = false)
    {compute : Unit → Option α} {work} (workAt : prepass gc compute = some work)
    (t : Tests) (r : Ready) {ok xs} :
    Returns table (.run (arm gc work t) r) ok xs → Ordinary xs := by
  rw [((disabled_arm off compute t (fun _ => false)).2.2.2 _ workAt).2]
  rintro ⟨n,h⟩
  exact nested rfl h

theorem prepass_words :
    table (.edges .off) = [⟨[],true⟩] ∧
    table (.resolve .off) = [⟨[did .winners],true⟩] ∧
    ⟨[.call .bind (some false)],false⟩ ∈ table .bind ∧
    ⟨[.call .edges (some false)],false⟩ ∈ table (.edges .early) := by decide

private theorem single {f : Fn} {c : Call} {b : Bool}
    (mem : ⟨[.call c (some b)],b⟩ ∈ table f) :
    Within table 1 f b [.call c b] :=
  ⟨_,mem,rfl,.call (fun _ h => Option.some.inj h.symm) .nil⟩

/-- Both statuses really run through the table. Let classification
finish first. A bind error stops before keepAll and undefined. -/
theorem run_paths (b : Bool) :
    Returns table (.run .off .classes) b
      ([.call .classify true,.call .winners true,.call .bind b] ++
        if b then [.call .keepAll true,.call .undefined true] else []) := by
  have win : Within table 1 (.resolve .off) true [.call .winners true] := single (by decide)
  have cls : Within table 1 (.classify .classes) true [.call .classify true] := single (by decide)
  have bind : Within table 1 .bind b [.call .bind b] := single (by cases b <;> decide)
  let fork : Step := .fork (.resolve .off) (some true) (.classify .classes) (some true)
  let tail : List Step := if b then [did .keepAll,did .undefined] else []
  have mem : ⟨fork :: .enter .bind (some b) :: tail,b⟩ ∈ table (.run .off .classes) := by
    cases b <;> decide +revert
  have rest : Runs (Within table 1) tail
      (if b then [.call .keepAll true,.call .undefined true] else []) := by
    cases b
    · exact .nil
    · exact .call (fun _ h => Option.some.inj h.symm) (.call (fun _ h => Option.some.inj h.symm) .nil)
  exact ⟨2,_,mem,rfl,Runs.fork (ds := [.call .classify true,.call .winners true])
    (fun _ h => Option.some.inj h.symm) (fun _ h => Option.some.inj h.symm) win cls (.right (.left .nil))
    (.enter (fun _ h => Option.some.inj h.symm) bind rest)⟩

/-- A disabled prepass is not a failed one. The otherwise identical
enabled request can fail or take the actual overlap arm. -/
theorem controls :
    let t : Tests := ⟨true,true,true,true,false,true,true,true,true,false⟩
    prepass false (fun _ => (none : Option Unit)) = some none ∧
    prepass true (fun _ => (none : Option Unit)) = none ∧
    arm true (some ()) t = .early ∧
    arm true (some ()) { t with versionsBindNoSections := false } = .after ∧
    ∃ w ∈ table (.resolve .early), did .markEarly ∈ w.events := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  exact ⟨⟨[did .winners,did .markEarly,.fork .bindBeside (some true) .drain (some true)],true⟩,
    by decide,by decide⟩

#print axioms disabled_arm
#print axioms reached
#print axioms prepass_words
#print axioms run_paths
#print axioms controls
end LinkReference.Equivalence.DriverProductionGuards
