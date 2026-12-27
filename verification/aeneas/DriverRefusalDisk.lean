import DriverRefusalDiskResolve
import DriverDriveRefusal
import DriverScopeDisk

/-! Only the two ordinary file operands reach the script search.
Neither the output nor the cache is an auxiliary script here. -/
namespace LinkReference.Equivalence.DriverRefusalDisk
open CoreLink (Files)
open DriverDriveRefusal DriverDriveSites DriverGnuDomain
open DriverProductionObserve (paths Native Intake groups)
open DriverProductionRoot
open DriverFreshExits (argv)
open DriverUnifiedScope (InputKind)
open DriverScopeDisk (Reads Scope)
open LinkRoutes (Types)

set_option maxRecDepth 8192
attribute [local irreducible] callExpanded callFull

variable {d : Files} {k : InputKind} {ε G P R D L : Type} {T : Types}
variable (root : Option String) (other : String → String)

private theorem regularReject {b : ByteArray} (h : regular b = true) :
    candidate (some b) = none := by
  have zero : (0 : UInt8) ∈ b.data := Array.mem_toList_iff.mp (regularZero h)
  simp [candidate,Option.filter,zero,guard]

theorem operands (h : Reads d k) :
    ∀ p ∈ collect paths, candidate (d.read (resolve root other p)) = none := by
  intro p hp
  simp [collect, List.mem_eraseDups, paths] at hp
  rcases hp with rfl | rfl
  · rw [relative root other (by decide +kernel),h.readA]
    apply regularReject
    cases k
    · exact caller
    · exact callee
    · exact MissingPair.regularFirst
  · rw [relative root other (by decide +kernel),h.readB]
    exact regularReject callee

theorem scanRejects (f : String → String) (found : Hits) (ps : List String)
    (reject : ∀ p ∈ ps, candidate (d.read (f p)) = none) :
    scan d f found ps = some found := by
  have checks := loopCode_ok
  simp only [loopCode, Bool.and_eq_true] at checks
  induction ps with
  | nil => simp [scan,checks.1.1.2]
  | cons p ps ih =>
    simp [scan,reject p (by simp),checks.1.1.1,checks.1.2,guard,
      ih (fun q mem => reject q (List.mem_cons_of_mem _ mem))]

theorem unchanged (h : Reads d k) (text : String) (e : ε) :
    locate d (resolve root other) paths text e = some e := by
  have checks := loopCode_ok
  simp only [loopCode, Bool.and_eq_true] at checks
  cases hit : symbol text <;>
    simp [locate,quoteCode_ok,filterCode_ok,hit,setupCode_ok,readCode_ok,
      scanRejects _ [] _ (operands root other h),checks.2,guard]

variable (s : Aux ε G) (display : ε → String)

theorem contextEq (h : Scope d argv) (e : ε) :
    (install s d (resolve root other) display).context e = e := by
  obtain ⟨_,_,reads⟩ := h
  simp [install,unchanged root other reads]

variable (r : Native T ε G P R D L)

private theorem frameResult (l : Leaves ε G P) (g : G) (frame : ∀ e, l.context e = e) :
    linkExpanded l g = (l.prepare g).bind l.write := by
  apply Option.some.inj
  unfold linkExpanded
  rw [Option.some_get,expandedResult]
  cases hp : l.prepare g with
  | error => rfl
  | ok p =>
    cases hw : l.write p <;> simp [observe,result,Except.bind,hw,tagged,frame]

/-- The two projections share the very disk used at the error site. -/
theorem expanded (h : Scope d argv) (g : G) :
    (project r (install s d (resolve root other) display) d).expanded g = (r.load g).bind r.finish :=
  frameResult (leaves r (install s d (resolve root other) display) d argv) g
    (contextEq root other s display h)

def intake (h : Scope d argv) (front : Front T) (x : T.Settings) (raw : G → Inputs T.Object)
    (ready : s.setup d argv = .ok ())
    (direct : ∀ g, r.expand d argv = .ok g → s.implicitArgs g = .ok () ∧ s.member g = .ok g)
    (workers : (r.expand d argv).toOption.map (fun g => (r.settings g,raw g)) =
      ((groups front d x).mapM id).map (x,·))
    (loaded : ∀ g, r.expand d argv = .ok g →
      ∃ pop, r.load g = .ok pop ∧ r.objects pop = (raw g).map Raw.object) :
    Intake (project r (install s d (resolve root other) display) d) front d x :=
  ⟨raw, DriverDriveSites.run r (install s d (resolve root other) display) d ready direct,
    workers, fun g _ => expanded root other s display r h g, loaded⟩

#print axioms operands
#print axioms scanRejects
#print axioms unchanged
#print axioms contextEq
#print axioms expanded
#print axioms LinkReference.Equivalence.DriverRefusalDisk.intake
end LinkReference.Equivalence.DriverRefusalDisk
