import DriverOrderedLoad
import DriverLivePopulationJoin

/-! Consume the vector returned at prepare_link_expanded. Inverting
payload rules out a lazy or DSO slot before invoking the indexed proof.
No extra equality between the raw and loaded object lists is required. -/
namespace LinkReference.Equivalence.DriverOrderedLoad
open Aeneas Aeneas.Std
open DriverProductionObserve DriverProductionRoot DriverScopeJoin
open DriverCallerSelection (eagerFront projected)
open DriverLivePopulation (Storage Names Direct files)
open _root_.DriverLoadedObjects (View Loaded Site response indexed)
open DriverPrepareLoaded (Frame RawInput prepare_link_expanded)
open DriverEagerPopulation (Fresh Ordinary)
open DriverUnifiedScope (InputKind)
open DriverFreshExits (argv)
open DriverScopeDisk (first)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

variable {σ α H : Type} [bald_input_materialize.Foreign σ]

private theorem recover {v : View σ α} {xs : List α} {ys : List (Loaded σ)}
    (read : ys.mapM DriverLivePopulation.payload = some (files v xs)) :
    ys = (xs.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [List.mapM_cons,Option.bind_eq_some_iff,files] at read
  | cons x xs ih =>
    cases ys with
    | nil => cases read
    | cons y ys =>
      rw [List.mapM_cons] at read
      cases y with
      | Dso _ => cases read
      | Lazy _ => cases read
      | Eager f =>
        change (ys.mapM DriverLivePopulation.payload).bind (fun tail => some (.file f :: tail)) =
          some (.file (v.file x) :: files v xs) at read
        obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp read
        obtain ⟨head,rfl⟩ := List.cons.inj (Option.some.inj eq)
        cases head
        rw [ih rest]
        rfl

variable [bald_input_materialize.Calls σ]
  (worker : H → bald_par.Par) (arena : H → Storage σ)
  (f : Frame H) (n : Names) {flags : DriverQuietReports.Flags}
  (wide : System.Platform.numBits = 64) (gnu : f.ld_lld = false)
  (exe : f.output_kind = .Executable) (silent : DriverQuietReports.Quiet flags)
include wide gnu exe silent

theorem callbacks (v : View σ α) {xs : List α} (direct : Direct v xs)
    (small : xs.length ≤ U32.max) :
    let par := worker f.par
    let storage := arena f.input_context
    let c := DriverLivePopulation.calls v par storage n flags
    let d : Option (Site H α σ) := prepare_link_expanded f (xs.map RawInput.Object)
    Fresh c xs ∧ ∃ ys : alloc.vec.Vec (Loaded σ),
      response v worker arena d = some (ys.val,none) ∧
      ys.val = (xs.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager ∧
      c.materializePreIndexed xs = indexed v par storage ys xs := by
  intro par storage c d
  obtain ⟨ys,res,read,_,index⟩ :=
    DriverLivePopulation.rawDispatch v worker arena n f wide gnu exe silent direct small
  have shape := recover read
  have normal : Ordinary c xs := by
    have h := DriverLivePopulation.normal v par storage n silent direct small
    cases h
    constructor <;> assumption
  refine ⟨⟨normal,?_⟩,ys,res,shape,index⟩
  rw [show c.materializePreIndexed xs = _ from index]
  exact _root_.DriverLoadedObjects.eager v par storage ys xs c.pre shape

variable {T : LinkRoutes.Types} {ε G R D L : Type}
  (v : View σ T.Object)
  {r : Native T ε G (DriverEagerPopulation.Prepared T.Object) R D L}
  {raw : G → Inputs T.Object} {fs : CoreLink.Files} {x : T.Settings} {k : InputKind} {g : G}
  {command : CoreLink.Files → List String → Option (T.Settings × List String)}
  {parse : T.Settings → Nat → String → ByteArray → Option T.Object}
  {stamp : Nat → T.Object → T.Object}
  (unsupported : ε)

local notation "front" => eagerFront (T := T) command parse stamp
local notation "live" => DriverLivePopulation.calls v (worker f.par) (arena f.input_context) n flags
local notation "s" => eagerSites r raw (fun _ => live) unsupported

variable (h : Workers r raw (eagerFront command parse stamp) fs x k g)
  (direct : ∀ a b, parse x 0 "a.o" (first k) = some a →
    parse x 1 "b.o" LinkShared.second = some b → Direct v [stamp 0 a,stamp 1 b])
include h direct

/-- Instantiate the production load on arbitrary surrounding disks. The
raw dispatch sees the very pair returned in the prepared population. -/
theorem load :
    ∃ p a b, parse x 0 "a.o" (first k) = some a ∧
      parse x 1 "b.o" LinkShared.second = some b ∧
      raw g = [⟨"a.o",first k,stamp 0 a⟩,⟨"b.o",LinkShared.second,stamp 1 b⟩] ∧
      (s).load g = .ok p ∧ (s).objects p = (raw g).map Raw.object ∧
      p.files = [stamp 0 a,stamp 1 b] ∧ p.fileIndices = [0,1] ∧
      response v worker arena (prepare_link_expanded f (p.files.map RawInput.Object)) =
        some ((p.files.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager,none) := by
  have ready := fun a b ha hb => callbacks worker arena f n wide gnu exe silent v
    (direct a b ha hb) (by exact show 2 ≤ U32.max by scalar_tac)
  obtain ⟨p,a,b,ha,hb,rows,ok,objs,order,ids⟩ :=
    ordered (c := fun _ => live) (unsupported := unsupported) h
      (fun a b ha hb => (ready a b ha hb).1)
  obtain ⟨ys,res,shape,_⟩ := (ready a b ha hb).2
  refine ⟨p,a,b,ha,hb,rows,ok,objs,order,ids,?_⟩
  rw [order,← shape]
  exact res

theorem joined (u : Caller s) (t : LinkRoutes.Calls T)
    (start : u.run fs argv = (r.expand fs argv).bind (u.expanded fs))
    (next : u.expanded fs g = ((s).load g).bind r.finish)
    (later : ∀ p, (s).load g = .ok p →
      ∃ prep : DriverProductionObserve.Prepared (calls front t) (r.settings g) ((s).objects p),
        Gates s p prep) :
    ∃ e : Execution u (projected s raw front) t fs,
      e.g = g ∧ e.batch = raw g ∧ e.pop.fileIndices = [0,1] ∧
      ∃ a b, parse x 0 "a.o" (first k) = some a ∧
        parse x 1 "b.o" LinkShared.second = some b ∧ e.pop.files = [stamp 0 a,stamp 1 b] :=
  execution h (fun a b ha hb =>
    (callbacks worker arena f n wide gnu exe silent v (direct a b ha hb)
      (show 2 ≤ U32.max by scalar_tac)).1) u t start next later

#print axioms callbacks
#print axioms load
#print axioms joined
end LinkReference.Equivalence.DriverOrderedLoad
