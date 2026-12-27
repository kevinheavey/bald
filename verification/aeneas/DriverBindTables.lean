import DriverBindTablesWalk
import DriverProductionObserveResolve

/-! The comdat field of Prepared for the ordinary branch. The caller
still supplies the other routes. These masks are the ones before any
legacy linkonce modification, not a translation of dedup_linkonce. -/
open Aeneas Aeneas.Std bald_input_parse ParseReturns
namespace LinkReference.Equivalence.DriverBindTables
open DriverProductionRoot (Raw Inputs)
open DriverProductionRoot.Bald (production Types)
open DriverReadJoin (Reader Contracts command source)
open DriverGnuDomain (Domain argv)
open DriverProductionCarry (Kept)

def inner (i : BaldStage.Inner) := {i with Dropped := Masks}

variable {σ : Type} [Foreign σ] [Calls σ] (r : Reader σ (Kept σ))
  (settings : LinkReference.Command.State → BaldStage.Settings)
  (i : BaldStage.Inner) (tail : LinkRoutes.Calls (Types (inner i) (Kept σ)))

/-- Project only the COMDAT masks and the no-GC complement. The fast
branch can decline, so this adapter cannot serve grouped inputs. -/
def install : LinkRoutes.Calls (Types (inner i) (Kept σ)) :=
  {tail with
    comdat := fun _ us => masks us
    kept := fun (d : Masks) a k =>
      match d.val[a]? with
      | some (some bits) => !bits.val.getD k false
      | _ => true }

abbrev calls := production (source r (command settings)) (install i tail)

variable {disk : CoreLink.Files} {strip : Bool} {paths : List String}

/-- The very list passed to comdat and observed by Ideal.objects. -/
structure Joined (disk : CoreLink.Files) (strip : Bool) (paths : List String)
    (us : Slice (Object σ)) : Prop where
  batch : ∃ raw, DriverReadJoin.Batch r (command settings) (inner i) disk
    (settings (DriverStripParity.state strip paths)) paths raw ∧ us.val = raw.map Raw.object
  objects : LinkRoutes.Ideal.objects (calls r settings i tail) disk (argv strip paths) = some us.val
  pass : Pass us
  comdat : (calls r settings i tail).comdat (settings (DriverStripParity.state strip paths))
    us.val = some (walk us).discarded
  kept : ∀ a k, (calls r settings i tail).kept (walk us).discarded a k = true

theorem gnu [Quiet σ] [QuietTables σ] [QuietClasses σ] (laws : Contracts r)
    (domain : Domain disk (argv strip paths)) (ready : DriverReadJoin.Ready disk paths) :
    ∃ us, Joined r settings i tail disk strip paths us := by
  obtain ⟨raw,read,_,objects,_⟩ :=
    DriverReadJoin.gnu settings r laws (inner i) (install i tail) domain ready
  have h := batch laws domain read
  have fits : (raw.map Raw.object).length ≤ Std.Usize.max := by
    have := h.few
    scalar_tac
  let us := Slice.from (raw.map Raw.object) fits
  have val : us.val = raw.map Raw.object := Slice.from_val _ _
  have pass : Pass us := passOf (by rw [val]; exact h)
  refine ⟨us,⟨raw,read,val⟩,by rw [val]; exact objects,pass,pass.comdat,?_⟩
  intro a k
  change (match (walk us).discarded.val[a]? with
    | some (some bits) => !bits.val.getD k false
    | _ => true) = true
  have none_ := pass.noLoss a
  unfold bald_resolve_walk.maskOf at none_
  cases at_ : (walk us).discarded.val[a]? with
  | none => rfl
  | some mask => cases mask <;> simp [at_] at none_ ⊢

variable {r settings i tail} {us : Slice (Object σ)}

/-- Populate Prepared.comdat without postulating any outcome of the
COMDAT call. Global shards, classification and scheduling remain open. -/
def Joined.prepare (h : Joined r settings i tail disk strip paths us)
    (shards : i.Shards) (classes : i.Classes)
    (globals : tail.globals (settings (DriverStripParity.state strip paths)) us.val = some shards)
    (classify : tail.classify (settings (DriverStripParity.state strip paths)) us.val
      (walk us).discarded = some classes)
    (off : tail.collects (settings (DriverStripParity.state strip paths)) = false)
    (ordinary : tail.overlaps (settings (DriverStripParity.state strip paths)) us.val
      (tail.winners (settings (DriverStripParity.state strip paths)) us.val
        (walk us).discarded shards) = false) :
    DriverProductionObserve.Prepared (calls r settings i tail) (settings (DriverStripParity.state strip paths)) us.val :=
  ⟨shards,(walk us).discarded,classes,globals,h.comdat,classify,off,ordinary⟩

#print axioms gnu
#print axioms Joined.prepare
end LinkReference.Equivalence.DriverBindTables
