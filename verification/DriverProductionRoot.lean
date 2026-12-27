import DriverStages
import DirectInputOrderSlots

/-! Direct, eager input occurrences for the GNU driver. In expand_inputs the
worker has already parsed the object and assigned its origin. The later
materializer reuses it. Keep the disk observation until that handoff.

This module is independent of the generated crate names. Take T to be
BaldStage.Inner.types i σ: Settings is then BaldStage.Settings, Object is
BaldStage.Parsed σ (including the relocation rows), and Binding, Sections
and Addresses are the BaldStage views. Nothing depends on an archive tree
or on the old freestanding Raw representation. -/
namespace LinkReference.Equivalence.DriverProductionRoot
open CoreLink (Files)
open LinkRoutes (Types Calls)
open DirectInputOrder (Index expandInputs)

abbrev Settings (T : Types) := T.Settings
abbrev Object (T : Types) := T.Object

/-- Position in the list is the file ID. Equal paths need not have equal origins. -/
structure Raw (α : Type) where
  path : String
  bytes : ByteArray
  object : α

abbrev Inputs (α : Type) := List (Raw α)

def between (T : Types) : Between :=
  ⟨Settings T, Inputs (Object T), Raw (Object T), Object T,
   T.Dropped, T.Shards, T.Edges, T.Winners, T.Binding, T.Marks, T.Classes,
   T.Bin, T.References, T.Slots, T.Placed, T.Shape, T.Sections, T.Addresses, T.Hints⟩

abbrev Program (T : Types) := LinkRoutes.Program (between T).types

variable {T : Types}

/-- Only two operations are needed before the direct handoff. The command
must return direct operands in argv order. The worker sees the original
operand index even if a larger file ran first. Its result includes origin. -/
structure Front (T : Types) where
  command : Files → List String → Option (Settings T × List String)
  eager : Settings T → Nat → String → ByteArray → Option (Object T)

variable (front : Front T) (tail : Calls T)

def worker (disk : Files) (x : Settings T) (paths : List String) (i : Index paths) :
    Option (Raw (Object T)) := do
  let path := paths.get i
  let b ← disk.read path
  return ⟨path,b,← front.eager x i.val path b⟩

def expand (disk : Files) (x : Settings T) (paths : List String) : Option (Inputs (Object T)) :=
  (List.finRange paths.length).mapM (worker front disk x paths)

/-- The indexed Once drain equals the sequential expansion, including
failure. No injectivity or order assumption about the workers. -/
theorem scheduled (disk : Files) (x : Settings T) (paths : List String)
    (order : List (Index paths)) (all : ∀ i, i ∈ order) :
    expandInputs (worker front disk x paths) order = expand front disk x paths := by
  unfold expandInputs expand
  congr 1
  funext i
  rw [DirectInputOrder.filled,ite_eq_left (all i)]

def openInputs (disk : Files) (args : List String) : Option (Settings T × Inputs (Object T)) := do
  let (x,paths) ← front.command disk args
  (expand front disk x paths).map (x,·)

/-- Only the three entrance functions are replaced. On this slice every
unit is direct and live at materialization. No parsing or disk access in
select or parse. All downstream functions come from the same caller. -/
def calls : Calls (between T).types :=
  { tail with
    openInputs := openInputs (T := T) front
    select := fun _ _ us => some us
    parse := fun u => some u.object }

/-- Downstream stages can consume the original program type without a
conversion of the objects, binding, or live mask. -/
def program (p : Program T) : LinkRoutes.Program T :=
  ⟨p.settings,p.files,p.binding,p.live⟩

def view (p : LinkRoutes.Program T) : Program T :=
  ⟨p.settings,p.files,p.binding,p.live⟩

theorem roundTrip (p : Program T) : view (program p) = p := rfl

theorem materialized (us : Inputs (Object T)) :
    us.mapM (calls front tail).parse = some (us.map Raw.object) := by
  change us.mapM (fun u => some u.object) = _
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.mapM_cons,ih]; rfl

variable {disk : Files} {args paths : List String} {x : Settings T} {us : Inputs (Object T)}

theorem opened (cmd : front.command disk args = some (x,paths)) :
    (calls front tail).openInputs disk args = (expand front disk x paths).map (x,·) := by
  change openInputs front disk args = _
  unfold openInputs
  rw [cmd]
  rfl

theorem objects (cmd : front.command disk args = some (x,paths)) :
    LinkRoutes.Ideal.objects (calls front tail) disk args =
      (expand front disk x paths).map (List.map Raw.object) := by
  unfold LinkRoutes.Ideal.objects LinkRoutes.Ideal.raw LinkRoutes.Ideal.command
  rw [opened front tail cmd]
  cases expand front disk x paths with
  | none => rfl
  | some units => exact materialized front tail units

/-- The first residual after expansion is binding. In particular a duplicate
can fail here without any successful reference choice or live report. -/
theorem inputs (cmd : front.command disk args = some (x,paths))
    (batch : expand front disk x paths = some us) (off : tail.collects x = false) :
    (driven (i := between T) (calls front tail)).select disk args =
      (do
        let files := us.map Raw.object
        let d ← tail.comdat x files
        let g ← tail.globals x files
        let b ← tail.bind x files d (tail.winners x files d g)
        return (⟨x,files,b,tail.kept d⟩ : Program T)) := by
  change LinkRoutes.Stage.inputs (calls front tail) disk args = _
  unfold LinkRoutes.Stage.inputs
  rw [opened front tail cmd,batch]
  change (do
    let files ← us.mapM (calls front tail).parse
    let b ← LinkRoutes.Stage.bind (calls front tail) x files
    let live ← LinkRoutes.Stage.live (calls front tail) x files b
    return (⟨x,files,b,live⟩ : Program T)) = _
  rw [materialized]
  change (do
    let b ← LinkRoutes.Stage.bind tail x (us.map Raw.object)
    let live ← LinkRoutes.Stage.live tail x (us.map Raw.object) b
    return (⟨x,us.map Raw.object,b,live⟩ : Program T)) = _
  unfold LinkRoutes.Stage.bind LinkRoutes.Stage.live
  rw [off]
  dsimp only
  cases tail.comdat x (us.map Raw.object) <;> simp [Option.bind_assoc] <;> rfl

#print axioms scheduled
#print axioms roundTrip
#print axioms materialized
#print axioms opened
#print axioms objects
#print axioms inputs
end LinkReference.Equivalence.DriverProductionRoot
