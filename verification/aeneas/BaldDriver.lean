import BaldJoin
import LinkRoutesMir

/-! Bald's driver makes the link of the stages, whichever route it takes.
[LinkRoutes] names the Rust functions that do the work and proves that a
run of the driver gives what they give in the order of the stages. Here
they become the `Stages` that the join is about. -/
namespace BaldStage
open bald_output_apply_types LinkReference
open CoreLink (Files)
variable {σ : Type} [Foreign σ]

/-- Results that pass between the Rust functions and that no claim mentions. -/
structure Inner where
  (Dropped Shards Edges Winners Marks Classes Bin References Slots Placed Shape Hints : Type)

def Inner.types (i : Inner) (σ : Type) [Foreign σ] : LinkRoutes.Types where
  Files := Files
  Args := List String
  Settings := Settings
  Inputs := List (Sequence.Tree Given)
  Raw := ByteArray × bald_input_origin.Origin
  Object := Parsed σ
  Dropped := i.Dropped
  Shards := i.Shards
  Edges := i.Edges
  Winners := i.Winners
  Binding := Binding σ
  Marks := i.Marks
  Classes := i.Classes
  Bin := i.Bin
  References := i.References
  Slots := i.Slots
  Placed := i.Placed
  Shape := i.Shape
  Sections := Sections
  Addresses := Addresses
  Hints := i.Hints

variable {i : Inner} (c : LinkRoutes.Calls (i.types σ)) (look : Lookup)

def Program.inner (p : Program σ) : LinkRoutes.Program (i.types σ) := ⟨p.settings,p.files,p.binding,p.live⟩

/-- The stages that these functions make up. -/
noncomputable def driven : Stages σ where
  look := look
  arguments := c.openInputs
  extract := c.select
  parse := c.parse
  bind := LinkRoutes.Stage.bind c
  live := LinkRoutes.Stage.live c
  scan p := LinkRoutes.Stage.scan c p.inner
  unwind p := LinkRoutes.Stage.unwind c p.inner
  arrange p _ _ := LinkRoutes.Stage.arrange c p.inner
  assign p _ := LinkRoutes.Stage.assign c p.inner
  extent p := LinkRoutes.Stage.extent c p.inner
  apply p := LinkRoutes.Stage.apply c p.inner
  rewrite p := LinkRoutes.Stage.rewrite c p.inner
  headers p := LinkRoutes.Stage.headers c p.inner
  identify := c.identify

theorem driven_inputs (files : Files) (args : List String) :
    LinkRoutes.Stage.inputs c files args = ((driven c look).inputs files args).map Program.inner := by
  unfold LinkRoutes.Stage.inputs Stages.inputs
  simp only [Option.bind_eq_bind,Option.pure_def,Option.map_bind,Function.comp_def,Option.map_some]
  rfl

theorem driven_link (files : Files) (args : List String) :
    (driven c look).link files args = LinkRoutes.Stage.link c files args := by
  unfold LinkRoutes.Stage.link Stages.link Stages.write
  rw [driven_inputs c look]
  cases (driven c look).inputs files args <;> rfl

/-- This linker is Bald's driver with these functions, whose threads
interleave in some way. For the links that the claim is about, it stays on
the paths of the tables, and nothing outside of the stages fails. -/
def Drives (mix : Nat → List LinkRoutes.Stores → ByteArray) (bald : Linker) : Prop :=
  ∀ files args d, Asks files args d → ∃ r calls s, LinkSchedule.Returns LinkRoutes.table .link r calls ∧
    LinkRoutes.Does c mix files args (LinkRoutes.start c) calls s ∧ .foreign ∉ calls ∧
    bald files args = if r then s.out else none

variable {c look} {mix : Nat → List LinkRoutes.Stores → ByteArray} {bald : Linker}

/-- On each route, the driver gives what the stages give one after the other. -/
theorem drives (faith : ∀ files args d, Asks files args d → LinkRoutes.Faithful c files args)
    (threads : LinkRoutes.Threads mix) (runs : Drives c mix bald) {files args d} (asks : Asks files args d) :
    bald files args = (driven c look).link files args := by
  obtain ⟨r,calls,s,run,does,pure_,out⟩ := runs files args d asks
  obtain ⟨good,bad⟩ := LinkRoutes.driver (faith files args d asks) threads run does
  rw [out,driven_link]
  cases r with
  | true =>
    obtain ⟨b,one,two⟩ := good rfl
    exact one.trans two.symm
  | false => exact (bad rfl pure_).symm

/-- If the functions that the driver calls meet the claims of the stages, Bald
is equivalent to the reference. -/
theorem driver_equivalent (ok : Correct (driven c look))
    (faith : ∀ files args d, Asks files args d → LinkRoutes.Faithful c files args)
    (threads : LinkRoutes.Threads mix) (runs : Drives c mix bald) :
    LinkReference.Equivalence.EquivalentIf (driven c look).Clear bald where
  accepts files args d clear asks linked := by
    rw [drives (look := look) faith threads runs asks]
    exact (join ok).accepts files args d clear asks linked
  refuses files args d clear asks bad := by
    rw [drives (look := look) faith threads runs asks]
    exact (join ok).refuses files args d clear asks bad
  agrees files args d a b clear asks left right := by
    rw [drives (look := look) faith threads runs asks] at right
    exact (join ok).agrees files args d a b clear asks left right

#print axioms drives
#print axioms driver_equivalent
end BaldStage
