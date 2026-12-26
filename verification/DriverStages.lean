import ClaimStages
import LinkRoutesMir

/-! Bald's driver is a pipeline of the join, for every kind of output. [LinkRoutes](LinkRoutes.lean) names the Rust functions that do the work
of a link, and proves that each run of the driver gives what they give one after the other. Nothing there depends on the kind of the output. Here
the same functions become a `Pipeline`, and the claim for system links follows for the driver itself. [BaldDriver](aeneas/BaldDriver.lean)
does this for freestanding static links. -/
namespace LinkReference.Equivalence
open CoreLink (Files)
open LinkRoutes (Types Calls Stores Threads Faithful Does table start zeros)
open LinkSchedule (Returns)

/-- The types of the results that pass between the functions of the driver. -/
structure Between where
  (Settings Inputs Raw Object Dropped Shards Edges Winners Binding Marks Classes Bin References Slots Placed Shape Sections Addresses Hints : Type)

def Between.types (i : Between) : Types where
  Files := Files
  Args := List String
  Settings := i.Settings
  Inputs := i.Inputs
  Raw := i.Raw
  Object := i.Object
  Dropped := i.Dropped
  Shards := i.Shards
  Edges := i.Edges
  Winners := i.Winners
  Binding := i.Binding
  Marks := i.Marks
  Classes := i.Classes
  Bin := i.Bin
  References := i.References
  Slots := i.Slots
  Placed := i.Placed
  Shape := i.Shape
  Sections := i.Sections
  Addresses := i.Addresses
  Hints := i.Hints

variable {i : Between} (c : Calls i.types)

/-- The pipeline that the functions of the driver make up. The slots and the layout are those of the last round. `write` also makes the
section headers, symbols and debug information, so only the build ID is left for `finish`. -/
noncomputable def driven : Pipeline (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses) where
  select files args := LinkRoutes.Stage.inputs c files args
  scan p := do
    let _ ← c.undefined p.settings p.files p.binding p.live
    LinkRoutes.Stage.slots c p (LinkRoutes.Stage.last c p)
  place p _ := do return (← LinkRoutes.Stage.arrange c p,← LinkRoutes.Stage.assign c p)
  write p _ l := do
    let image ← LinkRoutes.Stage.apply c p l.1 l.2 (zeros (← LinkRoutes.Stage.extent c p l.1 l.2))
    LinkRoutes.Stage.headers c p l.1 l.2 (← LinkRoutes.Stage.rewrite c p l.1 l.2 image)
  finish p _ b := c.identify p.settings b

theorem driven_link (files : Files) (args : List String) : (driven c).link files args = LinkRoutes.Stage.link c files args := by
  unfold Pipeline.link driven LinkRoutes.Stage.link LinkRoutes.Stage.scan LinkRoutes.Stage.unwind LinkRoutes.Stage.arrange
  dsimp only
  simp only [Option.bind_eq_bind,Option.pure_def]
  cases LinkRoutes.Stage.inputs c files args with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    cases c.undefined p.settings p.files p.binding p.live with
    | none => rfl
    | some _ =>
      cases LinkRoutes.Stage.slots c p (LinkRoutes.Stage.last c p) with
      | none => rfl
      | some t =>
        cases LinkRoutes.Stage.frames c p (LinkRoutes.Stage.last c p) with
        | none => rfl
        | some shape =>
          cases LinkRoutes.Stage.assign c p with
          | none => rfl
          | some a =>
            simp only [Option.bind_some,Option.map_some]
            cases LinkRoutes.Stage.extent c p (c.sections shape) a with
            | none => rfl
            | some n =>
              simp only [Option.bind_some]
              cases LinkRoutes.Stage.apply c p (c.sections shape) a (zeros n) with
              | none => rfl
              | some b =>
                simp only [Option.bind_some]
                cases LinkRoutes.Stage.rewrite c p (c.sections shape) a b <;> rfl

/-- The claim speaks about this command. -/
def MeantFor (inv : Invocation) (files : Files) (args : List String) : Prop := (∃ p, AsksSystemFor inv files args p) ∨ ClashesFor inv files args

/-- `bald` is the driver with these functions, whose threads interleave in some way. For the commands that the claim is about, it stays on
the paths of the tables, whose exits `LinkRoutes.exits` lists. If the command asks for a program, nothing outside of the stages fails. -/
def DrivesFor (inv : Invocation) (mix : Nat → List Stores → ByteArray) (on : Files → List String → Prop) (bald : Linker) : Prop :=
  ∀ files args, on files args → MeantFor inv files args → ∃ r calls s, Returns table .link r calls ∧
    Does c mix files args (start c) calls s ∧ ((∃ p, AsksSystemFor inv files args p) → .foreign ∉ calls) ∧
    bald files args = if r then s.out else none

abbrev Meant := MeantFor .gnu
abbrev Drives := DrivesFor c .gnu

variable {inv : Invocation} {c} {mix : Nat → List Stores → ByteArray} {bald : Linker} {on : Files → List String → Prop}

/-- What the driver returns is what the pipeline returns. -/
theorem drives_some (faith : ∀ files args, on files args → MeantFor inv files args → Faithful c files args) (threads : Threads mix) (runs : DrivesFor c inv mix on bald)
    {files args b} (here : on files args) (meant : MeantFor inv files args) (ok : bald files args = some b) : (driven c).link files args = some b := by
  obtain ⟨r,calls,s,run,does,_,out⟩ := runs files args here meant
  obtain ⟨good,_⟩ := LinkRoutes.driver (faith files args here meant) threads run does
  rw [driven_link]
  cases r with
  | false => rw [out] at ok; cases ok
  | true =>
    obtain ⟨x,one,two⟩ := good rfl
    have : some x = some b := one.symm.trans (by simpa [out] using ok)
    exact two.trans this

theorem drives_asked (faith : ∀ files args, on files args → MeantFor inv files args → Faithful c files args) (threads : Threads mix) (runs : DrivesFor c inv mix on bald)
    {files args p} (here : on files args) (asks : AsksSystemFor inv files args p) : bald files args = (driven c).link files args := by
  obtain ⟨r,calls,s,run,does,pure_,out⟩ := runs files args here (.inl ⟨p,asks⟩)
  obtain ⟨good,bad⟩ := LinkRoutes.driver (faith files args here (.inl ⟨p,asks⟩)) threads run does
  rw [out,driven_link]
  cases r with
  | true =>
    obtain ⟨b,one,two⟩ := good rfl
    exact one.trans two.symm
  | false => exact (bad rfl (pure_ ⟨p,asks⟩)).symm

/-- If the functions that the driver calls meet the claims of the stages, Bald is equivalent to the Lean linker on system links. -/
theorem driver_system {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)} (ok : Correct (driven c) m)
    (faith : ∀ files args, m.on files args → MeantFor m.invocation files args → Faithful c files args) (threads : Threads mix) (runs : DrivesFor c m.invocation mix m.on bald) :
    SystemEquivalentIfFor m.invocation m.on bald where
  accepts files args p here asks linked := by
    rw [drives_asked faith threads runs here asks]
    exact (join ok).accepts files args p here asks linked
  refuses files args here bad := by
    cases out : bald files args with
    | none => rfl
    | some b =>
      have := drives_some faith threads runs here (.inr bad) out
      rw [(join ok).refuses files args here bad] at this
      cases this
  agrees files args p a b here asks left right := by
    rw [drives_asked faith threads runs here asks] at right
    exact (join ok).agrees files args p a b here asks left right

#print axioms driven_link
#print axioms driver_system
end LinkReference.Equivalence
