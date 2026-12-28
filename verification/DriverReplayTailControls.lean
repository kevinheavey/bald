import DriverReplayTail
import DriverExtentExamples

namespace DriverReplayTail.Controls
open DriverWriters DriverExtent.Examples LinkRoutes DriverFreshZeros
open DriverJobJoin (Event joined visible)

-- Three unloaded bytes, five bytes of padding, then four table slices.
def sample : Static where
  plan := ⟨rooms,image 136,fun _ _ => .inputs,144,240⟩
  unloaded := 3
  tail := ⟨⟨#[1]⟩ ++ zeros 23,⟨#[0,102,111,0]⟩,⟨#[0,46,97,0]⟩,zeros 64⟩
  inputs := [(136,⟨#[7,8,9]⟩)]
  frames := []
  notes := []
  elf := zeros 64
  phdr := zeros 56

theorem checked : sample.Checked := by
  refine ⟨valid,?_,by decide,by decide,?_,?_,?_,rfl,rfl,by decide,by decide⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨SystemLink.Stages.LayoutImage.pairs_apart (by decide),
      SystemLink.Stages.LayoutImage.pairs_apart (by decide)⟩
  · intro q m
    have eq : q = (136,⟨#[7,8,9]⟩) := List.mem_singleton.mp m
    subst q
    exact .inr ⟨rfl,by decide,by decide⟩
  all_goals intro q m; contradiction

private def emitJob (i : Nat) (w : Stores) : List Event :=
  (w.map fun x => (i,some x)) ++ [(i,none)]

-- The input job runs between the symbol and string bytes. Headers finish last.
def events := (emitJob 3 sample.tables).take 24 ++ [(1,none)] ++
  emitJob 0 sample.content.inputs ++ [(2,none)] ++
  (emitJob 3 sample.tables).drop 24 ++ emitJob 4 sample.headers

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem complete : joined (DriverJobJoin.jobs sample.queue) events = true := by decide +kernel

theorem result : sample.Result (zeros 240) events :=
  sample.survives checked (mapped_eq (capacity := 256) (touches := [144,239,255])
    (by decide) (by simp)) complete

def writers : Calls types.types := {calls (some 240) with
  contents := fun _ _ _ _ _ => some sample.content
  tables := fun _ _ _ _ _ => some sample.tables
  headers := fun _ _ _ _ _ => some sample.headers}

theorem pipeline : (LinkReference.Equivalence.driven writers).write program () ((),()) =
    some (visible (zeros 240) events) :=
  result.pipeline (i := types) (c := writers) (p := program) (o := ()) (a := ()) ()
    rfl rfl rfl rfl rfl rfl

theorem symbolBytes : (visible (zeros 240) events).extract 144 168 = sample.tail.symbols :=
  result.slices (144,sample.tail.symbols) List.mem_cons_self

theorem stringBytes :
    (DriverThreads.chunks (DriverWriterReplays.dispatch events) sample.plan.size sample.queue).extract 168 172 =
      ⟨#[0,102,111,0]⟩ := by
  rw [result.scheduled]
  exact result.slices (168,sample.tail.strings) (.tail _ List.mem_cons_self)

-- Same lengths, offsets and completion tokens, but one string byte differs.
def changed : Static := {sample with tail := {sample.tail with strings := ⟨#[0,102,112,0]⟩}}

theorem changedChecked : changed.Checked :=
  ⟨checked.layout,checked.files,by decide,by decide,checked.inputs,checked.frames,checked.notes,
    rfl,rfl,by decide,by decide⟩

theorem mismatch : joined (DriverJobJoin.jobs changed.queue) events = false := by decide +kernel

theorem short : ¬ ({sample with plan := {sample.plan with size := 239}} : Static).Checked := by
  intro h
  have bad := h.extent
  revert bad
  decide

#print axioms result
#print axioms pipeline
#print axioms symbolBytes
#print axioms stringBytes
#print axioms changedChecked
#print axioms mismatch
#print axioms short
end DriverReplayTail.Controls
