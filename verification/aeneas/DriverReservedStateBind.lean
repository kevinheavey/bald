import DriverReservedState
import DriverReservedStateCases
import DriverReservedStateTrace
import DriverReservedStateCaller

/-! The interface at resolution::run's _264, between script edits and
diagnosis. Compile against the clean elf-reserved-symbols catalog output
and the two control extractions specified in the imported modules, in
each mode. The control modules also use control/ControlChunks and
control/ControlContract. No theorem here establishes the preceding
resolution steps or the reachability of this call. -/
open Aeneas Aeneas.Std Result bald_elf_reserved_symbols Observe.Contract
namespace LinkReference.Equivalence.DriverReservedState
open bald_input_types (ObjectFile)
open bald_resolve_types (Resolution)

section
variable {σ : Type} [Foreign σ]

/-- _1 is the mutable Resolution. _2 is the caller's unshortened _21
slice, read only at e_machine. _6 is _9.relocatable. The projection
fails on a read of any omitted argument. -/
def bindAt (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (relocatable : Bool) :=
  bindTrace r (files.val.map fun f => f.e_machine.val)
    bald_elf_types.EM_AARCH64.val relocatable

theorem bind_x86 (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (first : ObjectFile (σ := σ)) (head : files.val.head? = some first)
    (machine : first.e_machine = 62#u16) (relocatable : Bool) :
    bindAt r files relocatable = some (.ok r) := by
  have tag := (first_x86 files first head machine).2.1
  unfold bindAt
  rw [arm_machine]
  cases h : files.val with
  | nil => simp [h] at head
  | cons f fs =>
    simp [h] at head
    subst f
    rw [List.map_cons, tag, bald_elf_types.EM_X86_64]
    exact x86_trace r _ relocatable

/-- AArch64 is a boundary control. The trace stops at the block
containing lookup_gidx and makes no claim about its result. -/
theorem reaches_lookup (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (first : ObjectFile (σ := σ)) (head : files.val.head? = some first)
    (machine : first.e_machine = 183#u16) :
    bindAt r files false = some .lookup := by
  unfold bindAt
  rw [arm_machine]
  cases h : files.val with
  | nil => simp [h] at head
  | cons f fs =>
    simp [h] at head
    subst f
    rw [List.map_cons, machine]
    exact arm_trace r _

/-- Only Ok supplies Continue. The caller reads the same ld_lld field
for bind and for the switch. The window ends at the first shared borrow
of _264 for diagnostic policy. -/
def afterMarkers (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (lld shared relocatable : Bool) : Option (Resolution (σ := σ)) := do
  let .ok post ← bindAt r files relocatable | none
  let blocks ← execute window (answers lld shared relocatable) 11 467
  guard (blocks == [467,468,469,470,471,472])
  return post

theorem non_lld (r : Resolution (σ := σ)) (files : Slice (ObjectFile (σ := σ)))
    (first : ObjectFile (σ := σ)) (head : files.val.head? = some first)
    (machine : first.e_machine = 62#u16) (shared relocatable : Bool) :
    CallerArguments ∧ CallerResult ∧
    Trace window (answers false shared relocatable) 467 [467,468,469,470,471,472] ∧
    afterMarkers r files false shared relocatable = some r ∧
    (afterMarkers r files false shared relocatable).map (·.globals) = some r.globals ∧
    (afterMarkers r files false shared relocatable).map (·.file_globals) = some r.file_globals := by
  have same : afterMarkers r files false shared relocatable = some r := by
    unfold afterMarkers
    rw [bind_x86 r files first head machine]
    rfl
  rw [same]
  exact ⟨caller_arguments, caller_result, caller_gnu shared relocatable, rfl, rfl, rfl⟩

end

/- Concrete witnesses to the hypotheses on the projected state, not a
claim that these values arose from parsing a particular ELF file. -/
section
open DriverReservedStateCases

private def object (machine : Std.U16) : ObjectFile (σ := World) := by
  repeat' first
  | exact none
  | exact false
  | exact 0#usize
  | exact 0#u64
  | exact 0#u32
  | exact machine
  | exact ()
  | exact Array.repeat _ 0#u32
  | exact .from [] (by simp)
  | constructor!

private def sample : Resolution (σ := World) := { state with
  globals := .from [⟨(() : Unit), 0#u32, .WeakUndef, 0#u8, 0#u8, 0#u8, 0#u8,
    .None, false, false, 0#u8⟩] (by simp; scalar_tac)
  file_globals := .from [.from [0#u32] (by simp; scalar_tac)] (by simp; scalar_tac)
  has_common := true }

private def input (m : Std.U16) : Slice (ObjectFile (σ := World)) :=
  .from [object m] (by simp; scalar_tac)

theorem populated :
    afterMarkers sample (input 62#u16) false false false = some sample ∧
    bindAt sample (input 183#u16) false = some .lookup :=
  ⟨(non_lld sample (input 62#u16) (object 62#u16) rfl rfl false false).2.2.2.1,
   reaches_lookup sample (input 183#u16) (object 183#u16) rfl rfl⟩

end

#print axioms populated
#print axioms bind_x86
#print axioms reaches_lookup
#print axioms non_lld
end LinkReference.Equivalence.DriverReservedState
