import DriverPositiveExampleView

/-! Check every condition for these particular layouts, including applied relocations. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate SystemLink.Meaning
open DriverRouteEvidence.Witness (args stateOf j1 job_ given plugged words src o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

attribute [cbv_eval] Std.HashMap.toList_emptyWithCapacity
both_examples
-- Share the checked address lookups across the conditions that traverse the sections.
evaluated present : List (Nat × Nat) := case.present
-- Only the first atom can have a relocation here. Evaluate its changes once,
-- including the PC32 field, and let the kernel check the rest of the list.
evaluated firstChanges : Option (List Case.Change) :=
  case.changes present.head!.2 case.program.atoms[0]!.file (case.data 0)

-- Expose the checked byte table and length without unfolding the opaque file.
theorem bytes_eq : Relr.Elf.bytes case.bytes = fun p => whole >>> (8*p) % 256 := funext file_bytes
theorem near_eq (a n : Nat) : case.near a n = Relr.Mapping.mapRange view.segments length a n := by
  unfold Case.near SystemLink.View.offset
  rw [show case.bytes.size = length from file_size]; rfl

theorem ok_listed : case.listed = true := by
  rw [Case.listed,present_is]
  change (_ == places.base.size) = true
  conv => lhs; rhs; unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]
  kernel_rfl
theorem ok_sections : case.sections = true := by
  have first : present = (0,present.head!.2) :: present.tail := rfl
  rw [Case.sections,present_is,first,List.all_cons]
  simp only [Case.holds,near_eq,Case.copies,bytes_eq,firstChanges_is]
  kernel_rfl
theorem ok_apart : case.apart = true := by
  rw [Case.apart,present_is]
  decide_cbv
theorem ok_required : case.required = true := by
  have noNames : case.options.undefined = [] := rfl
  simp only [Case.required,noNames,List.filterMap_nil,Std.HashSet.ofList_nil,Std.HashSet.contains_empty]
  kernel_rfl
theorem ok_enters : case.enters = true := by decide_cbv
theorem ok_startsAndStops : case.startsAndStops = true := by
  have empty (k : String) : case.places.edge[k]? = none := Std.HashMap.getElem?_emptyWithCapacity
  simp only [Case.startsAndStops,empty]
  kernel_rfl
theorem ok_routines : case.routines = true := by kernel_rfl
theorem ok_ranges : case.ranges = true := by kernel_rfl
theorem ok_walked : case.walked = true := by kernel_rfl
theorem ok_edges : case.edges = true := by kernel_rfl
theorem ok_applied : case.applied = true := by kernel_rfl
theorem ok_fillable : case.fillable = true := by kernel_rfl
theorem ok_bindable : case.bindable = true := by kernel_rfl
theorem ok_counted : case.counted = true := by kernel_rfl
theorem ok_answerable : case.answerable = true := by kernel_rfl
theorem ok_slots : case.slots = true := by
  rw [Case.slots,present_is]
  decide_cbv
theorem ok_unwinds : case.unwinds = true := by
  rw [Case.unwinds,present_is]
  kernel_rfl
theorem ok_traceable : case.traceable = true := by kernel_rfl
theorem ok_directory : case.directory = true := by kernel_rfl
theorem ok_spelled : case.spelled = true := by kernel_rfl
theorem ok_manners : case.manners = true := by kernel_rfl
theorem ok_understood : case.understood = true := by kernel_rfl
theorem ok_anchored : case.anchored = true := by kernel_rfl
theorem ok_featured : case.featured = true := by kernel_rfl
theorem ok_exports : case.exports = true := by kernel_rfl
theorem ok_requests : case.requests = true := by kernel_rfl
theorem ok_versioned : case.versioned = true := by kernel_rfl
theorem ok_aliases : case.aliases = true := by kernel_rfl
theorem ok_hashed : case.hashed = true := by kernel_rfl
theorem ok_resolvers : case.resolvers = true := by kernel_rfl
theorem ok_guarded : case.guarded = true := by
  rw [Case.guarded,present_is]
  kernel_rfl
theorem ok_headers : case.headers = true := by
  simp only [Case.headers,Relr.Elf.number,bytes_eq,near_eq]
  kernel_rfl
theorem ok_stepped : case.stepped = true := by kernel_rfl
theorem ok_pages : case.pages = true := by kernel_rfl
theorem all_right : ∀ c ∈ Case.conditions case, c.2 = true := by
  unfold Case.conditions
  simp only [ok_sections,ok_listed,ok_apart,ok_required,ok_enters,ok_startsAndStops,ok_routines,ok_ranges,ok_walked,ok_edges,ok_applied,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_slots,ok_unwinds,ok_traceable,ok_directory,ok_spelled,ok_manners,ok_understood,ok_anchored,ok_featured,ok_exports,ok_requests,ok_versioned,ok_aliases,ok_hashed,ok_resolvers,ok_guarded,ok_headers,ok_stepped,ok_pages,Bool.and_self]
  decide
end_examples

end LinkReference.Equivalence.DriverPositiveExample
