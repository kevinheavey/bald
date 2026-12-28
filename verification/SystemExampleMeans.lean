import SystemExamplePlaces

/-! The file is right: it meets each condition of `Means` (`means`). -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [cbv_eval] Std.HashMap.toList_emptyWithCapacity
-- Share the checked address lookups across the conditions that traverse the sections.
private theorem present_is : case.present =
    [(0,4096),(1,12312),(2,12320),(3,4097),(4,12313),(5,12321),(6,12328)] := by cbv
-- Expose the checked byte table and length without unfolding the opaque file.
private theorem bytes_eq : Relr.Elf.bytes case.bytes = fun p => whole >>> (8*p) % 256 := funext file_bytes
private theorem near_eq (a n : Nat) : case.near a n = Relr.Mapping.mapRange view.segments length a n := by
  unfold Case.near SystemLink.View.offset
  rw [show case.bytes.size = length from file_size]; rfl

theorem ok_listed : case.listed = true := by
  rw [Case.listed,present_is]
  change (_ == places.base.size) = true
  conv => lhs; rhs; unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]
  kernel_rfl
theorem ok_sections : case.sections = true := by
  rw [Case.sections,present_is]
  simp only [Case.holds,near_eq,Case.copies,bytes_eq]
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
theorem ok_routines : case.routines = true := by decide_cbv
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
theorem ok_spelled : case.spelled = true := by
  simp only [Case.spelled,near_eq,bytes_eq]
  kernel_rfl
theorem ok_manners : case.manners = true := by kernel_rfl
theorem ok_understood : case.understood = true := by kernel_rfl
theorem ok_anchored : case.anchored = true := by kernel_rfl
theorem ok_featured : case.featured = true := by kernel_rfl
theorem ok_exports : case.exports = true := by kernel_rfl
theorem ok_requests : case.requests = true := by kernel_rfl
theorem ok_versioned : case.versioned = true := by decide_cbv
theorem ok_aliases : case.aliases = true := by kernel_rfl
theorem ok_hashed : case.hashed = true := by decide_cbv
theorem ok_resolvers : case.resolvers = true := by kernel_rfl
theorem ok_guarded : case.guarded = true := by
  rw [Case.guarded,present_is]
  kernel_rfl
theorem ok_headers : case.headers = true := by
  simp only [Case.headers,Relr.Elf.number,bytes_eq,near_eq]
  kernel_rfl
theorem ok_stepped : case.stepped = true := by
  rw [Case.stepped,present_is]
  kernel_rfl
theorem ok_pages : case.pages = true := by kernel_rfl
theorem all_right : ∀ c ∈ Case.conditions case, c.2 = true := by
  unfold Case.conditions
  simp only [ok_sections,ok_listed,ok_apart,ok_required,ok_enters,ok_startsAndStops,ok_routines,ok_ranges,ok_walked,ok_edges,ok_applied,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_slots,ok_unwinds,ok_traceable,ok_directory,ok_spelled,ok_manners,ok_understood,ok_anchored,ok_featured,ok_exports,ok_requests,ok_versioned,ok_aliases,ok_hashed,ok_resolvers,ok_guarded,ok_headers,ok_stepped,ok_pages,Bool.and_self]
  decide
/-- The file is right. -/
theorem means : Means program own := by
  refine ⟨[],places,opened,rfl,?_,?_⟩
  · have s : places.startup = image.startup := by kernel_rfl
    rw [s,← file_is]; exact opensFile
  · rw [case_is]; exact all_right
end SystemExample
