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
theorem ok_listed : case.listed = true := by
  unfold Case.listed
  change (_ == places.base.size) = true
  conv => lhs; rhs; unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]
  decide_cbv
theorem ok_sections : case.sections = true := by decide_cbv
theorem ok_apart : case.apart = true := by decide_cbv
theorem ok_required : case.required = true := by decide_cbv
theorem ok_enters : case.enters = true := by decide_cbv
theorem ok_startsAndStops : case.startsAndStops = true := by decide_cbv
theorem ok_routines : case.routines = true := by decide_cbv
theorem ok_ranges : case.ranges = true := by decide_cbv
theorem ok_walked : case.walked = true := by decide_cbv
theorem ok_edges : case.edges = true := by decide_cbv
theorem ok_applied : case.applied = true := by decide_cbv
theorem ok_fillable : case.fillable = true := by decide_cbv
theorem ok_bindable : case.bindable = true := by decide_cbv
theorem ok_counted : case.counted = true := by decide_cbv
theorem ok_answerable : case.answerable = true := by decide_cbv
theorem ok_slots : case.slots = true := by decide_cbv
theorem ok_unwinds : case.unwinds = true := by decide_cbv
theorem ok_traceable : case.traceable = true := by decide_cbv
theorem ok_directory : case.directory = true := by decide_cbv
theorem ok_spelled : case.spelled = true := by decide_cbv
theorem ok_manners : case.manners = true := by decide_cbv
theorem ok_understood : case.understood = true := by decide_cbv
theorem ok_anchored : case.anchored = true := by decide_cbv
theorem ok_featured : case.featured = true := by decide_cbv
theorem ok_exports : case.exports = true := by decide_cbv
theorem ok_requests : case.requests = true := by decide_cbv
theorem ok_versioned : case.versioned = true := by decide_cbv
theorem ok_aliases : case.aliases = true := by decide_cbv
theorem ok_hashed : case.hashed = true := by decide_cbv
theorem ok_resolvers : case.resolvers = true := by decide_cbv
theorem ok_guarded : case.guarded = true := by decide_cbv
theorem ok_headers : case.headers = true := by decide_cbv
theorem ok_stepped : case.stepped = true := by decide_cbv
theorem ok_pages : case.pages = true := by decide_cbv
theorem all_right : ∀ c ∈ Case.conditions case, c.2 = true := by
  unfold Case.conditions
  simp only [ok_sections,ok_listed,ok_apart,ok_required,ok_enters,ok_startsAndStops,ok_routines,ok_ranges,ok_walked,ok_edges,ok_applied,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_slots,ok_unwinds,ok_traceable,ok_directory,ok_spelled,ok_manners,ok_understood,ok_anchored,ok_featured,ok_exports,ok_requests,ok_versioned,ok_aliases,ok_hashed,ok_resolvers,ok_guarded,ok_headers,ok_stepped,ok_pages,Bool.and_self]
  decide
end_examples

end LinkReference.Equivalence.DriverPositiveExample
