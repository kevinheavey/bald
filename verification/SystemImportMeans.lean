import SystemImportPlaces

/-! The file is right: it meets each condition of `Means` (`means`). -/
namespace SystemImport
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkReference.Equivalence
open SystemLink.Meaning
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
theorem lone_list {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (a : α) (b : β) (n : Nat) :
    ((Std.HashMap.emptyWithCapacity n : Std.HashMap α β).insert a b).toList = [(a,b)] := by
  have p := Std.HashMap.toList_insert_perm (m := (Std.HashMap.emptyWithCapacity n : Std.HashMap α β)) (k := a) (v := b)
  rw [Std.HashMap.toList_emptyWithCapacity] at p
  exact List.perm_singleton.mp p
attribute [cbv_eval] Std.HashMap.toList_emptyWithCapacity lone_list
theorem ok_listed : case.listed = true := by
  unfold Case.listed
  rw [show case.places.base.size = 2 from by
    change places.base.size = 2
    unfold places; simp [Std.HashMap.size_insert,Std.HashMap.mem_insert]]
  decide_cbv
-- Share the relocation checks between sections and slots.
-- Each section already satisfies the writable check before the joined-section fallback.
-- Leave output names and their comparison folded just for this check.
-- Use the Boolean identities directly so evaluation needs no new equation lemmas.
attribute [local cbv_eval] Bool.true_or Bool.false_or in
attribute [local cbv_opaque] SystemLink.outputName instDecidableEqString Bool.or in
private theorem placed : (case.sections, case.slots) = (true, true) := by decide_cbv
theorem ok_sections : case.sections = true := congrArg Prod.fst placed
theorem ok_apart : case.apart = true := by decide_cbv
theorem ok_required : case.required = true := by decide_cbv
theorem ok_enters : case.enters = true := by decide_cbv
theorem ok_startsAndStops : case.startsAndStops = true := by decide_cbv
theorem ok_routines : case.routines = true := by decide_cbv
theorem ok_ranges : case.ranges = true := by decide_cbv
theorem ok_walked : case.walked = true := by kernel_rfl
theorem ok_edges : case.edges = true := by decide_cbv
theorem ok_applied : case.applied = true := by kernel_rfl
theorem ok_fillable : case.fillable = true := by kernel_rfl
theorem ok_bindable : case.bindable = true := by kernel_rfl
theorem ok_counted : case.counted = true := by decide_cbv
theorem ok_answerable : case.answerable = true := by kernel_rfl
theorem ok_slots : case.slots = true := congrArg Prod.snd placed
theorem ok_unwinds : case.unwinds = true := by kernel_rfl
theorem ok_traceable : case.traceable = true := by kernel_rfl
theorem ok_directory : case.directory = true := by decide_cbv
theorem ok_spelled : case.spelled = true := by decide_cbv
theorem ok_manners : case.manners = true := by kernel_rfl
theorem ok_understood : case.understood = true := by kernel_rfl
theorem ok_anchored : case.anchored = true := by kernel_rfl
theorem ok_featured : case.featured = true := by kernel_rfl
-- Both checks compute the exported names and look up their rows.
private theorem names : (case.exports, case.requests) = (true, true) := by decide_cbv
theorem ok_exports : case.exports = true := congrArg Prod.fst names
theorem ok_requests : case.requests = true := congrArg Prod.snd names
theorem ok_versioned : case.versioned = true := by decide_cbv
theorem ok_aliases : case.aliases = true := by kernel_rfl
theorem ok_hashed : case.hashed = true := by decide_cbv
theorem ok_resolvers : case.resolvers = true := by kernel_rfl
theorem ok_guarded : case.guarded = true := by decide_cbv
theorem ok_headers : case.headers = true := by decide_cbv
theorem ok_stepped : case.stepped = true := by decide_cbv
theorem ok_pages : case.pages = true := by kernel_rfl
theorem all_right : ∀ c ∈ Case.conditions case, c.2 = true := by
  unfold Case.conditions
  simp only [ok_sections,ok_listed,ok_apart,ok_required,ok_enters,ok_startsAndStops,ok_routines,ok_ranges,ok_walked,ok_edges,ok_applied,ok_fillable,ok_bindable,ok_counted,ok_answerable,ok_slots,ok_unwinds,ok_traceable,ok_directory,ok_spelled,ok_manners,ok_understood,ok_anchored,ok_featured,ok_exports,ok_requests,ok_versioned,ok_aliases,ok_hashed,ok_resolvers,ok_guarded,ok_headers,ok_stepped,ok_pages,Bool.and_self]
  decide
/-- The file is right. -/
theorem means : Means program own := by
  refine ⟨[],places,opened,rfl,?_,?_⟩
  · have s : places.startup = image.startup := by decide_cbv
    rw [s,← file_is]; exact opensFile
  · rw [case_is]; exact all_right
end SystemImport
