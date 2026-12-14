import RelrDualLoad

/-!
A mixed publication theorem over independent edit and loader schedules.
-/
namespace Relr.Dual

open History Refinement Store FileHistory MappedHistory

/-- A final file can be reopened from nothing but its bytes, the region
bounds and segment and field metadata. The loader discovers its actions
by traversing both tables again in the mapped *virtual* image. -/
structure Result (d : Layouts) (p : Plan) (f : File) : Prop where
  ready : Ready d p f
  cold : scan d f = some ⟨d.left, d.right, Decisions.render 8 false p.relr, p.rela⟩
  mapped : operations d f = some p.actions
  load : ∀ bias ops, ops.Perm p.actions →
    Loaded d f p bias ops ∧ applied d f bias ops = applied d f bias p.actions

theorem result {d : Layouts} {p : Plan} {f : File} (static : Static d) (r : Ready d p f) :
    Result d p f := by
  refine ⟨r, scan_exact r, operations_exact static r, ?_⟩
  intro bias ops perm
  have exactLoad := loaded static r bias perm
  exact ⟨exactLoad, independent exactLoad (loaded static r bias (.refl _))⟩

/-- Arbitrary edit histories can move both tables, switch a target
between implicit and explicit addends, shrink a table to zero and
refuse an edit after processing either table. The entire report log,
cold state, ordered per-byte trace and final byte image are predicted.
Only the initial file is required to be a valid mixed checkpoint. -/
theorem publication {d : Layouts} {p : Plan} {f : File}
    (static : Static d) (r : Ready d p f) (es : List Edit)
    (allowed : ∀ e ∈ es, Allowed d e) :
    let predicted := forecast d p es
    let writes := history d p es
    let final := queue f writes
    Result d predicted.1 final ∧
    predicted.2.length = es.length ∧
    InBounds d.left writes ∧
    (∀ a, final a = (events a writes).getLast?.getD (f a)) ∧
    ∀ schedule, ∃ trace,
      runCold d schedule 0 f es = some ⟨final, predicted.2, trace⟩ ∧
      ∀ a, events a trace = events a writes := by
  obtain ⟨ready, bound, _⟩ := scheduled static r es allowed (fun _ => defaultSchedule (2^21)) 0
  exact ⟨result static ready, log_length _ _ _, bound, last_byte _ _,
    fun schedule => (scheduled static r es allowed schedule 0).2.2⟩

end Relr.Dual
