import DriverNoInterpreterSettings
import SelectionStage

/-! Only the exports comparison. A static executable has no required
dynamic definitions. The linker may still publish image and section
boundaries. Keep the full export key, including version and hidden bit. -/
namespace DriverExportFit
open Std SystemLink SystemLink.Meaning SystemLink.Stages

variable {p : Selection} {c : Chosen} {x : Export}

theorem discrepancy :
    x ∈ c.misexported p ↔
      (x ∈ (exported p.options p.link).map (Chosen.exportOf p) ∧ x ∉ c.exports) ∨
      (x ∈ c.exports ∧ x ∉ (exportable p.options p.link).map (Chosen.exportOf p) ∧
        Chosen.incidental p x = false) := by
  simp [Chosen.misexported,HashSet.mem_toList,HashSet.mem_ofList,
    HashSet.contains_eq_false_iff_not_mem]

/-- This also covers incidental copy aliases and non-allocated input
symbols when the actual selection witnesses them. -/
theorem static_discrepancy (fixed : p.options.static = true) :
    x ∈ c.misexported p ↔ x ∈ c.exports ∧ Chosen.incidental p x = false := by
  simp [discrepancy,exported,exportable,exportedFor,fixed]

theorem no_exports (fixed : p.options.static = true) (empty : c.exports = {}) :
    c.misexported p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x
  simp [static_discrepancy fixed,empty]

/-- Construct optional rows from requested image limits, section names
and version labels. No reference export list or comparison is consulted. -/
def boundaries (names sections versions : List String) : List Export :=
  (limits.filter names.contains).map (·,none) ++
  sections.flatMap (fun s => [("__start_" ++ s,none),("__stop_" ++ s,none)]) ++
  versions.map (fun v => (v,some (v,false)))

theorem allowed (p : Selection) {names sections versions}
    (mem : x ∈ boundaries names sections versions) : Chosen.incidental p x = true := by
  simp only [boundaries,List.mem_append,List.mem_map,List.mem_filter,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((⟨n,⟨h,_⟩,rfl⟩ | ⟨s,_,rfl | rfl⟩) | ⟨v,_,rfl⟩)
  · simp [Chosen.incidental,h]
  · have h : ("__start_" ++ s).startsWith "__start_" = true := by simp
    simp [Chosen.incidental,h]
  · have h : ("__stop_" ++ s).startsWith "__stop_" = true := by simp
    simp [Chosen.incidental,h]
  · simp [Chosen.incidental]

theorem constructed (fixed : p.options.static = true) (names sections versions : List String)
    (rows : c.exports = .ofList (boundaries names sections versions)) :
    c.misexported p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x bad
  obtain ⟨mem,no⟩ := (static_discrepancy fixed).mp bad
  rw [rows,HashSet.mem_ofList,List.contains_iff_mem] at mem
  exact Bool.noConfusion ((allowed p mem).symm.trans no)

/-- Follow the executable job through actual program selection. Growth
does not require any additional dynamic exports. -/
theorem program {j : LinkReference.Command.Job} {disk : CoreLink.Files}
    (kind : j.kind = .executable)
    (run : (LinkReference.System.program j : CoreLink.Snapshot _).run disk = .ok p)
    (extra : List Section) (names sections versions : List String)
    (rows : c.exports = .ofList (boundaries names sections versions)) :
    c.misexported (p.grown extra) = [] :=
  constructed (DriverNoInterpreter.program_static (p := p) kind run) names sections versions rows

end DriverExportFit
