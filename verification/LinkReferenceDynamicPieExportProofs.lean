import LinkReferenceDynamicPieExports

namespace LinkReference.Dynamic.Pie
open Relr.Dynamic

variable {ns : List Demand}

/-- Beyond command-line obligations, exactly the active images
contribute public and undefined names. -/
theorem reachable {ds rt : List InputFile} {scope : Scope}
    (ok : demands ds rt scope = .ok ns) :
    ∃ os, (ds++rt).mapM (fun b => Mixed.image b.source) = .ok os ∧
      ∀ n, n ∈ ns ↔ (∃ d ∈ os, Reach (root ds.length os) (nodes os) d.dir.soname ∧
        ∃ s ∈ symbolsOf d.src d.dir d.ver d.raw,
          s.bindLocal = false ∧ (s.defined = false ∨ publicRow s) ∧ n ∈ mentions scope.lld s) ∨
        n ∈ scope.command := by
  unfold demands at ok
  obtain ⟨os,read,ok⟩ := Dir.bound ok
  obtain ⟨live,h,ok⟩ := Dir.bound ok
  cases ok
  refine ⟨os,read,fun n => ?_⟩
  simp only [List.mem_eraseDups,List.mem_append,List.mem_flatMap,List.mem_filter,List.contains_iff_mem,
    (discover_sound h).exact,visible,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',and_assoc]

end LinkReference.Dynamic.Pie
