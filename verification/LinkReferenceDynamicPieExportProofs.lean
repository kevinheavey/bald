import LinkReferenceDynamicPieExports

namespace LinkReference.Dynamic.Pie
open Relr.Dynamic

variable {j : Job} {interp : Name × Nat} {ns : List Demand}

/-- Beyond command-line obligations, exactly the active images
contribute public and undefined names. -/
theorem reachable {ds rt : List ByteArray} {scope : Scope}
    (ok : demands ds rt scope = .ok ns) :
    ∃ os, (ds++rt).mapM (fun b => Mixed.image ⟨b,0,none⟩) = .ok os ∧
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

theorem unchanged (h : j.startup = none ∨ publish = true) : select j publish ns = j := by
  rcases h with a | a <;> simp [select,a]

theorem kept (h : j.startup = some interp) (e : Export) :
    e ∈ (select j false ns).exports ↔
      (e ∈ j.exports.take (boundary j) ∧ requested ns e = true) ∨ e ∈ j.exports.drop (boundary j) := by
  simp [select,h]

theorem copyRows (h : j.startup = some interp)
    (count : j.copies.length + (j.copies.flatMap CopySlot.aliases).length ≤ j.exports.length)
    (i : Nat) :
    let x := select j false ns
    x.exports[x.copyIndex i - x.imports.length - 1]? =
      j.exports[j.copyIndex i - j.imports.length - 1]? := by
  let saved := (j.exports.take (boundary j)).filter fun e => requested ns e
  let copies := j.exports.drop (boundary j)
  have len : copies.length = j.copies.length + (j.copies.flatMap CopySlot.aliases).length := by
    simp only [copies,List.length_drop,boundary]
    omega
  have place : select j false ns =
      {j with exports := saved ++ copies,
              privateNames := j.privateNames ++
                ((j.exports.take (boundary j)).filter fun e => !requested ns e).map (·.name)} := by
    simp [select,h,saved,copies]
  dsimp only
  rw [place]
  simp only [Job.copyIndex,List.length_append]
  rw [List.getElem?_append_right (by omega)]
  unfold copies
  rw [List.getElem?_drop]
  congr 1
  simp only [boundary,List.length_drop]
  omega

/-- Flattening regular executable aliases preserves the physical
positions, versions and aliases of every COPY row. -/
theorem finished {out : Job} (h : finish j lld = .ok out) :
    out.exports.length = j.exports.length ∧
    out.exports.drop (boundary j) = j.exports.drop (boundary j) ∧
    out.exports.map (·.name) = j.exports.map (·.name) := by
  unfold finish at h
  split at h
  · cases h; exact ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,h⟩ := Dir.bound h
  cases h
  have len : boundary j ≤ j.exports.length := Nat.sub_le _ _
  simp only [List.length_append,List.length_map,List.length_take,Nat.min_eq_left len]
  refine ⟨by rw [List.length_drop]; omega,?_,?_⟩
  · rw [List.drop_append_of_le_length (by simp [len])]
    simp
  · rw [List.map_append,List.map_map]
    simpa only [List.map_append,Function.comp_def] using congrArg (List.map fun e : Export => e.name)
      (List.take_append_drop (boundary j) j.exports)

end LinkReference.Dynamic.Pie
