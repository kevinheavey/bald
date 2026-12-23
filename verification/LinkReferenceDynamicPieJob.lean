import LinkReferenceDynamicPieExports

/-! The exports of the older description of a link. `SystemLinkChosenProofs` has
the same results for planned images. -/
namespace LinkReference.Dynamic.Pie
open Relr.Dynamic

def boundary (j : Job) :=
  j.exports.length - (j.copies.length + (j.copies.flatMap CopySlot.aliases).length)

/-- Calls to regular PIE definitions already bind locally. Keep the
complete COPY suffix in place after the selected regular exports so
that the primary rows still carry the right relocation indices. -/
def select (j : Job) (publish : Bool) (required : List Demand) :=
  if j.startup.isNone || publish then j else
    let regular := j.exports.take (boundary j)
    let kept := regular.filter (fun e => requested required e)
    let rest := regular.filter (fun e => !requested required e)
    {j with
      exports := kept ++ j.exports.drop (boundary j)
      privateNames := j.privateNames ++ rest.map (·.name)}

/-- With no executable version script LLD publishes regular rows
without a version. COPY storage still carries its Verneed index. -/
def finish (j : Job) (lld : Bool) : Except String Job := do
  if j.startup.isNone || !lld then return j
  let regular := j.exports.take (boundary j)
  Relr.Elf.need (decide (regular.map (·.name)).Nodup) "ambiguous unversioned executable export"
  return {j with exports := regular.map (fun e => {e with version := none}) ++
    j.exports.drop (boundary j)}

def prepare (j : Job) (direct runtime : List InputFile) (publish : Bool)
    (scope : Scope := {}) : Except String Job := do
  if j.startup.isNone || publish then return ← finish j scope.lld
  finish (select j publish (← demands direct runtime scope)) scope.lld

variable {j : Job} {interp : Name × Nat} {ns : List Demand}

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
