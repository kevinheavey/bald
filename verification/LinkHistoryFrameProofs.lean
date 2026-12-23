import Lean
import LinkHistoryFrameEdits
import LinkReferencePackedStorage

namespace LinkHistoryFrames
open Lean LinkObjects LinkObjects.Observed LinkReference LinkPlan Relr.Elf Relr.Mapping

/-- Recover the actual file bytes at both placements. This includes
padding inside a function and bytes skipped by every native store. -/
theorem Agreement.read {p file s} (h : Agreement p file s) {x : Part}
    (live : x ∈ s.job.parts) (text : x.block.id ≠ s.frame.block.id) {i} (inside : i < x.size) :
    let a := atId s.bases x.block.id
    let b := atId (layout s.job) x.block.id
    a.address+i+entry s.fresh = b.address+i+entry file ∧
    offsetOf (segments file) (a.address+i) = some (a.file+i) ∧
    offsetOf (segments s.fresh) (b.address+i) = some (b.file+i) ∧
    bytes file (a.file+i) = bytes s.fresh (b.file+i) := by
  obtain ⟨_,done,_,encoded,_,_⟩ := Arch.linked h.linked
  cases Except.ok.inj (done.symm.trans h.planned)
  have mapped := (Arch.acceptable h.planned (Runtime.Image.correct encoded)).2.1
  have a := input_stored h.mapped live i inside
  have b := input_stored mapped live i inside
  obtain ⟨data,_,shift,mem⟩ := h.text x live text
  simp only [data,Bool.false_eq_true,ite_false] at a b
  have read := congrArg (fun xs : List (Option Nat) => xs[i]?) mem
  simp only [memory,List.getElem?_map,List.getElem?_range inside,Option.map_some,
    Option.some.injEq,a.2,b.2] at read
  exact ⟨by omega,a.1,b.1,read⟩

/-- The same edit both implements the preceding-output store plan and
answers queries like the fresh link at each instruction offset. The
repaired file is the same program as the fresh link. -/
theorem publication {old final pre post r k plan file repaired}
    (ok : replay old (pre ++ .publish r k plan file repaired :: post) = .ok final) :
    Produced (pre.foldl advance old) k plan file ∧
    ∃ p s, prepare r = .ok p ∧ Agreement p file s ∧ fresh r = .ok s.fresh ∧
      LinkFinish.Extends s.fresh repaired := by
  cases at_edit ok with
  | publish input writes agree same =>
    refine ⟨writes,_,_,input,agree,?_,same⟩
    simp only [fresh,input,Except.bind,agree.linked]

run_cmd do
  for thm in [``publication, ``at_edit, ``sound, ``Agreement.read, ``Agreement.lookup,
      ``directory_checked] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {thm}"

end LinkHistoryFrames
