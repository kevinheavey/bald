import ShortSeenProofs
import ShortScriptProofs

/-! What the row of an exported name says about it: name, version, binding and visibility. -/
namespace Short
open SystemLink (Key)
open SystemLink.Meaning
open CoreLink (letters ofLetters)

namespace Loaded
variable {c : Case} {moves : Bool}

/-- The version that the Lean linker's rule gives a definition with a plain name, as the short description has it. `noded` says that a script which names a version
has a node for it. -/
theorem script_tag {k : Key} {n : String} {f : Nat} {y : SystemLink.InputSymbol} (def_ : c.link.definition k = some (f,y)) (called : y.name = n)
    (plain : n.splitOn "@" = [n]) (noded : ∀ rule ∈ c.options.versions.select (letters n) none, rule.version ≠ [] → c.options.versions.nodes.isEmpty = false)
    (small : ∀ rule ∈ c.options.versions.select (letters n) none, ∀ a ∈ rule.version, a < 256) :
    shortTag (exportTag c k) = match c.options.versions.select (letters n) none with
      | none => (none,false)
      | some r => (if r.version = [] then none else some (sysvHash r.version,r.version),false) := by
  have link : c.plan.link.definition k = some (f,y) := def_
  have options : c.plan.options = c.options := rfl
  unfold exportTag SystemLink.ownVersion
  simp only [link,called,plain,options]
  cases at_ : c.options.versions.select (letters n) none with
  | none => cases c.options.versions.nodes.isEmpty <;> simp [shortTag]
  | some rule =>
    by_cases none_ : rule.version = []
    · cases c.options.versions.nodes.isEmpty <;> simp [shortTag,none_]
    · have nodes := noded rule at_ none_
      have exact_ : letters (ofLetters rule.version) = rule.version := CoreLink.letters_exact (small rule at_)
      have some_ : (ofLetters rule.version).isEmpty = false := by
        rw [← Bool.not_eq_true,String.isEmpty_iff]
        intro e
        rw [e] at exact_
        exact none_ exact_.symm
      simp [nodes,none_,some_,shortTag,exact_,Option.filter]

/-- **An exported row has the name, version, binding and visibility that the short description asks for.** The definition has a plain name, and the script shows it. -/
theorem exported_text (h : Loaded c moves) (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup) {k : Key} {row : Nat}
    (ok : c.exportsName k row = true) (named : ∀ v ∈ c.view.own, v.2 ≠ []) {n : String} {f : Nat} {y : SystemLink.InputSymbol}
    (def_ : c.link.definition k = some (f,y)) (called : y.name = n) (plain : n.splitOn "@" = [n]) (split : splitName (letters n) = (letters n,none))
    (noded : ∀ rule ∈ c.options.versions.select (letters n) none, rule.version ≠ [] → c.options.versions.nodes.isEmpty = false)
    (small : ∀ rule ∈ c.options.versions.select (letters n) none, ∀ a ∈ rule.version, a < 256) {x : Inputs} {r : Request} {kind : Nat}
    (own : ownDefinition x (letters n) = some (kind,letters n)) (seen : visibility x (letters n) = c.plan.visibility k) (open_ : c.plan.visibility k = 0 ∨ c.plan.visibility k = 3)
    (scripted : tagged r (letters n) = match c.options.versions.select (letters n) none with
      | none => some (none,false)
      | some r => if r.hidden = true then none else some (if r.version = [] then none else some (sysvHash r.version,r.version),false))
    (shown : ∀ rule ∈ c.options.versions.select (letters n) none, rule.hidden = false) : let q := nameRow c.bytes row
    q.name = (splitName (letters n)).1 ∧ some (q.version,q.hidden) = offers x r (letters n) ∧ q.bind = y.binding ∧ q.visibility = visibility x (letters n) ∧ q.place ≠ 0 := by
  obtain ⟨e,_⟩ := h.exported_row ok
  have version := h.exported_version same once ok named
  have base : (SystemLink.splitVersion n).1 = n := by unfold SystemLink.splitVersion; rw [plain]
  have facts : Loaded.defined c k = (n,y.binding,y.kind,y.size) := by unfold Loaded.defined; rw [def_]; simp only [called,base]
  refine ⟨?_,?_,?_,?_,e.place⟩
  · rw [e.name,facts,split]
  · rw [version,script_tag def_ called plain noded small]
    unfold offers
    rw [ite_eq_left (by rw [seen]; exact open_),own]
    dsimp only [Option.bind]
    rw [scripted]
    cases at_ : c.options.versions.select (letters n) none with
    | none => rfl
    | some rule =>
      dsimp only
      rw [show rule.hidden = false from shown rule at_]
      rfl
  · rw [e.bind,facts]
  · rw [e.visibility,seen]
    rcases open_ with o | o <;> rw [o]

end Loaded
end Short
