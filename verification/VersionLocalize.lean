import SystemLinkResolve
import VersionRuleMatrix

namespace SystemLink.VersionRules
open VersionDecisions

/-- The lookup key can be plain even when the defining symbol spells @@. -/
def written (r : Resolved) (g : Global) : String :=
  match g.owner with
  | .regular f i => r.files[f]!.symbols[i]!.name
  | _ => g.name

def hidden (s : VersionScript) (n : String) : Bool :=
  let version := (splitVersion n).2.map fun v => ⟨letters v,(definedNames n).length == 1,none⟩
  (s.select (letters (splitVersion n).1) version).any (·.hidden)

def revise (r : Resolved) (s : VersionScript) (g : Global) : Global :=
  if !g.own then g else if hidden s (written r g) then {g with visibility := strict g.visibility 2} else g

/-- Include successful --no-undefined-version checks. The map changes neither
the owner nor the names under which it can be found. -/
theorem localize {r t : Resolved} {o : Options} (active : o.versions.active = true)
    (ok : r.localize o = .ok t) :
    t = {r with globals := r.globals.map (revise r o.versions)} := by
  unfold Resolved.localize at ok
  dsimp only at ok
  rw [active] at ok
  split at ok
  · contradiction
  split at ok
  · obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    rfl
  · cases ok
    rfl

theorem row {r t : Resolved} {o : Options} (active : o.versions.active = true)
    (ok : r.localize o = .ok t) {k : Nat} {g : Global} (atKey : r.globals[k]? = some g) :
    t.globals[k]? = some (revise r o.versions g) := by
  rw [localize active ok]
  simp [atKey]

theorem strict_hidden (v : Nat) :
    (strict v 2 == 0 || strict v 2 == 3) = false := by
  simp [strict, Nat.min_def]
  repeat' split
  all_goals omega

/-- For any existing visibility, a local match rules out dynamic export.
A public match cannot promote hidden or internal definitions. -/
theorem visible (s : VersionScript) (r : Resolved) (g : Global) (own : g.own = true) :
    let v := (revise r s g).visibility
    (v == 0 || v == 3) = (!hidden s (written r g) && (g.visibility == 0 || g.visibility == 3)) := by
  cases h : hidden s (written r g) <;> simp [revise,own,h,strict_hidden]

theorem parts : "n@V".splitOn "@" = ["n","V"] := by cbv
theorem aliasParts : "n@@V".splitOn "@" = ["n","","V"] := by cbv

theorem named (lld eg el g l sg sl later d : Bool) :
    hidden (script lld eg el g l sg sl later) (if d then "n@@V" else "n@V") =
      !exports lld d el eg el g l sg sl := by
  have h := congrArg Prod.fst (named_matrix lld eg el g l sg sl later d).1
  cases d <;> simp only [hidden,splitVersion,definedNames,parts,aliasParts,Bool.false_eq_true,
    ↓reduceIte] <;> exact h

theorem plain (lld eg el g l sg sl later : Bool) :
    hidden (script lld eg el g l sg sl later) "n" =
      (decide (classifyWith lld false (if eg then some false else if el then some true else none)
        false g (l || later) later sg sl false = .hide)) := by
  have h := plain_matrix lld eg el g l sg sl later
  have parts' : "n".splitOn "@" = ["n"] := by cbv
  simp only [hidden,splitVersion,parts']
  exact h.1

end SystemLink.VersionRules
