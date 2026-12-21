import UnresolvedFlags
import CliText

/-! Parse the winning spelling before applying the allow override.
An invalid operand survives for the diagnostic, even with allow set. -/
open Aeneas Aeneas.Std Result unresolved
namespace Wasm.Undefined

abbrev Answer := core.result.Result Policy Str

def recognized (s : Str) : Prop :=
  CliText.bytes s ∈ [CliText.bytes (toStr "report-all"),CliText.bytes (toStr "ignore-all"),
    CliText.bytes (toStr "import-dynamic")]

def selected (q : Requests) : Policy :=
  ⟨if q.allow || q.symbols == some (toStr "ignore-all") then .Ignore
   else if q.symbols == some (toStr "import-dynamic") then .ImportDynamic
   else if q.warn then .Warn else .Error,
   q.allow || q.import⟩

def verdict (q : Requests) : Answer :=
  match q.symbols with
  | none => .Ok (selected q)
  | some s =>
    if s = toStr "report-all" ∨ s = toStr "ignore-all" ∨ s = toStr "import-dynamic"
    then .Ok (selected q) else .Err s

theorem allowed (s : Str) :
    recognized s ↔ s = toStr "report-all" ∨ s = toStr "ignore-all" ∨ s = toStr "import-dynamic" := by
  simp [recognized, CliText.same]

theorem resolve (q : Requests) :
    query q = ok (verdict q) := by
  obtain ⟨word,w,a,i⟩ := q
  cases word with
  | none => cases w <;> cases a <;> cases i <;> simp [query,Requests.resolve,verdict,selected]
  | some s =>
    have different : toStr "report-all" ≠ toStr "ignore-all" ∧
        toStr "report-all" ≠ toStr "import-dynamic" := by
      simp only [Ne, CliText.same]; decide +kernel
    simp only [query,Requests.resolve,verdict,core.str.traits.PartialEqStr.eq,
      bind_ok,decide_eq_true_eq,ite_or,selected,Bool.or_eq_true,beq_iff_eq,Option.some.injEq]
    split
    · subst s
      simp only [different.1,different.2,ite_false]
      cases w <;> cases a <;> cases i <;> simp_all
    split
    · cases a <;> cases i <;> simp_all
    split
    · cases a <;> cases i <;> simp_all
    · rfl

theorem bad (q : Requests) (s : Str) :
    query q = ok (.Err s) ↔ q.symbols = some s ∧ ¬ recognized s := by
  rw [resolve,allowed,verdict]
  cases q.symbols with
  | none => simp
  | some t =>
    dsimp only
    by_cases h : t = s
    · subst t; split <;> simp_all
    · split <;> simp [h]

theorem good (q : Requests) :
    query q = ok (.Ok (selected q)) ↔ ∀ s, q.symbols = some s → recognized s := by
  rw [resolve,verdict]
  cases q.symbols with
  | none => simp
  | some s => dsimp only; split <;> simp_all [allowed]

#print axioms allowed
#print axioms resolve
#print axioms bad
#print axioms good

end Wasm.Undefined
