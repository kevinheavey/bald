import MachoLinkInputs

/-! Which library a name comes from in the Lean linker, by all libraries that have it. -/
namespace MachoLink
open Std

/-- The libraries that have a name, one after the other. -/
def provided (known : Option Offered) (es : List Offered) : Option Offered := es.foldl (fun k e => some (Inputs.provide k e)) known

theorem folded (n : String) : ∀ (es : List (String × Offered)) (m : HashMap String Offered),
    (es.foldl (fun out (name,e) => out.insert name (Inputs.provide out[name]? e)) m)[n]? = provided m[n]? ((es.filter (·.1 == n)).map (·.2))
  | [], _ => rfl
  | (k,e) :: es, m => by
    rw [List.foldl_cons,folded n es]
    by_cases h : k = n
    · subst h; simp [provided]
    · simp [h,HashMap.getElem?_insert]

/-- **Where a name comes from.** -/
theorem offered_is (x : Inputs) (loader : List (String × Offered)) (n : String) :
    (x.offered loader)[n]? = provided (HashMap.ofList loader)[n]? ((x.exports.filter (·.1 == n)).map (·.2)) := folded n _ _

/-- That is the first library in which the name isn't weak, and otherwise the first one. -/
theorem provided_first (es : List Offered) : provided none es = (es.find? fun e => !e.provider.weak).or es.head? := by
  have known : ∀ (es : List Offered) (k : Offered), provided (some k) es = if k.provider.weak then (es.find? fun e => !e.provider.weak).or (some k) else some k := by
    intro es
    induction es with
    | nil => intro k; simp [provided]
    | cons e es ih =>
      intro k
      change provided (some (Inputs.provide (some k) e)) es = _
      rw [ih]
      unfold Inputs.provide
      cases a : k.provider.weak <;> cases b : e.provider.weak <;> simp [a,b]
  cases es with
  | nil => rfl
  | cons e es =>
    change provided (some e) es = _
    rw [known]
    cases a : e.provider.weak <;> simp [a]

#print axioms offered_is
#print axioms provided_first
end MachoLink
