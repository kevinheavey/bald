import DriverMergeErrorExtractFinish

/-! The strict GNU return from bald-resolve-run. Keep the full argument to
Diagnostics.definition_errors distinct from what survives apply_error_limit.
These are normal-return projections. The dependency flag write, allocation
and the conversion to anyhow are outside the string calculation. -/
namespace LinkReference.Equivalence.DriverRepeatRender
open DriverMergeErrorExtract

variable {E S A ε R : Type}

/-- The limit is the value read by this call. Zero disables truncation.
The dependency flag in definition_errors does not filter the messages. -/
def definitionErrors (message : A → String) (limit : Nat) (sent : List A) (lld : Bool) : String :=
  let messages := sent.map message
  let shown := if limit = 0 ∨ messages.length ≤ limit then messages else
    messages.take limit ++
      [s!"too many errors emitted, stopping now (use --error-limit=0 to see all {messages.length - limit} more)"]
  String.intercalate (if lld then "\n\n" else "\n") shown

/-- Changing even the entire omitted suffix cannot change the displayed
payload if its length stays fixed. The guard still sees every entry. -/
theorem cutoff (message : A → String) (shown xs ys : List A)
    (positive : shown.length ≠ 0) (same : xs.length = ys.length) :
    definitionErrors message shown.length (shown ++ xs) false =
      definitionErrors message shown.length (shown ++ ys) false := by
  unfold definitionErrors
  simp only [List.map_append,List.length_append,List.length_map,same]
  by_cases empty : ys.length = 0
  · have left := List.length_eq_zero_iff.mp (same.trans empty)
    have right := List.length_eq_zero_iff.mp empty
    rw [left,right]
  · have longer : ¬ shown.length + ys.length ≤ shown.length := by omega
    have take (zs : List A) :
        ((shown.map message) ++ zs.map message).take shown.length = shown.map message := by
      simpa only [List.length_map] using @List.take_left _ (shown.map message) (zs.map message)
    simp only [positive,longer,or_self,↓reduceIte,take]

#print axioms cutoff

/-- The native sort and additional errors need not agree with the table's.
In particular, enriching a shard entry can depend on the whole shard and
can erase distinctions between records. -/
structure Report (S E A ε : Type) where
  enrich : S → E → A
  initial : List A
  extra : List A
  sort : Permute A
  render : List A → Bool → ε

namespace Report
variable (d : Report S E A ε) (shards : List S) (errors : S → List E)

def rows : List (List A) := shards.map fun s => (errors s).map (d.enrich s)

def guardResult : Option (Bool × List A) :=
  resolve_finish d.sort d.initial (d.rows shards errors) d.extra

/-- The clean continuation includes construction of Resolution and any
remaining bind checks. No property of its result is required. -/
def bind (clean : Unit → Except ε R) : Except ε R :=
  match d.guardResult shards errors with
  | none => clean ()
  | some (lld,sent) => .error (d.render sent lld)

/-- Both projections stop on the same shard entry. Membership is asserted
before rendering, even when the duplicate is below the display cutoff. -/
theorem collision {W B : Type} (sort : W → Permute E) (initial : W → List E)
    (collect : W → List S) (extra : W → List E) (later : W → Option B)
    (clean : Unit → Except ε R) {w : W} {s : S} {e : E}
    (found : s ∈ collect w) (hit : e ∈ errors s) :
    projectedBind sort initial collect errors (fun v => some (extra v)) later w = none ∧
    ∃ sent, d.guardResult (collect w) errors = some (false,sent) ∧
      d.enrich s e ∈ sent ∧
      sent.Perm (d.initial ++ (d.rows (collect w) errors).flatten ++ d.extra) ∧
      d.bind (collect w) errors clean = .error (d.render sent false) := by
  obtain ⟨_,stop,_,_⟩ := strict_refuses (sort w) (initial w) ((collect w).map errors)
    (extra w) e (.inr ⟨_,List.mem_map_of_mem found,hit⟩)
  obtain ⟨sent,eq,mem,perm⟩ := strict_refuses d.sort d.initial (d.rows (collect w) errors)
    d.extra (d.enrich s e) (.inr ⟨(errors s).map (d.enrich s),
      List.mem_map_of_mem (f := fun v => (errors v).map (d.enrich v)) found,
      List.mem_map_of_mem hit⟩)
  refine ⟨by simp [projectedBind,stop],sent,eq,mem,perm,?_⟩
  unfold bind guardResult
  rw [eq]

#print axioms collision
end Report
end LinkReference.Equivalence.DriverRepeatRender
