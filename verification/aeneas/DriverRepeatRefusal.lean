import DriverMergeErrorExtractFinish
import LinkBindingMir

/-! Ordinary GNU binding at one interned name. The trace observes the
rank and the shard error vector at each surviving regular definition.
Other pushes can intervene. The reporter supplies the actual payload
for each unsuppressed collision, including any attached locations. -/
namespace LinkReference.Equivalence.DriverRepeatRefusal
open LinkBinding.Mir DriverMergeErrorExtract

structure Row where
  file : Nat
  symbol : Nat
  weak : Bool

/-- GNU reporter observations. Missing metadata has no flags, and
only SHN_ABS rows supply a value to the equal-address exception. -/
structure Meta where
  flags : Row → Nat
  absolute : Row → Option Nat

def Meta.suppressed (m : Meta) (prev : Option Row) (row : Row) : Bool :=
  m.flags row &&& 32 != 0 || prev.any fun old =>
    m.flags old &&& 32 != 0 || (m.absolute row).any fun x => m.absolute old == some x

variable {E : Type}

/-- Projection of completed calls, starting at the prior rank and owner.
Rows have survived section loss. Reporting still tests both owners.
The formatter receives the previous-unique flag of the collision. -/
inductive Steps (info : Meta) (allow : Bool) (format : Row → Bool → E) :
    Rank → Option Row → List Row → List E → List E → Prop where
  | done (rank prev es) : Steps info allow format rank prev [] es es
  | next {rank prev row rest es out} (earlier demand : Bool) (other : List E)
      (tail :
        let u := select rank row.weak false allow false earlier demand
        let push := if info.suppressed prev row then [] else u.collision.toList.map (format row)
        Steps info allow format (if u.rank == 3 then .strong else .weak)
          (if u.incoming then some row else prev) rest (es ++ push ++ other) out) :
      Steps info allow format rank prev (row :: rest) es out

variable {info : Meta} {allow : Bool} {format : Row → Bool → E} {rank : Rank}
  {prev : Option Row} {rs : List Row} {es out : List E}

theorem Steps.preserve (h : Steps info allow format rank prev rs es out) {e} (mem : e ∈ es) :
    e ∈ out := by
  induction h with
  | done => exact mem
  | next _ _ _ _ ih => exact ih (List.mem_append_left _ (List.mem_append_left _ mem))

/-- The first strong definition installs the winner. The second reports
even if the arrival-order callback or the demand bit differs. -/
theorem Steps.second {f j g k : Nat}
    (h : Steps info false format .undef none (⟨f,j,false⟩ :: ⟨g,k,false⟩ :: rs) es out)
    (left : info.flags ⟨f,j,false⟩ &&& 32 = 0)
    (right : info.flags ⟨g,k,false⟩ &&& 32 = 0)
    (ordinary : info.absolute ⟨g,k,false⟩ = none) :
    format ⟨g,k,false⟩ false ∈ out := by
  cases h with
  | next earlier demand other tail =>
    cases demand <;> simp only [select, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at tail
    all_goals
      cases tail with
      | next _ _ _ suffix =>
        apply Steps.preserve suffix
        simp [select,Meta.suppressed,left,right,ordinary]

/-- Keep the payload and the full permutation at the MIR guard, even
when the same error also appears in a different shard. -/
theorem delivered {W S B : Type} (sort : W → Permute E) (initial : W → List E)
    (shards : W → List S) (errors : S → List E) (extra : W → List E)
    (later : W → Option B) {w : W} {s : S} (atShard : s ∈ shards w)
    {f j g k : Nat}
    (steps : Steps info false format .undef none (⟨f,j,false⟩ :: ⟨g,k,false⟩ :: rs) es (errors s))
    (left : info.flags ⟨f,j,false⟩ &&& 32 = 0)
    (right : info.flags ⟨g,k,false⟩ &&& 32 = 0)
    (ordinary : info.absolute ⟨g,k,false⟩ = none) :
    projectedBind sort initial shards errors (fun v => some (extra v)) later w = none ∧
    ∃ sent, resolve_finish (sort w) (initial w) ((shards w).map errors) (extra w) =
      some (false,sent) ∧ format ⟨g,k,false⟩ false ∈ sent ∧
      sent.Perm (initial w ++ (shards w).flatMap errors ++ extra w) := by
  obtain ⟨sent,err,mem,perm⟩ := strict_refuses (sort w) (initial w) ((shards w).map errors)
    (extra w) _ (.inr ⟨_,List.mem_map_of_mem atShard,steps.second left right ordinary⟩)
  refine ⟨?_,sent,err,mem,?_⟩
  · simp [projectedBind,err]
  · simpa only [List.flatMap_def] using perm

#print axioms Steps.preserve
#print axioms Steps.second
#print axioms delivered
end LinkReference.Equivalence.DriverRepeatRefusal
