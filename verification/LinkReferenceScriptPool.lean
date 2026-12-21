import LinkObjects
import Std.Data.HashSet.Lemmas

/-! Keep complete input parts in source order while exact selectors
consume their names. Mixed patterns partition the remaining sequence
and the next exact selector starts an index over that remainder. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects Relr.Dynamic Std

def Pool.spelling (p : Part) := Script.spelling p.scriptInput

abbrev Pool.Table := HashMap String (List Part)

inductive Pool where
  | fresh (ps : List Part)
  | indexed (ps : List Part) (table : Pool.Table) (seen : HashSet String)
      (valid : table = Script.Index.inputs Pool.spelling ps)

namespace Pool

def remaining (ps : List Part) (seen : HashSet String) :=
  ps.filter fun p => !seen.contains (spelling p)

def parts : Pool → List Part
  | .fresh ps => ps
  | .indexed ps _ seen _ => remaining ps seen

def exactFrom (ps : List Part) (t : Table) (seen : HashSet String)
    (valid : t = Script.Index.inputs spelling ps) (n : String) : List Part × Pool :=
  let found := if seen.contains n then [] else t[n]?.getD []
  (found,.indexed ps t (seen.insert n) valid)

def byName (n : String) : Pool → List Part × Pool
  | .fresh ps => exactFrom ps (Script.Index.inputs spelling ps) ∅ rfl n
  | .indexed ps t seen valid => exactFrom ps t seen valid n

private theorem exact_claim (ps : List Part) (t : Table) (seen : HashSet String)
    (valid : t = Script.Index.inputs spelling ps) (n : String) :
    let chosen := exactFrom ps t seen valid n
    chosen.1 = (remaining ps seen).filter (fun p => spelling p == n) ∧
    chosen.2.parts = (remaining ps seen).filter (fun p => spelling p != n) := by
  subst t
  simp only [exactFrom,parts,remaining,List.filter_filter,Script.Index.bucket]
  constructor
  · split
    · rename_i hit
      symm
      apply List.filter_eq_nil_iff.mpr
      intro p _
      by_cases h : spelling p = n <;> simp [h,hit]
    · rename_i miss
      apply List.filter_congr
      intro p _
      by_cases h : spelling p = n <;> simp [h,miss]
  · apply List.filter_congr
    intro p _
    have same : (n == spelling p) = (spelling p == n) := BEq.comm
    simp [HashSet.contains_insert,bne,same]

theorem byName_eq (n : String) (xs : Pool) :
    (xs.byName n).1 = xs.parts.filter (fun p => spelling p == n) ∧
    (xs.byName n).2.parts = xs.parts.filter (fun p => spelling p != n) := by
  cases xs with
  | fresh ps =>
    have h : remaining ps ∅ = ps := by simp [remaining]
    simpa only [byName,parts,h] using exact_claim ps _ ∅ rfl n
  | indexed ps t seen valid => exact exact_claim ps t seen valid n

def take (xs : Pool) (s : Script.Selector) : List Part × Pool :=
  match s.patterns,s.scope with
  | [.exact n],none => xs.byName n
  | _,_ =>
    let (keep,skip) := xs.parts.partition fun p => Script.accepts p.scriptInput (.select s)
    (keep,.fresh skip)

theorem take_eq (xs : Pool) (s : Script.Selector) :
    (xs.take s).1 = xs.parts.filter (fun p => Script.accepts p.scriptInput (.select s)) ∧
    (xs.take s).2.parts = xs.parts.filter (fun p => !Script.accepts p.scriptInput (.select s)) := by
  unfold take
  split
  · rename_i n eq guardEq
    simpa [Script.accepts,Script.acceptsName,Script.Pattern.test,eq,guardEq,spelling,bne] using byName_eq n xs
  · rw [List.partition_eq_filter_filter]
    exact ⟨rfl,rfl⟩

end Pool
end LinkReference.Packing.ScriptLayout
