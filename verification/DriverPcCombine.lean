import DriverPcCombineMir

/-! The empty specialization of the merge and COMMON trace. On a
prescan the supplied result has no names, fragments or representatives,
and each shard has absent writes. Otherwise the small variant comes
from the scan and record calls. Nonempty inputs or common definitions
leave the projection, without making a claim about their Rust result. -/
namespace DriverPcCombine

variable {S P : Type}

def emptyResult (out : S) (rows : P) (count : Nat) : Stage S P :=
  ⟨out,rows,([],[]),false,[],[],[],[],none,none,[],
    List.replicate count none,List.replicate count 0⟩

def noFragments (out : S) (rows : P) (count : Nat) : Finished S P :=
  ⟨out,rows,[],[],false,[],List.replicate count none,List.replicate count 0⟩

theorem finish_empty (out : S) (rows : P) (count shards : Nat) :
    finish_merge_dedup out rows count 62 [] (emptyDedup shards) =
      some (noFragments out rows count) := by
  simp [finish_merge_dedup,emptyDedup,exhausted,absent,noFragments,guard]

theorem common_empty (out : S) (rows : P) (count : Nat) (forceCommon : Bool) :
    common (noFragments out rows count) false forceCommon false [] =
      some (emptyResult out rows count) := by
  rfl

theorem selected (pre : Option Bool) :
    let large := pre.getD false
    prepare [] (prescanned pre) = some (large,emptyDedup (if large then 32 else 16)) := by
  cases pre with
  | none => exact dedup_empty
  | some b => rfl

/-- In particular there is no premise that a finish call or allocation
branch succeeded, no freshness condition on the host values, and no
restriction on the force_common option for this final executable. -/
theorem combine (out : S) (rows : P) (count : Nat) (pre : Option Bool) (forceCommon : Bool) :
    run out rows count pre forceCommon [] false [] = some (emptyResult out rows count) := by
  unfold run bin_finish
  rw [selected]
  have size (n : Nat) : (emptyDedup n).shards.length = n := by simp [emptyDedup]
  simp [size,guard,finish_empty,common_empty]

private theorem blocked {α β : Type} {xs : List α} {b t : β} :
    exhausted xs b = some t ↔ xs = [] ∧ b = t := by
  cases xs <;> simp [exhausted]

private theorem same {α β : Type} {b t : β} {xs : List (Option α)} :
    skipAbsent b xs = some t ↔ (∀ x ∈ xs, x = none) ∧ b = t := by
  induction xs with
  | nil => simp [skipAbsent]
  | cons a xs ih => cases a <;> simp [skipAbsent,ih]

theorem preserved {out : S} {rows : P} {count inputs pd result}
    (ok : finish_merge_dedup out rows count 62 inputs pd = some result) :
    inputs = [] ∧ result = {noFragments out rows count with many := pd.many_merge_frags} := by
  simp [finish_merge_dedup,bind,Option.bind_eq_some_iff,blocked,same,and_assoc] at ok
  unfold noFragments
  grind

/-- The converse inspects arbitrary projected returns, even with
a prescan payload not known to be empty. It recovers the surviving
fields from the payload that prepare actually selected. -/
theorem on_return {out : S} {rows : P} {count pre forceCommon inputs hasCommon plans result}
    (ok : bin_finish out rows count pre forceCommon inputs hasCommon plans = some result) :
    inputs = [] ∧ hasCommon = false ∧ plans = [] ∧
    ∃ large d, prepare inputs pre = some (large,d) ∧
      result = {emptyResult out rows count with many_merge_frags := d.many_merge_frags} := by
  simp only [bin_finish,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨⟨large,d⟩,read,_,_,m,call,commonOk⟩ := ok
  obtain ⟨rfl,rfl⟩ := preserved call
  cases hasCommon <;> cases plans <;> simp [common,choose,exhausted] at commonOk
  exact ⟨rfl,rfl,rfl,large,d,read,commonOk.symm⟩

#print axioms preserved
#print axioms on_return
#print axioms finish_empty
#print axioms common_empty
#print axioms selected
#print axioms combine
end DriverPcCombine
