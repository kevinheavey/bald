import DriverRepeatRefusal

namespace LinkReference.Equivalence.DriverRepeatRefusal.Controls
open DriverMergeErrorExtract

private def payload (r : Row) (unique : Bool) := (r.file,r.symbol,unique)
private def plain : Meta := ⟨fun _ => 0,fun _ => none⟩
private def first : Row := ⟨0,1,false⟩
private def second : Row := ⟨1,1,false⟩

theorem strict :
    Steps plain false payload .undef none [first,second] [] [(1,1,false)] :=
  .next false false [] (.next true true [] (.done _ _ _))

theorem permissive :
    Steps plain true payload .undef none [first,second] [] [] :=
  .next false false [] (.next true true [] (.done _ _ _))

theorem weak :
    Steps plain false payload .undef none [first,{second with weak := true}] [] [] :=
  .next false true [] (.next false false [] (.done _ _ _))

theorem absolute :
    Steps {plain with absolute := fun _ => some 7} false payload .undef none [first,second] [] [] :=
  .next false false [] (.next true true [] (.done _ _ _))

theorem justSection :
    Steps {plain with flags := fun r => if r.file = 0 then 32 else 0}
      false payload .undef none [first,second] [] [] :=
  .next false false [] (.next true true [] (.done _ _ _))

theorem lost : ¬ Steps plain false payload .undef none [first,second] [] [(0,1,false)] := by
  intro h
  have mem := h.second rfl rfl rfl
  simp [payload] at mem

/-- A clean vector reaches the continuation even with two visits.
The strict run instead preserves both copies of an equal diagnostic. -/
theorem finish :
    let sort : Permute (Nat × Nat × Bool) := fun xs => ⟨xs,.refl _⟩
    projectedBind (fun _ => sort) (fun _ => []) (fun _ => [[]]) id
      (fun _ => some []) (fun _ => some 42) () = some 42 ∧
    resolve_finish sort [(1,1,false)] [[],[(1,1,false)]] [] =
      some (false,[(1,1,false),(1,1,false)]) := by
  exact ⟨rfl,rfl⟩

#print axioms strict
#print axioms permissive
#print axioms weak
#print axioms absolute
#print axioms justSection
#print axioms lost
#print axioms finish
end LinkReference.Equivalence.DriverRepeatRefusal.Controls
