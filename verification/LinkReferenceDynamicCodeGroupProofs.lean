import LinkReferenceDynamicExceptionObjectProofs
import LinkResolveCorrect

/-! The regular COMDAT selection rule applies equally to an ordinary
frame and one carrying an LSDA. A retained exception record still
describes the same function and table after slot deduplication. -/
namespace LinkReference.Dynamic.Exceptions.CodeGroups
open LinkResolve

variable {gs : List Group} {rs : List Record} {r : Record}

theorem ordinary {framesIn : List Frames.Record} {f : Frames.Record} :
    f ∈ frames (losers [] gs) framesIn ↔
      f ∈ framesIn ∧ ¬Masked [] gs f.code := by
  simp [frames,losers_exact]

theorem together (h : connected gs r) :
    Masked [] gs r.frame.code ↔ Masked [] gs r.table := by
  have same : ∀ g ∈ gs, r.frame.code ∈ g.sections ↔ r.table ∈ g.sections := by
    intro g hg
    have eq := beq_iff_eq.mp (List.all_eq_true.mp h g hg)
    rw [← List.contains_iff_mem,← List.contains_iff_mem,eq]
  constructor
  · rintro ⟨pre,g,post,order,code,earlier⟩
    exact ⟨pre,g,post,order,(same g (by simp [order])).mp code,earlier⟩
  · rintro ⟨pre,g,post,order,table,earlier⟩
    exact ⟨pre,g,post,order,(same g (by simp [order])).mpr table,earlier⟩

theorem live (ok : rs.all (connected gs)) :
    r ∈ exceptional (losers [] gs) rs ↔
      r ∈ rs ∧ ¬Masked [] gs r.frame.code ∧ ¬Masked [] gs r.table := by
  simp [exceptional,losers_exact]
  exact fun hr code table => code ((together (List.all_eq_true.mp ok r hr)).mpr table)

/-- Identify the physical record at the retained ordinal. The original
frame and LSDA are placed using their own file's section identities,
even when another object uses the same names. -/
theorem placement {lang : Language} {plain : List Frames.Record} {slots : List Slot}
    {base : Nat} {bases : LinkPlan.Layout} {e : Expected} {k : Nat}
    (ok : rs.all (connected gs))
    (made : place (grouped lang [] (chosen slots) plain
      ((exceptional (losers [] gs) rs).map (bindTypes slots))) base bases = .ok e)
    (input : (exceptional (losers [] gs) rs)[k]? = some r) :
    r ∈ rs ∧ ¬Masked [] gs r.frame.code ∧ ¬Masked [] gs r.table ∧
    ∃ out code data, e.records[k]? = some out ∧ Frames.retain bases r.frame = some code ∧
      bases.find? (·.id == r.table) = some data ∧ out.row.span = code.span ∧
      out.lsda = data.address+r.addend ∧ out.instructions = code.instructions := by
  obtain ⟨mem,keep,table⟩ := (live ok).mp (List.mem_of_getElem? input)
  obtain ⟨out,code,data,row,body,placed,span,lsda,instructions⟩ :=
    groupedRecord (k := k) (r := bindTypes slots r) made (by simp [input])
  exact ⟨mem,keep,table,out,code,data,row,body,placed,by rw [span],lsda,instructions⟩

end LinkReference.Dynamic.Exceptions.CodeGroups
