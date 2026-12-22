import LinkReferenceScriptPhdrProofs

/-! Prove the absence of storage from decoded program headers. Page
separation also applies when auditing a different producer's image. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf Relr.Mapping Relr.Dynamic

variable {s : Spec} {j : Job} {b : ByteArray} {machine flags : Nat}

/-- A physical-address adjustment always comes from the scripted
AT on a covering load. All other program fields stay fixed. -/
theorem note_address (s : Spec) (ps : List Program) (gnu : Bool) (p : Program) :
    noteAddress s ps gnu p = p ∨
      gnu = true ∧ noteKind p.segment.kind = true ∧
      ∃ row ∈ s.decls.zip ps, NoteOwner p row ∧ noteAddress s ps gnu p =
        {p with physical := row.2.physical + (p.segment.vaddr-row.2.segment.vaddr)} := by
  unfold noteAddress
  split
  · rename_i mode
    split
    · rename_i d q found
      have ⟨g,k⟩ := (Bool.and_eq_true ..).mp mode
      have owner := List.find?_some found
      exact .inr ⟨g,k,_,List.mem_of_find?_eq_some found,
        of_decide_eq_true owner,rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- Sectionless replay checks the expected row at every declared
index, including declarations without a single live member. -/
theorem audited (ok : audit s j b = .ok ()) :
    ∃ u xs gnu, recover s j b = .ok (u,xs) ∧ u.decls = s.decls ∧ Valid u xs ∧
      ∀ i p, (table u xs)[i]? = some p →
        matchesAt b (hasAttributes s.decls b) i (noteAddress u (table u xs) gnu p) := by
  unfold audit at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨⟨u,xs⟩,found,ok⟩ := bind_read ok
  obtain ⟨_,valid,last⟩ := bind_read ok
  obtain ⟨gnu,_,rows⟩ := List.any_eq_true.mp (checked last)
  refine ⟨u,xs,gnu,found,(recovered found).1,of_decide_eq_true (checked valid),?_⟩
  intro i p row
  exact List.all_eq_true.mp rows (i,p) (List.mk_mem_indexed_iff_getElem?.mpr row)

/-- In a successful audit every physical address either equals the
section-based prediction or is exactly the linked LOAD translation.
One convention covers all the rows, including a stripped image. -/
theorem audited_physical (ok : audit s j b = .ok ()) :
    ∃ u xs gnu, recover s j b = .ok (u,xs) ∧ u.decls = s.decls ∧ Valid u xs ∧
      ∀ i p, (table u xs)[i]? = some p →
        (readProgram b i).physical = p.physical ∨
          gnu = true ∧ noteKind p.segment.kind = true ∧
          ∃ row ∈ s.decls.zip (table u xs), NoteOwner p row ∧
            (readProgram b i).physical = row.2.physical + (p.segment.vaddr-row.2.segment.vaddr) := by
  obtain ⟨u,xs,gnu,found,same,valid,rows⟩ := audited ok
  refine ⟨u,xs,gnu,found,same,valid,?_⟩
  intro i p mem
  have actual := rows i p mem
  simp only [matchesAt,Bool.and_eq_true,beq_iff_eq] at actual
  rw [actual.1.1.1.2]
  rcases note_address u (table u xs) gnu p with plain | ⟨g,k,r,row,owner,moved⟩
  · exact .inl (congrArg Program.physical plain)
  · rw [same] at row
    exact .inr ⟨g,k,r,row,owner,congrArg Program.physical moved⟩

theorem vacant_readback (ok : check s j machine flags b) {i d h}
    (member : (i,d,h) ∈ slots s (packed s j)) (load : d.kind = 1) (empty : h.mem = 0) :
    Region.members false s.decls i d [] ((packed s j).map Span.output) = [] ∧
    ∃ p, (loads b)[i]? = some p ∧ p.segment.kind = 1 ∧ p.segment.vaddr % page = 0 ∧
      p.segment.memsz = 0 ∧ p.segment.filesz = 0 ∧ ∀ a, resident a p.segment = false := by
  obtain ⟨_,rows,valid⟩ := implements ok
  obtain ⟨kind,_,placed⟩ := valid.2.2 _ member
  have typ : h.kind = 1 := kind.symm.trans load
  obtain ⟨_,_,_,disk,_,aligned,missing⟩ := (placed load).1.resolve_left (by change ¬0 < h.mem; omega)
  obtain ⟨bound,pair⟩ := List.mem_indexed member
  rw [List.getElem_zip] at pair
  have e : (headers s (packed s j))[i]? = some h :=
    List.getElem?_eq_some_iff.mpr ⟨_,(Prod.mk.inj pair).2.symm⟩
  refine ⟨missing,program h,by simp [rows,table,e],?_⟩
  change h.bytes = 0 at disk
  simp [program,typ,stackKind,aligned,disk,empty,resident]

/-- Even if both loads have the same flags, an empty second LOAD must
start after the last page of every earlier live segment. -/
theorem separate_empty {l : Layout} (mapped : Mapping j l b machine) {i k : Nat} {p q : Program}
    (left : (loads b)[i]? = some p) (right : (loads b)[k]? = some q) (before : i < k)
    (first : p.segment.kind = 1) (second : q.segment.kind = 1) (empty : q.segment.memsz = 0) :
    up (p.segment.vaddr+p.segment.memsz) ≤ q.segment.vaddr := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp right
  have order := List.pairwise_iff_getElem.mp mapped.2.2.2.1 i k hi hk before
  have bounded := ((mapped.2.2.1 _ (List.getElem_mem hk)).2.2.2 second).2.1
  apply Nat.le_of_not_gt
  intro overlap
  have positive := (order.translation first second overlap).2.2.1
  omega

end LinkReference.ScriptPhdr
