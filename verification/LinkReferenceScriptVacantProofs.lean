import LinkReferenceScriptPhdrProofs

/-! Prove the absence of storage from decoded program headers. Page
separation also applies when auditing a different producer's image. -/
namespace LinkReference.ScriptPhdr
open LinkObjects LinkPlan Relr.Elf Relr.Mapping Relr.Dynamic

variable {s : Spec} {j : Job} {b : ByteArray} {machine flags : Nat}

/-- Sectionless replay checks the expected row at every declared
index, including declarations without a single live member. -/
theorem audited (ok : audit s j b = .ok ()) :
    ∃ u xs, recover s j b = .ok (u,xs) ∧ u.decls = s.decls ∧ Valid u xs ∧
      ∀ i p, (table u xs)[i]? = some p → matchesAt b (hasAttributes s.decls b) i p := by
  unfold audit at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨⟨u,xs⟩,found,ok⟩ := bind_read ok
  obtain ⟨_,valid,last⟩ := bind_read ok
  refine ⟨u,xs,found,(recovered found).1,of_decide_eq_true (checked valid),?_⟩
  intro i p row
  exact List.all_eq_true.mp (checked last) (i,p) (List.mk_mem_indexed_iff_getElem?.mpr row)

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
