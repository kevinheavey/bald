import DriverDomainSymbolKinds
import DriverNoResolvers
import LinkReferenceSystemReader

namespace LinkReference.Equivalence.DriverDomainSymbolKinds
open DriverGnuDomain SystemLink Relr.Elf.Objects

variable {file raw : ObjectFile} {f : FileInfo} {i : Nat}

/-- Both binding edits retain the input type. A GNU unique binding
cannot occur, and a wrapper can only choose weak or global. -/
private theorem edited (r : System.Reader) {x : InputSymbol}
    (slot : raw.symbols[i]? = some x) (bounds : Bounded x.binding x.kind) :
    ∃ y, (Finish.bound r.finish (Resolved.plain r.options raw)).symbols[i]? = some y ∧
      y.kind = x.kind ∧ Bounded y.binding y.kind := by
  have plain : (Resolved.plain r.options raw).symbols[i]? = some x := by
    unfold Resolved.plain
    split
    · exact slot
    have ne : x.binding ≠ 10 := by have := bounds.1; omega
    simp [Array.getElem?_map,slot,ne]
  unfold Finish.bound
  split
  · exact ⟨_,plain,rfl,bounds⟩
  simp only [Array.getElem?_map,plain,Option.map_some,Option.some.injEq]
  refine ⟨_,rfl,?_⟩
  split
  · exact ⟨rfl,bounds⟩
  split
  · exact ⟨rfl,by dsimp; split <;> decide,bounds.2⟩
  · exact ⟨rfl,bounds⟩

/-- Cover the entire original prefix even if later options append symbols. -/
theorem selected (reg : regular file.bytes = true) (sel : Selected file raw f)
    (lt : i < raw.symbols.size) {y : InputSymbol} (slot : file.symbols[i]? = some y) :
    Bounded y.binding y.kind := by
  obtain ⟨r,like⟩ := sel.symbols
  have bounds := read reg sel.read _ (Array.getElem_mem lt)
  obtain ⟨z,pos,_,hz⟩ := edited r (Array.getElem?_eq_getElem lt) bounds
  cases Option.some.inj ((like.symbols i z pos).symm.trans slot)
  exact hz

/-- Direct, unexcused inputs with no appended symbol slots suffice.
The size premise is needed because Like only preserves existing slots. -/
theorem noIFunc {disk : CoreLink.Files} {args : List String} {p : Meaning.Selection}
    (asks : AsksSystem disk args p) (required : ¬ Excused p)
    (direct : ∀ o ∈ p.link.source.files, Direct disk o.path ∧ disk.read o.path = some o.bytes)
    (noExtra : ∀ o ∈ p.link.source.files, ∀ original, ObjectFile.read o.path o.bytes = .ok original →
      o.symbols.size ≤ original.symbols.size) : Meaning.DriverNoResolvers.NoIFunc p := by
  intro o mem y hy
  obtain ⟨⟨_,_,_,b,found,reg⟩,diskRead⟩ := direct o mem
  cases Option.some.inj (found.symm.trans diskRead)
  have present : o.bytes.size ≠ 0 := by
    have h := reg
    simp only [regular,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
    have := h.1
    omega
  obtain ⟨_,_,original,info,sel⟩ := selected_read asks required mem present
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr hy)
  rw [Array.getElem?_toList] at slot
  have lt := (Array.getElem?_eq_some_iff.mp slot).1
  exact (selected reg sel (Nat.lt_of_lt_of_le lt (noExtra o mem original sel.read)) slot).noIFunc

#print axioms selected
#print axioms noIFunc
end LinkReference.Equivalence.DriverDomainSymbolKinds
