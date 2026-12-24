import LinkReferenceDynamicRuntimeAbi
import LinkReferenceCfaRows
import LinkReferenceDynamicCompareUnwind
import LinkReferenceDynamicRuntimeCallbacks
import LinkReferenceDynamicRuntimeSharedSites
import LinkReferenceDynamicSource
import LinkReferenceDynamicCatchCompare
import LinkReferenceDynamicRuntimeAbiProofs

/-! A checked descriptor's local name bytes identify the entire
specialization, even across two separately placed runtime images. -/
namespace LinkReference.Dynamic
namespace Rtti

/-- Interning a component returns exactly that term and keeps all
previous substitutions' targets available at their old indices. -/
theorem Mangled.intern (s : Cursor) (term : Term) (slot : Option Kind) :
    let t := s.add term slot
    t.terms[t.last]? = some term ∧ ∀ i, i < s.terms.size → t.terms[i]? = s.terms[i]? := by
  simp only [Cursor.add]
  split
  · rename_i h
    have eq := of_decide_eq_true (Array.findIdx_getElem (w := h))
    exact ⟨by rw [Array.getElem?_eq_getElem h,eq],fun _ _ => rfl⟩
  · rename_i h
    have le : s.terms.findIdx (fun x => decide (x = term)) ≤ s.terms.size := Array.findIdx_le_size
    have eq := Nat.le_antisymm le (Nat.le_of_not_lt h)
    rw [eq]
    exact ⟨Array.getElem?_push_size,fun _ lt => by rw [Array.getElem?_push,ite_eq_right (Nat.ne_of_lt lt)]⟩

theorem Mangled.backward {s xs kind t} (ok : numbered s xs = some (kind,t)) :
    t.seen = s.seen ∧ t.terms = s.terms ∧
    ∃ i, i < s.seen.size ∧ s.seen[i]? = some (kind,t.last) := by
  simp only [numbered] at ok
  split at ok
  · split at ok <;> {
      obtain ⟨i,_,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨k,j⟩,h,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      exact ⟨rfl,rfl,i,(Array.getElem?_eq_some_iff.mp h).choose,h⟩ }
  · cases ok

theorem Mangled.complete {r s t} (ok : full r s = some t) :
    t.rest = [] ∧ t.last < t.terms.size := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,h,done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  unfold guard at h
  split at h
  · rename_i valid
    simpa using valid
  · cases h

/-- A compressed base and its standalone name recover the same
term and the same table for all child lookups. -/
theorem Mangled.construction {owner base tail} (ok : constructionBase owner base tail = true) :
    ∃ root expected actual term,
      full .name {rest := owner} = some root ∧
      full .name {rest := base, terms := root.terms} = some expected ∧
      full .type {root with rest := tail, terms := expected.terms} = some actual ∧
      actual.terms = expected.terms ∧ actual.last = expected.last ∧
      actual.terms[actual.last]? = some term ∧ expected.terms[expected.last]? = some term := by
  have eq := beq_iff_eq.mp ok
  obtain ⟨root,a,rest⟩ := Option.bind_eq_some_iff.mp eq
  obtain ⟨expected,b,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actual,c,last⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨key,table⟩ := of_decide_eq_true (Option.some.inj last)
  have row := Array.getElem?_eq_getElem (complete b).2
  exact ⟨_,_,_,_,a,b,c,table,key,by rw [key,table]; exact row,row⟩

theorem localName {name} (ok : user name = true) : Cxx.imported name = false := by
  simp only [user,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ok.2.1

theorem runtimeName {name} : Cxx.imported name = true ↔ ∃ i ∈ Cxx.types, i.name = name := by
  rw [← List.mem_map (f := Import.name)]
  simp [Cxx.imported,Cxx.types,Function.comp_def]

/-- Removing the terminal zero cannot erase a template argument.
The original spelling is used verbatim, without demangling. -/
theorem recoverName {name} (ok : user name = true) :
    ascii "_ZTI" ++ (name.drop 4 ++ [0]).takeWhile (· != 0) = name := by
  unfold user at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨head,body⟩,_⟩ := ok
  have pref := List.prefix_iff_eq_append.mp (List.isPrefixOf_iff_prefix.mp head)
  have len : (ascii "_ZTI").length = 4 := by decide
  rw [len] at pref
  rw [List.takeWhile_append_of_pos (List.all_eq_true.mp body)]
  simpa using pref

end Rtti

end LinkReference.Dynamic
