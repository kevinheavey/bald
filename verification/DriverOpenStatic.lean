import LinkReferenceSpec
import DriverOpenStaticRead
import DriverStages

/-! The opens field for the driver's pipeline. Only the extent call and
the header stage owe facts here. The intermediate writers need no
assumptions about the contents or disjointness of their stores. -/
namespace DriverOpenStatic
open LinkReference.Equivalence LinkRoutes SystemLink.Meaning

/-- The older static mapping contract already supplies all but the
section table bound, even for layouts with a shared file page. -/
theorem ofMapping {j l b} (mapped : LinkReference.Mapping j l b 62) (sections : SectionsFit b) :
    Headers b := by
  obtain ⟨⟨magic,_,machine,_,_,_,stride,start,fit,count,small,size,_⟩,_,rows,order,_⟩ := mapped
  have room : 64 ≤ b.size := Nat.le_trans start (Nat.le_trans (Nat.le_add_right ..) fit)
  refine ⟨⟨magic,machine,decide_eq_true ⟨room,stride,start,fit,count,small⟩,sections,
    fun h mem => (rows h mem).1,?_,order.imp fun next => next.disjoint⟩,size⟩
  intro h mem load
  obtain ⟨endPos,sz,top,_⟩ := (rows h mem).2.2.2 load
  exact ⟨sz,Nat.le_trans (Nat.le_of_lt top) (by decide),endPos.imp_right fun k => ⟨k.1,k.2.2⟩⟩

theorem write_size (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    change (write (store b w) ws).size = _
    rw [ih]
    exact Array.size_setIfInBounds

variable {i : Between} {c : Calls i.types}
  {m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)}

/-- Recover the buffer passed to the last writer, including its original
length, from success of the actual sequence of driver stages. -/
theorem written {p : Program i.types} {t : i.Slots} {l : i.Sections × i.Addresses} {b : ByteArray}
    (ok : (driven c).write p t l = some b) :
    ∃ image old : ByteArray, Stage.extent c p l.1 l.2 = some b.size ∧ old.size = b.size ∧
      Stage.apply c p l.1 l.2 (zeros b.size) = some image ∧
      Stage.rewrite c p l.1 l.2 image = some old ∧
      Stage.headers c p l.1 l.2 old = some b := by
  simp only [driven,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨n,extent,image,applied,old,rewritten,done⟩ := ok
  have sizes : b.size = n ∧ old.size = b.size := by
    simp only [Stage.headers,Stage.apply,Stage.rewrite,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Option.map_eq_some_iff] at applied rewritten done
    obtain ⟨_,_,_,_,rfl⟩ := applied
    obtain ⟨_,_,rfl⟩ := rewritten
    obtain ⟨_,_,_,_,_,_,rfl⟩ := done
    simp only [write_size,and_true]
    exact Array.size_replicate ..
  obtain ⟨rfl,same⟩ := sizes
  exact ⟨image,old,extent,same,applied,rewritten,done⟩

/-- The exact type of Completes.opens, specialized to driven. The startup
endpoints come from these same places, before the build ID is applied. -/
theorem opens
    (extent : ∀ files args p extra kept x t l n,
      Ready (driven c) m files args p extra kept x t l →
      Stage.extent c x l.1 l.2 = some n → n ≤ Relr.Mapping.limit)
    (headers : ∀ files args p extra kept x t l (image old b : ByteArray),
      Ready (driven c) m files args p extra kept x t l →
      Stage.extent c x l.1 l.2 = some old.size →
      Stage.apply c x l.1 l.2 (zeros old.size) = some image →
      Stage.rewrite c x l.1 l.2 image = some old →
      Stage.headers c x l.1 l.2 old = some b →
      Fields b ∧ ∃ a, (m.places t l).startup = some (a,a)) :
    ∀ files args p extra kept x t l b, Ready (driven c) m files args p extra kept x t l →
      (driven c).write x t l = some b → ∃ f, File.open b (m.places t l).startup = .ok f := by
  intro files args p extra kept x t l b ready ok
  obtain ⟨image,old,len,same,applied,rewritten,last⟩ := written ok
  obtain ⟨fields,a,start⟩ := headers _ _ _ _ _ _ _ _ image old b ready
    (same.symm ▸ len) (same.symm ▸ applied) rewritten last
  have h : Headers b := ⟨fields,extent _ _ _ _ _ _ _ _ _ ready len⟩
  obtain ⟨f,opened,_⟩ := h.opened a
  rw [start]
  exact ⟨f,opened⟩

#print axioms ofMapping
#print axioms Headers.opened
#print axioms written
#print axioms opens
end DriverOpenStatic
