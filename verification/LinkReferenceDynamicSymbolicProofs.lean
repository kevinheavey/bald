import LinkReferenceDynamicVisibilityProofs
import LinkReferenceDynamicCompare

/-! Internal binding and visibility to other objects are independent.
Check this in the emitted ELF and in a second layout. -/
namespace LinkReference.Dynamic.LocalBinding
open Relr.Dynamic

variable {j : Job} {b : ByteArray} {mode : LocalBinding} {o : Dso}

theorem certified (c : Certificate j b) : j.binding.Matches c.obj := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,choice,_⟩ := c.published
  exact choice

theorem decoded (ok : mode.Matches o) {s : Relr.Dynamic.Symbol} (mem : s ∈ o.symbols) :
    s.symbolic = (mode == .all) := by
  obtain ⟨⟨i,x⟩,_,rfl⟩ := List.mem_map.mp mem
  exact ok.1

/-- A matching self definition wins even with earlier objects of the
same name in the search scope. A global lookup from another object
continues to use that other object's policy. -/
theorem selfFirst (ok : LocalBinding.all.Matches o) {s t : Relr.Dynamic.Symbol}
    (mem : s ∈ o.symbols) (scope : List Relr.Dynamic.Symbol)
    (own : Offers scope s s.owner t) :
    search false scope s = some t ∧
    (s.visibility = 0 → s.bindLocal = false → resolve scope s = some t.addr) := by
  have first := symbolic_priority scope s t (decoded ok mem) own
  exact ⟨(selected_iff ..).mpr first,fun vis ext => preempted vis ext first⟩

/-- Recover a public symbol at the export's actual dynamic index.
No PLT, GOT or absolute runtime relocation performs a lookup of it. -/
theorem publicLocal (c : Certificate j b) {i : Nat} {e : Export}
    (row : j.exports[i]? = some e) (localUse : j.binding.includes e.kind) :
    ∃ s, c.obj.symbols[j.imports.length+1+i]? = some s ∧ publicRow s ∧
      s.visibility = e.other ∧ ∀ r ∈ c.obj.rs, r.expr.ref ≠ some s := by
  obtain ⟨s,hit,pub,vis,_⟩ := exportBinding c row
  have raw := (searchable c row).1
  have decl := List.mk_mem_indexed_iff_getElem?.mpr raw
  have defined := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pub).1).1
  have slot := hit
  unfold Dso.symbols symbolsOf at slot
  simp only [List.getElem?_map,List.indexed,List.getElem?_indexedFrom,raw,
    Option.map_some,Nat.zero_add,Option.some.injEq] at slot
  rw [← slot] at defined
  refine ⟨s,hit,pub,vis,(certified c).2 _ decl ?_ localUse s ?_⟩
  · exact of_decide_eq_true (by simpa [interpret] using defined)
  · simp [hit]

theorem samePriority {reader : Compare.Reader j} (a : Compare.Agreement j b reader)
    {s t : Relr.Dynamic.Symbol} (left : s ∈ a.left.main.symbols)
    (right : t ∈ a.right.main.symbols) : s.symbolic = t.symbolic :=
  (decoded a.binding.1 left).trans (decoded a.binding.2 right).symm

end LinkReference.Dynamic.LocalBinding
