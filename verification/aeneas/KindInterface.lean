import KindMessages
import KindConnection
import KindLimit

/-! The five checks form a single ordered stream, including when all
five fail. Apply the caller's global error limit to that stream. -/
open Aeneas Aeneas.Std Result kind kind.policy_input
namespace Wasm.Kind

def diagnostics (q : Requests) (m : memory.Requests) (t : table.Requests)
    (f : ThreadRequests) : List Str :=
  reports ⟨some (conflicts t q), q.shared && m.export.isSome, f.cooperative && f.shared_memory⟩

theorem anyConflict (c : table.Conflicts) (a b : Bool) :
    reports ⟨some c,a,b⟩ = [] ↔
      c.pic_export = false ∧ c.reloc_export = false ∧ c.reloc_growth = false ∧
      a = false ∧ b = false := by
  obtain ⟨p,e,g⟩ := c
  cases p <;> cases e <;> cases g <;> cases a <;> cases b <;>
    simp [reports,warnings,notice]

theorem forced (t : table.Requests) (q : Requests) :
    invalid t q = false ↔ conflicts t q = ⟨false,false,false⟩ := by
  simp only [invalid,conflicts,forceImport]
  cases prefer q <;> cases q.relocatable <;> cases t.export <;> cases t.growable <;> simp

theorem sameReports (q : Requests) (m : memory.Requests) (t : table.Requests)
    (f : ThreadRequests) :
    reports (faults q m t f) = diagnostics q m t f := by
  rw [faults,diagnostics,Bool.and_comm f.cooperative]
  cases bad : invalid t q
  · rw [(forced t q).mp bad]
    rfl
  · rfl

theorem silent (q : Requests) (m : memory.Requests) (t : table.Requests) (f : ThreadRequests) :
    diagnostics q m t f = [] ↔
      (binding m q).isSome = true ∧ invalid t q = false ∧ (threads f).isSome = true := by
  have mem : (binding m q).isSome = true ↔ (q.shared && m.export.isSome) = false := by
    obtain ⟨i,e⟩ := m
    obtain ⟨r,s,p⟩ := q
    cases r <;> cases s <;> cases i <;> cases e <;> simp [binding]
  have th : (threads f).isSome = true ↔ (f.cooperative && f.shared_memory) = false := by
    obtain ⟨a,b⟩ := f
    cases a <;> cases b <;> decide
  rw [diagnostics,anyConflict,mem,th,forced]
  cases conflicts t q
  simp only [table.Conflicts.mk.injEq]
  tauto

theorem checked (q : Requests) (m : memory.Requests) (t : table.Requests)
    (f : ThreadRequests) (b : Std.Usize) :
    (diagnostics q m t f = [] ∧ ∃ v, connection q m t f = ok (.Ok v) ∧
      binding m q = some v.memory ∧ threads f = some v.threading ∧
      configured t q f.cooperative = .Ok v.table) ∨
    (diagnostics q m t f ≠ [] ∧ ∃ e xs ys,
      connection q m t f = ok (.Err e) ∧ explain e = ok xs ∧
      xs.val = diagnostics q m t f ∧ xs.val.length ≤ 5 ∧
      limited xs b = ok ys ∧ ys.val = Budget.printed (diagnostics q m t f) b.val) := by
  rw [interfaces]
  obtain ⟨xs,all,h,bound⟩ := reportAll (faults q m t f)
  rw [sameReports] at h
  obtain ⟨ys,lim,eq⟩ := Budget.collect xs b
  rw [h] at eq
  by_cases clean : diagnostics q m t f = []
  · refine .inl ⟨clean,?_⟩
    rw [silent] at clean
    rcases clean with ⟨haveM,tableOK,haveT⟩
    obtain ⟨m',hm⟩ := Option.isSome_iff_exists.mp haveM
    obtain ⟨f',hf⟩ := Option.isSome_iff_exists.mp haveT
    unfold join configured
    rw [hm,hf,tableOK]
    cases t.export && t.import <;> exact ⟨⟨m',_,f'⟩,rfl,rfl,rfl,rfl⟩
  · refine .inr ⟨clean,_,xs,ys,?_,all,h,bound,lim,eq⟩
    rw [silent] at clean
    unfold join configured
    cases hm : binding m q <;> cases hf : threads f <;> cases hi : invalid t q <;>
      cases t.export && t.import <;> simp_all only [Option.isSome_some,Option.isSome_none,
        Bool.false_eq_true, Bool.true_eq_false,not_true_eq_false,and_true,true_and] <;> rfl

#print axioms anyConflict
#print axioms forced
#print axioms sameReports
#print axioms silent
#print axioms checked
end Wasm.Kind
