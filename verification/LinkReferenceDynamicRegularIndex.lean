import LinkReferenceDynamicExecTls
import LinkReferenceDynamicInput
import LinkReferenceDynamicPatch
import LinkReferenceDynamicFixups
import LinkReferenceDynamicTlsStaticInput
import Std

/-! Large runtime archives can contribute thousands of definitions.
Preserve the order of names and the order within each bucket. -/
namespace LinkReference.Dynamic.Batch
open Relr.Elf Std

structure Index where
  names : List Name
  rows : Name → List Objects.Symbol

namespace Index

def unique : List Name → HashSet Name → List Name
  | [],_ => []
  | n::ns,seen =>
    if seen.contains n then unique ns seen else n :: unique ns (seen.insert n)

theorem ordered (ns : List Name) (seen : HashSet Name) :
    unique ns seen = (ns.filter fun n => !seen.contains n).eraseDups := by
  induction ns generalizing seen with
  | nil => simp [unique]
  | cons n ns ih =>
    cases h : seen.contains n
    · simp only [unique,h,Bool.false_eq_true,↓reduceIte,List.filter_cons,Bool.not_false,
        List.eraseDups_cons,ih,List.filter_filter]
      congr 2
      apply List.filter_congr
      intro m _
      have eq : (n == m) = (m == n) := by rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,eq_comm]
      simp [eq]
    · simp [unique,h,ih]

def buckets (defs : List Objects.Symbol) : HashMap Name (List Objects.Symbol) :=
  defs.foldr (fun s t => t.insert s.name (s :: t.getD s.name [])) ∅

theorem matching (defs : List Objects.Symbol) (n : Name) :
    (buckets defs).getD n [] = defs.filter (·.name == n) := by
  induction defs with
  | nil => simp [buckets]
  | cons a defs ih =>
    change ((buckets defs).insert a.name (a :: (buckets defs).getD a.name [])).getD n [] = _
    rw [HashMap.getD_insert,List.filter_cons]
    split
    · rename_i h
      rw [beq_iff_eq.mp h,ih]
    · exact ih

def lookup (defs : List Objects.Symbol) : Index :=
  ⟨(defs.map Objects.Symbol.name).eraseDups,fun n => defs.filter (·.name == n)⟩

def indexed (defs : List Objects.Symbol) : Index :=
  let t := buckets defs
  ⟨unique (defs.map Objects.Symbol.name) ∅,fun n => t.getD n []⟩

@[csimp] theorem lookup_eq : lookup = indexed := by
  funext defs
  simp [lookup,indexed,ordered,matching]
  rw [List.filter_eq_self.mpr (by simp)]

end Index

end LinkReference.Dynamic.Batch
