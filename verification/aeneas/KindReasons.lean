import KindSections
import KindEntry

/-! The link error mask has thirteen positions. A table with an
explicit import/export conflict is allowed at the earlier interface
phase but contributes an error here. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

def ambiguous : table.Configured → Bool
  | .ImportAndExport => true
  | .Ready _ => false

def policyOf : table.Configured → table.Policy
  | .ImportAndExport => .Imported
  | .Ready p => p

def badKind (q : Requests) := q.pie && (q.relocatable || q.shared)

def mode (q : Requests) : OutputKind :=
  if q.relocatable then (if q.shared then .RelocatableShared else .Relocatable)
  else if q.shared then .Shared else if q.pie then .Pie else .Executable

def collision (q : Requests) :=
  if q.shared then (if q.relocatable then Conflict.PieWithBoth else .PieWithShared)
  else .PieWithRelocatable

theorem requested (q : Requests) :
    q.resolve = ok (if badKind q then .Err (collision q) else .Ok (mode q)) ∧
    (badKind q = false → flags (.Ok (mode q)) = q) ∧
    q.prefer_shared_libraries = ok (prefer q) := by
  obtain ⟨r,s,p⟩ := q
  cases r <;> cases s <;> cases p <;>
    simp [Requests.resolve,Requests.prefer_shared_libraries,badKind,mode,collision,prefer,flags]

theorem ready (t : table.Configured) : t.for_link =
    ok (if ambiguous t then .Err (toStr "--import-table and --export-table may not be used together")
      else .Ok (policyOf t)) := by
  cases t <;> rfl

def compression (o : LinkOptions) := o.compress && keeps o.strip

def badPartial (o : LinkOptions) (q : Requests) :=
  q.relocatable && (names o.entry || gc o q || o.compress || o.force_undefined ||
    o.shared_memory || o.global_base)

def badBase (o : LinkOptions) (q : Requests) := prefer q && (o.global_base || o.table_base)

def reject (o : LinkOptions) (q : Requests) (t : table.Configured) :=
  compression o || badKind q || o.missing_output || ambiguous t ||
    badPartial o q || badBase o q

def conditions (o : LinkOptions) (q : Requests) (tableConflict : Bool) :=
  [compression o, q.shared && q.pie, o.missing_output, tableConflict,
    q.relocatable && names o.entry, q.relocatable && (o.gc == some true),
    q.relocatable && o.compress, q.relocatable && o.force_undefined,
    q.relocatable && q.pie, q.relocatable && o.shared_memory,
    q.relocatable && o.global_base, prefer q && o.global_base, prefer q && o.table_base]

theorem active (o : LinkOptions) (q : Requests) (t : table.Configured) :
    (conditions o q (ambiguous t)).any id = reject o q t := by
  have h : (q.relocatable && gc o q) = (q.relocatable && (o.gc == some true)) := by
    cases r : q.relocatable <;> cases g : o.gc <;> simp [gc,r,g]
  simp only [conditions,List.any_cons,List.any_nil,id_eq,Bool.or_false,reject,badPartial,
    badBase,Bool.and_or_distrib_left,h,badKind]
  ac_rfl

#print axioms requested
#print axioms ready
#print axioms active

end Wasm.Kind.Link
