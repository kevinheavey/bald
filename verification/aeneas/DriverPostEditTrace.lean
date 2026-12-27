import DriverPostEditGuards

/-! Normal edges after the ? and replay discriminants. The view consumes
the actual argument and resolution fields, the result of is_relocatable
and the three projected guard results. No edges of a helper body are
assumed to return. -/
namespace DriverPostEdit
open Aeneas.Control Control_bald_elf_finish
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def route (rel force noDefine : Bool) : List Nat :=
  [520,529,530,531] ++ (if rel then [532] else [533]) ++
  (if rel && !force then [] else if noDefine then [534] else [534,535]) ++
  [540,541,546,547,548,549,659]

def select (input : String → Bool) (decisions : List (Option Bool)) (pc : Nat) : Option Bool :=
  match pc with
  | 520 => some (input "gc")
  | 531 => some (input "rel")
  | 532 => some (input "force")
  | 534 => some (input "noDefine")
  | 535 => some (input "common")
  | 541 => some (input "lld")
  | 547 => decisions[1]?.join
  | 548 => decisions[0]?.join
  | 549 => decisions[2]?.join
  | _ => none

def view (input : String → Bool) (decisions : List (Option Bool)) : View Nat where
  entry := 520
  emit pc _ := [pc]
  stop pc := pc == 659
  onEdge pc edge := match edge with
    | .jump => some []
    | .arm label => do
      let value ← select input decisions pc
      guard (label == if value then "true" else "false")
      return []
    | .other => none

def fields (rel force noDefine : Bool) : String → Bool
  | "rel" => rel
  | "force" => force
  | "noDefine" => noDefine
  | _ => false

def negatives : List (Option Bool) := [some false, some false, some false, some false]

theorem path_table (rel force noDefine : Bool) :
    traces fn_postEdit (view (fields rel force noDefine) negatives) 16 =
      some [route rel force noDefine] := by
  rw [← Array.toArray_toList (xs := fn_postEdit)]
  simp only [fn_postEdit, Array.toList_append, List.append_assoc]
  cases rel <;> cases force <;> cases noDefine <;> rfl

#print axioms path_table
end DriverPostEdit
