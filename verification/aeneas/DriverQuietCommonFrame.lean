import DriverCommonBridgeUse
import DriverPostDispatchRun

/-! Observe the two mutable locals and the returned fold list at the
actual rebind. The two borrow slots are distinct, as are the three
roots. No assertion about arbitrary Rust pointer aliasing is used. -/
noncomputable section
namespace LinkReference.Equivalence.DriverQuietCommon
open Aeneas Aeneas.Std Aeneas.Control Control_bald_elf_finish
open DriverCommonBridge DriverPostEdit DriverPostDispatch
open DriverPostApply (pair atCall)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

abbrev Masks := Slice (Option (alloc.vec.Vec Bool))

variable {δ F : Type} [bald_undefined_diagnose.Foreign δ]

inductive Slot (δ F : Type) [bald_undefined_diagnose.Foreign δ] where
  | resolution (r : BoundResolution δ)
  | discarded (d : Masks)
  | folds (fs : List F)
  | other

def read (r : BoundResolution δ) (d : Masks) (fs : List F) (p : String) : Slot δ F :=
  if p = localName 602 then .resolution r
  else if p = localName 601 then .discarded d
  else if p = localName 915 then .folds fs
  else .other

theorem borrows :
    arguments data_fn_postEdit = some captures ∧
    captures[12]? = some ("&mut " ++ localName 602) ∧
    captures[13]? = some ("&mut " ++ localName 601) ∧
    localName 601 ≠ localName 602 ∧
    writes data_fn_postEdit = some serialWrites := by
  exact ⟨origins.1,rfl,rfl,by decide +kernel,operands⟩

/-- Read the returned state out of handoff, including the *actual*
fold list. A missing or swapped root is a failed observation. -/
def unpack (xs : List (Slot δ F)) : Option (List F × BoundResolution δ × Masks) := do
  let .discarded d ← xs[6]? | none
  let .resolution r ← xs[7]? | none
  let .folds fs ← xs[9]? | none
  return (fs,r,d)

theorem rootsAt (r : BoundResolution δ) (d : Masks) (fs : List F) :
    unpack (roots.map (read r d fs) ++ [read r d fs (localName 503)]) = some (fs,r,d) := by
  unfold roots read localName
  cases checked <;> rfl

/-- The normal edge is observed only for the executable GNU argument.
All three guard expressions read the resolution returned by FnMut. -/
def input (r : BoundResolution δ) (force : Bool) :=
  live (atCall pair).gc (atCall pair).lld r.has_common (isRel .Executable)
    force (atCall pair).noDefineCommon

abbrev entry := [[504,505,506,507,508,520]]
abbrev negative (force : Bool) := route (isRel .Executable) force (atCall pair).noDefineCommon

def afterEdit (force : Bool) (x : List (List Nat) × List F × BoundResolution δ × Masks) :=
  let (pcs,fs,r,d) := x
  let env := input r force
  (traces fn_postEdit (view env (guards env)) 16).bind fun paths => do
    let [path] := paths | none
    let xs ← handoff (read r d fs) path
    return (pcs,guards env,← unpack xs)

def serial (F : Type) (r : BoundResolution δ) (d : Masks) (force : Bool) :=
  (toEdit F pair r d).bind (afterEdit force)

def Reaches (F : Type) (r : BoundResolution δ) (d : Masks) (force : Bool) : Prop :=
  toEdit F pair r d = some (entry,[],r,d) ∧
  (∀ pcs, Returns fn_postEdit (view (input r force) (guards (input r force))) pcs ↔
    pcs = negative force) ∧
  serial F r d force = some (entry,negatives,[],r,d)

theorem forward (F : Type) (r : BoundResolution δ) (d : Masks) (force : Bool)
    (clear : r.has_common = false) : Reaches F r d force := by
  obtain ⟨_,_,gnu,gc,_,run⟩ := direct F r d
  obtain ⟨_,g,unique,carry⟩ := no_edit (read r d ([] : List F)) .Executable force
    (atCall pair).noDefineCommon gc gnu clear
  refine ⟨run,unique,?_⟩
  rw [serial,run,Option.bind_some]
  have eq : input r force = fields false force false := by
    unfold input
    rw [gc,gnu,clear]
    funext s
    unfold live
    split <;> rfl
  change guards (input r force) = negatives at g
  change handoff (read r d ([] : List F)) (route false force false) = _ at carry
  rw [eq] at g
  dsimp only [afterEdit]
  rw [eq,g,path_table,Option.bind_some]
  simp [carry,rootsAt]

#print axioms borrows
#print axioms rootsAt
#print axioms forward
end LinkReference.Equivalence.DriverQuietCommon
