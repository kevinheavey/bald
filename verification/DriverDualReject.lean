import DriverUnifiedScopeBinding
import DriverPairClashDomain

/-! Executable prefix for direct regular objects under the stripped, strict
GNU command. Retain the selected program even on a late refusal. The Calls
suffix is inert and its success says nothing about a production image. -/
namespace LinkReference.Equivalence.DriverDualReject
open CoreLink LinkRoutes DriverGnuDomain DriverTwicePair
open DriverTwicePair.Model (types)
open MissingPair.Direct (calls rowsOf liveOf)

abbrev Selected := LinkRoutes.Program types.types

inductive Outcome where
  | duplicate
  | missing (p : Selected) (ids : List Nat)
  | ready (p : Selected)

def Outcome.accepted : Outcome → Option Selected
  | .ready p => some p
  | _ => none

def candidate (us : List types.types.Object) : Selected :=
  ⟨(),us,walk false (rows us),fun _ _ => true⟩

def errors (p : Selected) := (rowsOf p).errors (liveOf p)

def resolve (us : List types.types.Object) : Outcome :=
  let p := candidate us
  if clean (rows us) p.binding then
    let ids := errors p
    if ids.isEmpty then .ready p else .missing p ids
  else .duplicate

/-- Opening or decoding failure stays distinct from either semantic error. -/
def run (fs : Files) (xs : List String) : Option Outcome :=
  (Ideal.objects calls fs xs).map resolve

variable {fs : Files} {xs : List String} {us : List types.types.Object}

theorem selected (read : Ideal.objects calls fs xs = some us) :
    Stage.inputs calls fs xs =
      if clean (rows us) (candidate us).binding then some (candidate us) else none := by
  unfold Ideal.objects Ideal.raw Ideal.command at read
  unfold Stage.inputs
  cases cmd : calls.openInputs fs xs with
  | none => rw [cmd] at read; cases read
  | some pair =>
    obtain ⟨x,paths⟩ := pair
    rw [cmd] at read
    simp only [Option.bind_eq_bind,Option.bind_some] at read ⊢
    cases raw : calls.select fs x paths with
    | none => rw [raw] at read; cases read
    | some rs =>
      rw [raw] at read
      simp only [Option.bind_some] at read ⊢
      rw [read,Option.bind_some]
      have bind : Stage.bind calls x us =
          if clean (rows us) (candidate us).binding then some (candidate us).binding else none := rfl
      rw [bind]
      split <;> rfl

theorem check (p : Selected) :
    calls.undefined p.settings p.files p.binding p.live =
      if (errors p).isEmpty then some () else none := rfl

/-- Agreement including the actual program returned to the next stage. -/
theorem prefix_eq (fs : Files) (xs : List String) :
    (run fs xs).bind Outcome.accepted = (do
      let p ← Stage.inputs calls fs xs
      calls.undefined p.settings p.files p.binding p.live
      return p) := by
  unfold run
  cases read : Ideal.objects calls fs xs with
  | none =>
    erw [inputs_eq,read]
    cases Ideal.command calls fs xs <;> rfl
  | some us =>
    rw [selected read,Option.map_some]
    unfold resolve
    dsimp only
    split
    · simp only [Option.bind_eq_bind,Option.bind_some,check]
      split <;> rfl
    · rfl

/-- The stub writer contributes only an empty buffer. -/
theorem driven_eq (fs : Files) (xs : List String) :
    (driven calls).link fs xs =
      ((run fs xs).bind Outcome.accepted).map (fun _ => zeros 0) := by
  rw [prefix_eq,driven_link]
  unfold Stage.link Stage.scan
  cases Stage.inputs calls fs xs with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases calls.undefined p.settings p.files p.binding p.live <;> rfl

/-- After decoding there are exactly two reasons for failure. The second
is tested only if every offered name passed the collision check. -/
theorem refused_iff (read : Ideal.objects calls fs xs = some us) :
    (driven calls).link fs xs = none ↔
      clean (rows us) (candidate us).binding = false ∨
      (clean (rows us) (candidate us).binding = true ∧ errors (candidate us) ≠ []) := by
  rw [driven_eq,run,read,Option.map_some]
  unfold resolve
  dsimp only
  split
  · split
    · simp_all [Outcome.accepted,List.isEmpty_iff]
    · simp_all [Outcome.accepted,List.isEmpty_iff]
  · simp_all [Outcome.accepted]

/-- The early failure is witnessed by a name actually offered by a
parsed object, even if the walk also retained a winner for that name. -/
theorem duplicate_iff (read : Ideal.objects calls fs xs = some us) :
    run fs xs = some .duplicate ↔
      ∃ os ∈ rows us, ∃ o ∈ os, ((candidate us).binding o.name).collision = true := by
  have failed : run fs xs = some .duplicate ↔
      clean (rows us) (candidate us).binding = false := by
    rw [run,read,Option.map_some]
    unfold resolve
    dsimp only
    split
    · rename_i good
      split <;> simp [good]
    · rename_i bad
      simp [bad]
  rw [failed]
  simp [clean,List.all_eq_false]

/-- A late refusal preserves the actual selection. Every reported ID
is reached by a live relocation and names an unresolved strong row. -/
theorem diagnosed {p ids} (out : run fs xs = some (.missing p ids)) :
    Stage.inputs calls fs xs = some p ∧ ids ≠ [] ∧
    ∀ i ∈ ids, ∃ g f r, (rowsOf p).globals[i]? = some g ∧ g.rank = 0 ∧
      g.strong ≠ 0 ∧ (f,r) ∈ liveOf p ∧ (rowsOf p).lookup f r.symbol = some i := by
  unfold run at out
  cases read : Ideal.objects calls fs xs with
  | none => rw [read] at out; cases out
  | some us =>
    rw [read,Option.map_some] at out
    unfold resolve at out
    dsimp only at out
    split at out
    · rename_i good
      split at out
      · cases out
      · rename_i bad
        cases out
        refine ⟨by rw [selected read,ite_eq_left good],fun eq => bad (List.isEmpty_iff.mpr eq),?_⟩
        intro i hi
        have hit := (List.mem_filter.mp hi).2
        simp only [Option.any_eq_true,Bool.and_eq_true,and_assoc,beq_iff_eq,
          bne_iff_ne,List.any_eq_true] at hit
        obtain ⟨g,row,rank,_,strong,_,⟨f,r⟩,used,lookup⟩ := hit
        exact ⟨g,f,r,row,rank,strong,used,lookup⟩
    · cases out

#print axioms duplicate_iff
#print axioms diagnosed
#print axioms selected
#print axioms prefix_eq
#print axioms driven_eq
#print axioms refused_iff
end LinkReference.Equivalence.DriverDualReject
