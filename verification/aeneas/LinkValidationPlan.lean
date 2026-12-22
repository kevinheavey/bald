import LinkValidationRanges
import LinkValidationFiles
import LinkValidationWindow
import LinkValidationDriver
import LinkValidationAssembly
import LinkMutationVerified

/-! Refine a successful, window-only forecast into the validator and
commit path. Files can be grouped and enumerated arbitrarily. No plan,
diagnostic log or final image from an observed relink is an input. -/
namespace LinkPatch.Validation
open Aeneas Aeneas.Std Result Admission Relr Relr.Store Relr.Elf Partition
open Mutation Mutation.Route

def projection : Option Unit := do
  Bounds.ready Bounds.ending Bounds.bound Bounds.output Bounds.slot
  Files.ready Files.outputs Files.field
  Window.ready Window.program
  Driver.ready Driver.program Driver.key Driver.overlap

theorem decoded : projection = some () := by
  rw [projection,Bounds.decoded,Files.decoded,Window.decoded,Driver.decoded]
  rfl

def validate (graph : Option Unit) (size : Nat) (groups : List (List Input)) (sort : List Copy → List Copy) :
    Result (Option (List Copy)) :=
  match graph with
  | none => fail .panic
  | some () => do
    let candidates ← list size groups.flatten
    ok (candidates.bind (finishPlan sort))

def run := validate projection

variable {old : ByteArray} {before now : List ByteArray} {hashed : Bool}
    {p : Predict.Prediction} {host : old.size ≤ Std.Usize.max}
    {is : List Input} {groups : List (List Input)}

def operations (old : ByteArray) (groups : List (List Input)) :=
  Launch.windows (bytes old) (groups.flatten.map Input.body)

theorem planned (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (encoded : Encodes (Field.buffer old host) p.edits is)
    (enumerated : groups.flatten.Perm is) :
    let xs := operations old groups
    xs.Perm (Launch.windows (bytes old) p.edits) ∧ Parallel.prepare old.size xs ∧
    ∀ sort, Ordered (sort xs) xs → run old.size groups sort = ok (some xs) := by
  have perm := enumerated.map Input.body
  rw [encoded.2] at perm
  have same : (operations old groups).Perm (Launch.windows (bytes old) p.edits) :=
    (perm.filter _).map _
  have args : Inputs (Field.buffer old host) groups.flatten :=
    fun i mem => encoded.1 i (enumerated.mem_iff.mp mem)
  have all : Launch.onlyWindows (bytes old) (groups.flatten.map Input.body) := by
    simp only [Launch.onlyWindows,List.all_eq_true] at pure ⊢
    exact fun b m => pure b (perm.mem_iff.mp m)
  have safe := Queue.safe same (Launch.submitted made pure).1
  refine ⟨same,safe,?_⟩
  intro sort order
  have pass := (accepted order).mpr ⟨(Parallel.checked safe).2,rfl⟩
  unfold run
  rw [decoded]
  simp only [validate,assembled args all,bind_ok,Option.bind_some]
  exact congrArg ok pass

private theorem permute {xs : List Copy} (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (perm : xs.Perm (Launch.windows (bytes old) p.edits))
    (safe : Parallel.prepare old.size xs) :
    ByteStore.batch old (xs.flatMap Copy.writes) = some p.out := by
  obtain ⟨apart,room⟩ := Parallel.isolation safe
  have pieces : (splitAll 8192 (xs.flatMap Copy.writes)).Perm
      (splitAll 8192 ((Launch.windows (bytes old) p.edits).flatMap Copy.writes)) :=
    (perm.flatMap_right Copy.writes).flatMap_right
      (fun a : Write => Relr.Store.pieces 8192 a.offset a.bytes)
  obtain ⟨b,serial,split,_⟩ := Parallel.complete old apart room (List.Perm.refl _ : List.Perm
    (splitAll 8192 (xs.flatMap Copy.writes)) _)
  exact serial.trans (split.symm.trans ((Launch.submitted made pure).2.2 8192 _ pieces))

/-- Both sorts may break ties independently. The route sees validation
succeed because the checked producer and validator return this plan.
Other service results still come from the caller. -/
theorem direct (capacity : old.size * 2 + 1 ≤ Std.Usize.max)
    (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (work : Launch.windows (bytes old) p.edits ≠ [])
    (encoded : Encodes (Field.buffer old host) p.edits is)
    (enumerated : groups.flatten.Perm is) (here : Bool) (threads : Nat) :
    let xs := operations old groups
    let used := eligible here threads true (Launch.windows (bytes old) p.edits)
    ∃ fits, ∀ order sort, Ordered (order xs) xs → Ordered (sort xs) xs →
      run old.size groups order = ok (some xs) ∧
      ∀ (s : Services) final, Run {s with validated := true} here threads xs sort (Field.buffer old host) final ↔
        final = result {s with validated := true} used (Field.buffer p.out fits) (dirty xs) := by
  obtain ⟨perm,safe,valid⟩ := planned made pure encoded enumerated
  have nonempty : operations old groups ≠ [] := fun h => work (List.Perm.eq_nil (h ▸ perm.symm))
  have room : (operations old groups).length * 2 + 1 ≤ Std.Usize.max := by
    have n := perm.length_eq.trans_le (Launch.count made)
    omega
  have wrote := permute made pure perm safe
  have fits : p.out.size ≤ Std.Usize.max := (ByteStore.batchExact _ _ _ wrote).1.trans_le host
  refine ⟨fits,?_⟩
  intro order sort ordered sorted
  refine ⟨valid _ ordered,?_⟩
  intro s final
  obtain ⟨_,effect⟩ := Mutation.execute host room safe sorted wrote here threads
  rw [Queue.branch perm] at effect
  have ran := Route.execute {s with validated := true} nonempty effect
  exact ⟨fun other => deterministic other ran,fun eq => eq ▸ ran⟩

end LinkPatch.Validation
#print axioms LinkPatch.Validation.planned
#print axioms LinkPatch.Validation.direct
