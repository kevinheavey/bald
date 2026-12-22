import LinkWindowDriverApply
import LinkDecisionEncoding
import LinkPatchLaunch

/-! Start from the changed ET_REL files and their predecessor. When
all selected operations are ordinary windows, carry the Rust decisions
through dispatch, partition, update and reassembly of the same file.
No recorded stores, supplied split points or successful output needed. -/
namespace LinkPatch.Launch
open Aeneas Aeneas.Std Result Relr Relr.Elf Relr.Store Partition

def program (ops : List Copy) :=
  ops.map (fun c => Driver.Operation.window c (finish c))

theorem collect {n ops} (valid : Parallel.prepare n ops) :
    Driver.collect n (program ops) = some ops := by
  have all := (Parallel.checked valid).1
  clear valid
  induction ops with
  | nil => rfl
  | cons c cs ih =>
    have le : finish c ≤ n := (all c List.mem_cons_self).1
    have tail := ih (fun x m => all x (List.mem_cons_of_mem c m))
    simp [Driver.collect,program] at tail
    simp [Driver.collect,program,Driver.inspect,List.mapM_cons,Nat.not_lt.mpr le,tail]

variable {previous : ByteArray} {before now : List ByteArray} {hashed : Bool}
    {p : Predict.Prediction}

theorem execute (host : previous.size ≤ Std.Usize.max)
    (made : Predict.predict previous before now hashed = .ok p)
    (pure : onlyWindows (bytes previous) p.edits)
    (here : Bool) (threads : Nat) :
    let ops := windows (bytes previous) p.edits
    let ws := ops.flatMap Copy.writes
    ∃ is fits,
      Admission.Encodes (Field.buffer previous host) p.edits is ∧
      Admission.batch is = ok (some ws) ∧
      Field.Steps (Field.buffer previous host) ws (Field.buffer p.out fits) ∧
      (∀ sort, Ordered (sort ops) ops →
        Driver.execute (Driver.project Driver.driver) here threads (program ops) sort
          (Field.buffer previous host) = ok (if eligible here threads true ops then
            (true,Field.buffer p.out fits) else (false,Field.buffer previous host))) ∧
      ∀ stride schedule, List.Perm schedule (splitAll stride ws) →
        ByteStore.batch previous schedule = some p.out := by
  let ops := windows (bytes previous) p.edits
  obtain ⟨safe,written,all⟩ := submitted made pure
  obtain ⟨is,encoded⟩ := Admission.encodable host made
  obtain ⟨batch,fits,steps,_⟩ := Admission.forecast made encoded
  rw [← selected pure] at batch steps
  refine ⟨is,fits,encoded,batch,steps,?_,all⟩
  intro sort order
  have small : (program ops).length ≤ Std.Usize.max := by
    rw [program,List.length_map]
    exact (count made).trans host
  obtain ⟨out,h,serial,ran,_⟩ := Driver.parallel host small (collect safe) safe order here threads
  have same := Option.some.inj (serial.symm.trans written)
  subst out
  exact ran

end LinkPatch.Launch
#print axioms LinkPatch.Launch.execute
