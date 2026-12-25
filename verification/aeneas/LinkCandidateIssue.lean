import LinkCandidatePrepare
import LinkValidationAssembly

/-! The ordinary part of build_patch_file. Input slots are selected
by index. Deferred edits, transplant, relaxed slots and nonempty slot
tails are outside this projection. The emitter only sees placed
outputs, as in PatchFile::outputs. Retain the originating input as a
witness for the protected intervals of a Gaps reply.

The validator here is the model of LinkValidationPlan and
LinkValidationMixed. It is not tied to the compiled code any more: what
the shipped `validate_patch_plan` accepts is proved in PlanFiles. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result Admission PatchPolicy PatchPolicy.bald_input_cache_patch

abbrev Emit (α : Type) := Input → OutputPatch → Result (Option (List α))

variable {α : Type}

def withData (f : Scan.Block → OutputPatch → Result (Option (List α))) : Emit α :=
  fun i => f i.p.data

def sectionOutput (emit : Emit α) (i : Input) : Result (Option (List α)) := do
  let edit ← inspectSection i
  match edit with
  | some .Skip => ok (some [])
  | some (.Restore change) =>
    let op ← PatchPolicy.restore i.p.sec i.p.region.1 i.u change
    emit i op
  | _ => ok none

noncomputable def Row.emit (r : Row) (prior : Scan.Block) (sink : Emit α) :
    Result (Option (List α)) := do
  let previous ← Cache.previous r.blob r.id
  match previous with
  | none => ok none
  | some old =>
    let edit ← PatchPolicy.inspect Row.compare Row.which old r.sec (r,prior) r
    match edit with
    | some .Skip => ok (some [])
    | some (.Restore change) =>
      let offsets ← PatchCache.PatchBlobView.impl.hash_field_offsets r.blob r.id
      match offsets with
      | none => ok none
      | some _ =>
        match r.job,r.cuts with
        | none,_ => ok (some [])
        | some pair,none =>
          if pair.2.val != r.sec.body.len.val then ok none
          else
            let op ← PatchPolicy.restore r.sec pair.1 r.windows change
            sink (r.input prior old pair) op
        | _,_ => ok none
    | _ => ok none

variable {r : Row} {prior : Scan.Block}

theorem Row.empty {old} (loaded : Cache.previous r.blob r.id = ok (some old))
    (silent : Row.quiet old r.sec) (sink : Emit α) : r.emit prior sink = ok (some []) := by
  simp [emit,loaded,skipped r prior silent]

theorem Row.offered {old pair} (loaded : Cache.previous r.blob r.id = ok (some old))
    (region : r.job = some pair) (full : r.cuts = none) (plain : r.table = none)
    (present : r.available) (valid : Admitted (r.input prior old pair)) (sink : Emit α) :
    r.emit prior sink = sectionOutput sink (r.input prior old pair) := by
  obtain ⟨fields,found⟩ := slots present
  have len : pair.2.val = r.sec.body.len.val := (of_decide_eq_true valid.ready.fits).1
  obtain ⟨c,_,call⟩ := Admission.select valid
  have outcome := (chosen region full plain prior old).trans call
  cases c <;> simp [emit,sectionOutput,loaded,outcome,call,found,region,full,len] <;> rfl

def prepare (prior : Scan.Block) : List Row → Option (List Input)
  | [] => some []
  | r::rs => do
    let is ← r.prepare prior
    let tail ← prepare prior rs
    return is ++ tail

noncomputable def evaluate (prior : Scan.Block) (sink : Emit α) :
    List Row → Result (Option (List α))
  | [] => ok (some [])
  | r::rs => do
    let first ← r.emit prior sink
    match first with
    | none => ok none
    | some xs =>
      let rest ← evaluate prior sink rs
      ok (rest.map (xs ++ ·))

def issued (sink : Emit α) : List Input → Result (Option (List α))
  | [] => ok (some [])
  | i::is => do
    let first ← sectionOutput sink i
    match first with
    | none => ok none
    | some xs =>
      let rest ← issued sink is
      ok (rest.map (xs ++ ·))

variable {rs : List Row} {is : List Input}

theorem checked (pass : prepare prior rs = some is) (sink : Emit α) :
    Inputs prior is ∧ evaluate prior sink rs = issued sink is := by
  induction rs generalizing is with
  | nil => cases pass; exact ⟨by simp [Inputs],rfl⟩
  | cons r rs ih =>
    simp only [prepare,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at pass
    obtain ⟨xs,read,ys,more,rfl⟩ := pass
    obtain ⟨valid,next⟩ := ih more
    have ok := Row.admittedAll read
    refine ⟨?_,?_⟩
    · intro i mem
      exact (List.mem_append.mp mem).elim (ok i) (valid i)
    · cases Row.selected read with
      | skipped _ loaded quiet =>
        simp [evaluate,Row.empty loaded quiet,next]
      | ordinary _ _ loaded region full plain present valid =>
        rw [evaluate,Row.offered loaded region full plain present valid,next]
        rfl

theorem fields : issued (withData Admission.decode) is = batch is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [issued,batch,ih]
    simp only [sectionOutput,Admission.compile]
    congr 1
    funext a
    cases a with
    | none => rfl
    | some v => cases v <;> rfl

theorem windows (limit : Nat) :
    issued (withData (Validation.operation limit)) is = Validation.list limit is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [issued,Validation.list,ih]
    simp only [sectionOutput,Validation.inspect]
    congr 1
    funext a
    cases a with
    | none => rfl
    | some v => cases v <;> rfl

end LinkPatch.Builder
#print axioms LinkPatch.Builder.checked
#print axioms LinkPatch.Builder.fields
#print axioms LinkPatch.Builder.windows
